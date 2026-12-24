//! The round forms of the inner proof, section 1. Each updates the running claim and returns its challenge.
use crate::Refusal;
use crate::field::{E4, Field, eq_at};
use crate::inner_hash::Transcript;

/// A value, or the refusal of a test.
pub type Checked<T> = Result<T, Refusal>;

/// Refuses unless the test holds, under the test's name.
pub fn require(holds: bool, test: &'static str) -> Checked<()> {
    #[cfg(test)]
    crate::plant::reached(test);
    if holds { Ok(()) } else { Err(Refusal::Proof(test)) }
}

/// x^e, by squaring and multiplying.
pub fn power<F: Field>(x: F, e: u64) -> F {
    let (mut r, mut b) = (F::ONE, x);
    for i in 0..64 - e.leading_zeros() {
        if (e >> i) & 1 == 1 {
            r *= b;
        }
        b *= b;
    }
    r
}

/// Bits from..to of the integer c, as coordinates of a point.
pub fn bits(c: u64, from: usize, to: usize) -> Vec<E4> {
    let mut v = Vec::new();
    for i in from..to {
        v.push(if (c >> i) & 1 == 1 { E4::ONE } else { E4::ZERO });
    }
    v
}

/// The point p, filled with zeros to n coordinates.
pub fn filled(p: &[E4], n: usize) -> Vec<E4> {
    let mut v = p.to_vec();
    while v.len() < n {
        v.push(E4::ZERO);
    }
    v
}

/// What Bottom leaves: a claim on bits at (row, word, bit), and a claim on the table of leaves at (rb, rt).
pub struct Bottom {
    /// The row point of the bit claim.
    pub row: Vec<E4>,
    /// Its word point.
    pub word: Vec<E4>,
    /// Its bit point.
    pub bit: Vec<E4>,
    /// Its value.
    pub value: E4,
    /// The point on the subsets of a nibble.
    pub rb: Vec<E4>,
    /// The point nib || word of the table claim, whose other point tp is the caller's pos.
    pub rt: Vec<E4>,
    /// The value of the table claim.
    pub dv: E4,
}

/// A run of the verifier: the transcript and the claim that the rounds carry.
pub struct Run<'a> {
    /// The transcript, which reads the proof.
    pub tr: Transcript<'a>,
    /// The running claim.
    pub claim: E4,
}

impl Run<'_> {
    /// Poly_d: a round polynomial of degree d, sent without c1, which the claim fixes.
    pub fn poly(&mut self, d: usize) -> Checked<E4> {
        let mut c = self.tr.read_es(d)?;
        let y = self.tr.chal_e()?;
        let mut c1 = self.claim;
        for i in 1..d {
            c1 += c[i];
        }
        c.insert(1, c1);
        self.claim = E4::ZERO;
        for i in (0..=d).rev() {
            self.claim = self.claim * y + c[i];
        }
        Ok(y)
    }
    /// n rounds of Poly_d, the lowest coordinate first. Plain is Poly_2.
    pub fn rising(&mut self, d: usize, n: usize) -> Checked<Vec<E4>> {
        let mut p = Vec::with_capacity(n);
        for _ in 0..n {
            p.push(self.poly(d)?);
        }
        Ok(p)
    }
    /// Rounds(n): n Plain rounds, the highest coordinate first, returned lowest first.
    pub fn falling(&mut self, n: usize) -> Checked<Vec<E4>> {
        let mut p = self.rising(2, n)?;
        p.reverse();
        Ok(p)
    }
    /// EqR_d(p): a round of degree d under the factor eq(p, .), sent without c0.
    pub fn eq_r(&mut self, d: usize, p: E4) -> Checked<E4> {
        let c = self.tr.read_es(d)?;
        let y = self.tr.chal_e()?;
        let mut yi = E4::ONE;
        for i in 0..d {
            yi *= y;
            self.claim += (p + yi) * c[i];
        }
        Ok(y)
    }
    /// EqR_d over p: from the highest coordinate down, each replaced by its challenge.
    pub fn eq_r_over(&mut self, d: usize, p: &mut [E4]) -> Checked<()> {
        for i in (0..p.len()).rev() {
            p[i] = self.eq_r(d, p[i])?;
        }
        Ok(())
    }
    /// EqDiff(p): a round of degree 2 under eq(p, .), sent as two differences.
    pub fn eq_diff(&mut self, p: E4) -> Checked<E4> {
        let d = self.tr.read_es(2)?;
        let y = self.tr.chal_e()?;
        self.claim += p * d[0] + y * (d[0] + d[1] + y * d[1]);
        Ok(y)
    }
    /// End2 (n = 1) and End4 (n = 2): 2^n factors whose product is the claim, merged at n challenges.
    pub fn end(&mut self, n: usize) -> Checked<Vec<E4>> {
        let v = self.tr.read_es(1 << n)?;
        let y = self.tr.chal_es(n)?;
        let (mut product, mut merged) = (E4::ONE, E4::ZERO);
        for j in 0..v.len() {
            product *= v[j];
            merged += eq_at(&y, j as u64) * v[j];
        }
        require(product == self.claim, "a product of factors")?;
        self.claim = merged;
        Ok(y)
    }
    /// Dense(h; row, pos): product trees of height h, from a claim on the roots to one on the leaves.
    pub fn dense(&mut self, h: usize, row: &[E4], pos: &[E4]) -> Checked<(Vec<E4>, Vec<E4>)> {
        let (mut row, mut pos) = (row.to_vec(), pos.to_vec());
        for layer in 0..h % 2 + h / 2 {
            let n = if layer < h % 2 { 1 } else { 2 };
            self.eq_r_over(1 << n, &mut row[3..])?;
            for i in 0..pos.len() {
                pos[i] = self.eq_r(1 << n, pos[i])?;
            }
            self.eq_r_over(1 << n, &mut row[..3])?;
            pos = [self.end(n)?, pos].concat();
        }
        Ok((row, pos))
    }
    /// Bottom(w; row, pos): from leaves that bits select, to a claim on the bits and one on the table of leaves.
    pub fn bottom(&mut self, w: usize, row: &[E4]) -> Checked<Bottom> {
        self.claim += E4::ONE;
        let r = self.rising(2, w + 8)?;
        let (rb, word) = (&r[..4], &r[5..w + 5]);
        let nib = [r[w + 5], r[w + 6], r[w + 7], r[4]];
        let (dv, mv) = (self.tr.read_e()?, self.tr.read_e()?);
        require(mv * dv == self.claim, "Bottom, step 2")?;
        let mut p = [&row[3..], &word[2..], &nib, &word[..2], &row[..3]].concat();
        let (g, e) = (row.len() - 3, row.len() + w - 5);
        self.claim = mv + eq_at(rb, 0);
        for i in 0..p.len() {
            p[i] = self.eq_diff(p[i])?;
        }
        let y = self.end(1)?[0];
        for i in 0..p.len() {
            p[i] = self.eq_diff(p[i])?;
        }
        let x = self.tr.read_es(4)?;
        let mut f = [E4::ZERO; 4];
        for b in 0..4 {
            f[b] = E4::ONE + rb[b] + rb[b] * x[b];
        }
        require(y * (f[0] * f[1] + f[2] * f[3]) == self.claim + f[0] * f[1], "Bottom, step 5")?;
        let nu = self.tr.chal_es(2)?;
        Ok(Bottom {
            row: [&p[e + 6..], &p[..g]].concat(),
            word: [&p[e + 4..e + 6], &p[g..e]].concat(),
            bit: [&nu, &p[e..e + 4]].concat(),
            value: crate::field::extend(&x, &nu),
            rb: rb.to_vec(),
            rt: [&nib, word].concat(),
            dv,
        })
    }
}
