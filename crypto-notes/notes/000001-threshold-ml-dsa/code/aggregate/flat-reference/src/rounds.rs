//! The round forms (inner 1) and the table claim (flat 5, step 9), with the narrow coins and the maps of flat 7.
use crate::binary::{E, E2, E4, emb, eq_at, extend, lam};
use crate::transcript::Transcript;
use crate::{Check, Checked};

/// How flat 7 reads E2 inside E4.
#[derive(Clone, Copy)]
struct Narrow<const D: usize> {
    emb: fn(E2) -> E<D>,
    lam: fn(E2, E<D>) -> E2,
}

/// A run of rounds over E: the transcript and the claim in hand.
pub struct Run<'a, const D: usize> {
    /// The transcript.
    pub t: Transcript<'a>,
    /// The claim.
    pub claim: E<D>,
    narrow: Option<Narrow<D>>,
}

/// What Bottom leaves: a claim on bits, and a claim on the table of leaves.
pub struct Bottom<const D: usize> {
    /// row'.
    pub row: Vec<E<D>>,
    /// word'.
    pub word: Vec<E<D>>,
    /// bit'.
    pub bit: Vec<E<D>>,
    /// value'.
    pub value: E<D>,
    rb: Vec<E<D>>,
    tp: Vec<E<D>>,
    rt: Vec<E<D>>,
    dv: E<D>,
}

impl<'a> Run<'a, 4> {
    /// The rounds of flat 7, steps 7 to 10: reads and coins lie in E2, and Nonce(16) comes before a draw.
    pub fn narrow(t: Transcript<'a>, claim: E4) -> Self {
        Run { t, claim, narrow: Some(Narrow { emb, lam }) }
    }
}

impl<'a, const D: usize> Run<'a, D> {
    /// The rounds of flat 5, 6 and the appendix.
    pub fn wide(t: Transcript<'a>, claim: E<D>) -> Self {
        Run { t, claim, narrow: None }
    }
    /// Whether these are the rounds of flat 7.
    pub fn is_narrow(&self) -> bool {
        self.narrow.is_some()
    }
    /// The generator of the field of the coins: Y, or U in flat 7.
    pub fn generator(&self) -> E<D> {
        self.narrow.map_or(E::generator(), |n| (n.emb)(E::generator()))
    }
    /// ReadE, or Read.
    pub fn read(&mut self) -> Checked<E<D>> {
        match self.narrow {
            Some(n) => Ok((n.emb)(self.t.read()?)),
            None => self.t.read(),
        }
    }
    /// n such reads.
    pub fn reads(&mut self, n: usize) -> Checked<Vec<E<D>>> {
        (0..n).map(|_| self.read()).collect()
    }
    /// ReadList(n).
    pub fn read_list(&mut self, n: usize) -> Checked<Vec<E<D>>> {
        match self.narrow {
            Some(narrow) => Ok(self.t.read_list(n)?.into_iter().map(narrow.emb).collect()),
            None => self.t.read_list(n),
        }
    }
    /// Chal of flat 7, after Nonce(16) if words were read since the last draw.
    fn narrow_chal(&mut self) -> Checked<E2> {
        if self.t.has_new_words() {
            self.t.nonce(16, Check::RoundNonce)?;
        }
        Ok(self.t.chal())
    }
    /// ChalE, or Chal.
    pub fn chal(&mut self) -> Checked<E<D>> {
        match self.narrow {
            Some(n) => Ok((n.emb)(self.narrow_chal()?)),
            None => Ok(self.t.chal()),
        }
    }
    /// n such draws.
    pub fn chals(&mut self, n: usize) -> Checked<Vec<E<D>>> {
        (0..n).map(|_| self.chal()).collect()
    }
    /// A nonce that flat 7 writes, and that the other forms do not have.
    pub fn narrow_nonce(&mut self, value: usize, check: Check) -> Checked<()> {
        if self.is_narrow() { self.t.nonce(value, check) } else { Ok(()) }
    }
    /// Draws the coin m of a map in flat 7, and maps the claim by lam_m. The other forms have no map.
    fn map_claim(&mut self) -> Checked<Option<E2>> {
        let m = if self.is_narrow() { Some(self.narrow_chal()?) } else { None };
        self.claim = self.mapped(m, self.claim);
        Ok(m)
    }
    /// lam_m(x), or x where there is no map.
    pub fn mapped(&self, m: Option<E2>, x: E<D>) -> E<D> {
        self.narrow.zip(m).map_or(x, |(n, m)| (n.emb)((n.lam)(m, x)))
    }
    /// Poly_d. Plain is Poly_2.
    pub fn poly(&mut self, d: usize) -> Checked<E<D>> {
        let mut c = self.reads(d)?;
        let y = self.chal()?;
        let c1 = self.claim + c[1..].iter().copied().sum();
        c.insert(1, c1);
        self.claim = c.iter().rev().fold(E::ZERO, |sum, &ci| sum * y + ci);
        Ok(y)
    }
    /// n rounds of Poly_d, the lowest coordinate first.
    pub fn rising(&mut self, d: usize, n: usize) -> Checked<Vec<E<D>>> {
        (0..n).map(|_| self.poly(d)).collect()
    }
    /// n rounds of Poly_d, the highest coordinate first, returned lowest first. Rounds(n) has d = 2.
    pub fn falling(&mut self, d: usize, n: usize) -> Checked<Vec<E<D>>> {
        let mut p = self.rising(d, n)?;
        p.reverse();
        Ok(p)
    }
    /// EqR_d(p).
    pub fn eq_r(&mut self, d: usize, p: E<D>) -> Checked<E<D>> {
        let c = self.reads(d)?;
        let y = self.chal()?;
        let mut power = E::ONE;
        for ci in c {
            power *= y;
            self.claim += (p + power) * ci;
        }
        Ok(y)
    }
    /// EqDiff(p).
    pub fn eq_diff(&mut self, p: E<D>) -> Checked<E<D>> {
        let d = self.reads(2)?;
        let y = self.chal()?;
        self.claim += p * d[0] + y * (d[0] + d[1] + y * d[1]);
        Ok(y)
    }
    /// Dense(h; row, pos) on the claim in hand.
    pub fn dense(&mut self, h: usize, row: &[E<D>], pos: &[E<D>]) -> Checked<(Vec<E<D>>, Vec<E<D>>)> {
        let (mut row, mut pos) = (row.to_vec(), pos.to_vec());
        for layer in 0..h % 2 + h / 2 {
            let bits = if layer < h % 2 { 1 } else { 2 };
            let m = self.map_claim()?;
            let (low, high) = row.split_at_mut(3);
            for c in high.iter_mut().rev().chain(&mut pos).chain(low.iter_mut().rev()) {
                *c = self.eq_r(1 << bits, *c)?;
            }
            let v = self.t.reads(1 << bits)?;
            let y = self.chals(bits)?;
            let product = self.mapped(m, v.iter().copied().product());
            self.t.require(product == self.claim, Check::Layer)?;
            self.claim = extend(&v, &y);
            pos = [y, pos].concat();
        }
        Ok((row, pos))
    }
    /// Bottom(w; row, pos) on the claim in hand.
    pub fn bottom(&mut self, w: usize, row: &[E<D>], pos: &[E<D>]) -> Checked<Bottom<D>> {
        self.claim += E::ONE;
        let m = self.map_claim()?;
        let r = self.rising(2, w + 8)?;
        let (rb, word, nib) = (&r[..4], &r[5..w + 5], [r[w + 5], r[w + 6], r[w + 7], r[4]]);
        let (dv, mv) = (self.t.read()?, self.read()?);
        self.t.require(self.mapped(m, mv * dv) == self.claim, Check::BottomSplit)?;
        let mut p = [&row[3..], &word[2..], &nib, &word[..2], &row[..3]].concat();
        let (g, e) = (row.len() - 3, row.len() + w - 5);
        self.claim = mv + eq_at(rb, 0);
        for c in &mut p {
            *c = self.eq_diff(*c)?;
        }
        let ab = self.reads(2)?;
        let y = self.chal()?;
        self.t.require(ab[0] * ab[1] == self.claim, Check::BottomUpper)?;
        self.claim = extend(&ab, &[y]);
        for c in &mut p {
            *c = self.eq_diff(*c)?;
        }
        let x = self.reads(4)?;
        let f: Vec<E<D>> = (0..4).map(|b| E::ONE + rb[b] + rb[b] * x[b]).collect();
        let holds = y * (f[0] * f[1] + f[2] * f[3]) == self.claim + f[0] * f[1];
        self.t.require(holds, Check::BottomLower)?;
        let nu = self.chals(2)?;
        Ok(Bottom {
            row: [&p[e + 6..], &p[..g]].concat(),
            word: [&p[e + 4..e + 6], &p[g..e]].concat(),
            bit: [&nu, &p[e..e + 4]].concat(),
            value: extend(&x, &nu),
            rb: rb.to_vec(),
            tp: pos.to_vec(),
            rt: [&nib, word].concat(),
            dv,
        })
    }
    /// Step 9 through the draw of nu. It returns pt, and the claim is on the leaves at pt.
    pub fn table_claim(&mut self, b: &Bottom<D>) -> Checked<Vec<E<D>>> {
        let dn: Vec<E<D>> = b.tp.iter().zip(&b.rt).map(|(&tp, &rt)| E::ONE + tp + rt).collect();
        self.t.require(!dn.contains(&E::ZERO), Check::Denominator)?;
        self.claim = b.dv * dn.iter().copied().product::<E<D>>().inverse();
        let m = self.map_claim()?;
        let mut points = Vec::new();
        for k in 0..dn.len() {
            points.push(self.eq_r(4, b.tp[k] * b.rt[k] * dn[k].inverse())?);
        }
        let x = self.t.reads(4)?;
        let product = self.mapped(m, (0..4).map(|i| E::ONE + b.rb[i] * x[i]).product());
        self.t.require(product == self.claim, Check::Nibble)?;
        let nu = self.chals(2)?;
        self.claim = extend(&x, &nu);
        Ok([nu, points].concat())
    }
    /// The rounds of step 9 that part H1 from H2. It returns the coin of the map, under which the claim then stands.
    pub fn split_leaves(&mut self, pt: &mut [E<D>]) -> Checked<Option<E2>> {
        let m = self.map_claim()?;
        for c in pt {
            *c = self.eq_r(2, *c)?;
        }
        Ok(m)
    }
}
