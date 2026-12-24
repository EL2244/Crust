//! Checks of what tables 10 to 13 mean, with Kw and clear_at: omega against the factors of the ring check (inner
//! proof, sections 5 and 7), and the wirings of the arithmetic table, run as a program, against the four checks of
//! section 5. No other table is read here.
use crate::constants::{Inner, Q, Q2};
use crate::field::{E4, Field};
use crate::inner::ring::power_columns;
use crate::oracle::bytes_of;
use crate::tables::TermList;
use core::ops::{Add, Mul, Sub};

/// One entry of a table on the stack: (row, column, selector, value).
pub type Entry = (u64, u64, usize, E4);

/// Every entry of table tab of a term list, as the terms stand for them.
pub fn entries(terms: &TermList, tab: usize) -> Vec<Entry> {
    let mut out = Vec::new();
    for t in &terms.terms {
        if t.tab != tab {
            continue;
        }
        let tp = &terms.templates[t.template];
        for i in 0..t.len {
            for &(sel, r, c, v) in &tp.entries {
                let row = ((t.r0 + t.sr * i) << tp.rb) + r as u64;
                let col = ((t.c0 + t.sc * i) << 6) + c as u64;
                out.push((row, col, sel, terms.values[t.coef] * terms.values[v]));
            }
        }
    }
    out
}

/// Undoes the stack's form of a wiring's row part: row R[0..4] || 0 || R[6..] and selector R[4..6] give R, or None if
/// the stack row's bit 4 is set.
pub fn row_part(row: u64, sel: usize) -> Option<u64> {
    if (row >> 4) & 1 == 1 {
        return None;
    }
    Some((row & 15) | ((sel as u64) << 4) | ((row >> 5) << 6))
}

/// The factors of the link rows (section 5's table): (segment m, list k0, plane pi, side, exponent e).
pub fn factors() -> Vec<(u64, u64, u64, u64, u64)> {
    let mut f = Vec::new();
    for i in 0..5 {
        for e in 0..10 {
            f.push((i, 0, 20 * i + e, 0, e));
        }
        f.push((i, 0, 20 * i + 19, 0, 10));
        for e in [8, 7, 3, 0] {
            f.push((i, 1, 20 * i + 19, 0, e));
        }
    }
    f.extend([(5, 0, 250, 0, 0), (5, 0, 251, 0, 23), (5, 1, 251, 0, 13)]);
    for k in 0..6 {
        f.push((6, 0, 122 + 24 * k, 0, k));
    }
    f.extend([(6, 0, 250, 0, 6), (6, 0, 251, 0, 7)]);
    for k in 0..6 {
        let m = 7 + k;
        for i in 0..16 {
            f.push((m, 0, 100 + 24 * k + i, 0, 5 + i));
        }
        for d in 0..4 {
            f.push((m, 0, 116 + 24 * k + d, 0, d + 1));
        }
        f.extend([(m, 0, 120 + 24 * k, 0, 0), (m, 0, 121 + 24 * k, 0, 5), (m, 0, 123 + 24 * k, 0, 21)]);
        f.extend([(m, 0, 244 + k, 0, 22), (m, 1, 244 + k, 0, 13)]);
    }
    for d in 0..4 {
        f.push((13, 0, 252 + d, 0, d));
    }
    for i in 0..5 {
        for e in 0..10 {
            f.push((14 + i, 0, 20 * i + 10 + e, 0, e));
        }
        f.push((14 + i, 1, 20 * i + 19, 0, 0));
    }
    for v in 0..9 {
        for b in 0..23 {
            f.push((19 + v, 0, 24 * v + b, 1, b));
        }
    }
    f
}

/// The places (row, column) of omega's ones: row o + 32 cs, column pi + 256 side (section 7).
pub fn omega_expected() -> Vec<(u64, u64)> {
    let mut v = Vec::new();
    for (m, k0, pi, side, e) in factors() {
        // (121 + 24 k, 5) of segment 7 + k sits at position 24; every other factor at its exponent.
        let o = if k0 == 0 && (7..13).contains(&m) && pi == 121 + 24 * (m - 7) { 24 } else { e };
        let cs = (m % 16) + 16 * k0 + 32 * (m / 16);
        v.push((o + 32 * cs, pi + 256 * side));
    }
    v.sort();
    v
}

/// Checks table 13 of a term list against omega_expected: the same places, each with the value 1.
pub fn check_omega(terms: &TermList) -> Result<usize, String> {
    let mut got = Vec::new();
    for (row, col, sel, value) in entries(terms, 13) {
        let r = row_part(row, sel).ok_or(format!("omega has an entry at stack row {row} with bit 4 set"))?;
        if value != E4::ONE {
            return Err(format!("omega holds a value other than 1 at ({r}, {col})"));
        }
        got.push((r, col));
    }
    got.sort();
    let want = omega_expected();
    if got != want {
        return Err(format!("omega has {} ones where section 5's table gives {}", got.len(), want.len()));
    }
    Ok(got.len())
}

/// The mark of an empty place in a wiring.
pub const EMPTY: u32 = u32::MAX;

/// The three wirings of a class, decoded from tables 10 to 12 (section 10).
pub struct Wirings {
    /// gamma[32 rho + i]: the cell at position i of row MC + rho.
    pub gamma: Vec<u32>,
    /// beta[16 c + j]: an index of V1.
    pub beta: Vec<u32>,
    /// alpha[16 c + j]: a half-word of O3.
    pub alpha: Vec<u32>,
}

/// What a slot of a cell takes as its base: X^v times the value of a row.
fn base(beta: u64, ip: &Inner) -> Result<(usize, usize), String> {
    let (lr, lm) = (ip.lr as u64, ip.lm as u64);
    let (a, g, first) = (beta & ((1 << lm) - 1), beta >> lm, 1 << (lr - lm + 1));
    if beta < 1 << lr {
        Ok((beta as usize, 0))
    } else if g >= first && g < first + 8 {
        Ok(((ip.mult + a) as usize, (g - first + 1) as usize))
    } else {
        // An Rk would bring the prover's carries into a cell, and the padding is no base.
        Err(format!("beta names {beta}, an Rk or the padding"))
    }
}

/// What a slot of a cell takes as its exponent.
enum Limb {
    /// Limb i of the value of a row.
    Tau(usize, usize),
    /// Limb i of an entry of EH.
    Eh(usize, usize),
    /// The lower (0) or upper (1) half-word of a word of CLEAR.
    Clear(usize, usize),
}

/// The limb that alpha names. The prover may be free in other half-words of O3, so they are refused.
fn limb(alpha: u64, ip: &Inner) -> Result<Limb, String> {
    let (upper, w, en, g) =
        (alpha & 1, (alpha >> 1) & 7, (alpha >> 4) & ((1 << ip.le) - 1), alpha >> (ip.le + 4));
    let (i, word) = (2 * w + upper, 8 * en + w);
    if g == 0 && i < 9 && en < 1 << ip.lr {
        Ok(Limb::Tau(en as usize, i as usize))
    } else if g == 2 && i < 9 && en < 1 << ip.nu {
        Ok(Limb::Eh(en as usize, i as usize))
    } else if g == 3 && word < ip.nclear as u64 {
        Ok(Limb::Clear(word as usize, upper as usize))
    } else {
        Err(format!(
            "alpha names half-word {alpha}, which is no limb 0 to 8 of a TAU entry or of an EH entry below 2^nu, and lies in no clear word in use"
        ))
    }
}

/// Decodes gamma, beta and alpha from a term list of the class, undoing the stack's forms of section 10. A claim fills
/// its point with zeros, so it gives no weight to an entry past its coordinates: such an entry is refused.
pub fn wirings(terms: &TermList, ip: &Inner) -> Result<Wirings, String> {
    let (lc, lm, mc) = (ip.lc, ip.lm, ip.mc.1);
    let mut w = [vec![EMPTY; 32 << mc], vec![EMPTY; 16 << lc], vec![EMPTY; 16 << lc]];
    // The coordinates of R and of C in the claim on each table.
    let bits = [(lc, mc + 5), (lc + 4, ip.lv), (lc + 4, ip.le + 6)];
    for k in 0..3 {
        for (row, c, sel, value) in entries(terms, 10 + k) {
            let r = row_part(row, sel).ok_or("a wiring's stack row has bit 4 set")?;
            if value != E4::ONE || r >> bits[k].0 != 0 || c >> bits[k].1 != 0 {
                return Err(format!(
                    "table {} has an entry other than 1, or past its claim, at ({r}, {c})",
                    10 + k
                ));
            }
            let (place, entry) = match k {
                // C = row || pos is the place, and R = pc is the cell.
                0 => (32 * (c & ((1 << mc) - 1)) + (c >> mc), r),
                // R = slot || cell is the place, and C = px[lm..lm+3] || px[..lm] || px[lm+3..] the index of V1.
                1 => (r, ((c & 7) << lm) | ((c >> 3) & ((1 << lm) - 1)) | ((c >> (lm + 3)) << (lm + 3))),
                // R = slot || cell is the place, and C = lp is the half-word.
                _ => (r, c),
            };
            if w[k][place as usize] != EMPTY {
                return Err(format!("table {} has a second entry at place {place}", 10 + k));
            }
            w[k][place as usize] = entry as u32;
        }
    }
    let [gamma, beta, alpha] = w;
    for j in 0..beta.len() {
        if (beta[j] == EMPTY) != (alpha[j] == EMPTY) {
            return Err(format!("slot {j} has a base or an exponent alone"));
        }
        if beta[j] != EMPTY {
            base(beta[j] as u64, ip)?;
            limb(alpha[j] as u64, ip)?;
        }
    }
    Ok(Wirings { gamma, beta, alpha })
}

/// An element of F_hf = Z_q[X]/(X^9 - 2), coefficients lowest first, with its prime.
#[derive(Clone, Copy, PartialEq)]
struct Fh {
    c: [u64; 9],
    q: u64,
}

impl Add for Fh {
    type Output = Fh;
    fn add(mut self, o: Fh) -> Fh {
        for i in 0..9 {
            self.c[i] = (self.c[i] + o.c[i]) % self.q;
        }
        self
    }
}

impl Sub for Fh {
    type Output = Fh;
    fn sub(mut self, o: Fh) -> Fh {
        for i in 0..9 {
            self.c[i] = (self.c[i] + self.q - o.c[i]) % self.q;
        }
        self
    }
}

impl Mul for Fh {
    type Output = Fh;
    /// X^9 = 2, and each sum stays below 18 q^2.
    fn mul(self, o: Fh) -> Fh {
        let mut c = [0u64; 9];
        for i in 0..9 {
            for j in 0..9 {
                c[(i + j) % 9] += self.c[i] * o.c[j] * if i + j < 9 { 1 } else { 2 };
            }
        }
        Fh { c, q: self.q }.times(1)
    }
}

impl Fh {
    /// The integer a.
    fn int(a: u64, q: u64) -> Fh {
        let mut c = [0; 9];
        c[0] = a % q;
        Fh { c, q }
    }
    /// The element times an integer.
    fn times(mut self, a: u64) -> Fh {
        for i in 0..9 {
            self.c[i] = self.c[i] % self.q * (a % self.q) % self.q;
        }
        self
    }
    /// X^v times the element, for v < 9.
    fn shift(self, v: usize) -> Fh {
        let mut c = [0; 9];
        for i in 0..9 {
            c[(i + v) % 9] = self.c[i] * if i + v < 9 { 1 } else { 2 };
        }
        Fh { c, q: self.q }.times(1)
    }
    /// The powers 0 to n - 1.
    fn powers(self, n: usize) -> Vec<Fh> {
        let mut p = vec![Fh::int(1, self.q)];
        for i in 1..n {
            p.push(p[i - 1] * self);
        }
        p
    }
}

/// f(0) + ... + f(n - 1).
fn sum(q: u64, n: usize, f: impl Fn(usize) -> Fh) -> Fh {
    let mut s = Fh::int(0, q);
    for i in 0..n {
        s = s + f(i);
    }
    s
}

/// The table of eq(a, j) over F_hf, pairing bit i of j with a_i.
fn eq_table(a: &[Fh], q: u64) -> Vec<Fh> {
    let mut t = vec![Fh::int(1, q)];
    for i in 0..a.len() {
        for j in 0..1 << i {
            t.push(t[j] * a[i]);
            t[j] = t[j] - t[j + (1 << i)];
        }
    }
    t
}

/// The limb of half-word i of some words: its low 23 bits.
fn limb_of(words: &[u64], i: usize) -> u64 {
    (words[i / 2] >> (32 * (i % 2))) & ((1 << 23) - 1)
}

/// What the program of one half reads: CLEAR (each word with its degree, 0 for a constant), the values of the link
/// rows and the entries of EH.
struct Inputs {
    q: u64,
    clear: Vec<(u64, u64)>,
    links: Vec<Fh>,
    eh: Vec<Fh>,
}

/// A row's vector, and a bound on its degree as a polynomial in the limbs that the program reads.
type Value = (Fh, u64);

/// The most degree of a row (the published tables reach 512 + nu). A program of higher degree could differ from
/// section 5 on inputs too rare to draw.
const MOST_DEGREE: u64 = 1 << 10;

/// The value of cell c, or None while a row that it reads is unknown.
fn cell(c: usize, w: &Wirings, ip: &Inner, inp: &Inputs, v: &[Option<Value>]) -> Option<Value> {
    let (mut s, mut most) = (Fh::int(0, inp.q), 0);
    for j in 16 * c..16 * c + 16 {
        if w.beta[j] != EMPTY {
            let (row, shift) = base(w.beta[j] as u64, ip).ok()?;
            let (l, degree) = match limb(w.alpha[j] as u64, ip).ok()? {
                Limb::Tau(en, i) => (v[en]?.0.c[i], v[en]?.1),
                Limb::Eh(en, i) => (inp.eh[en].c[i], 1),
                Limb::Clear(word, upper) => (limb_of(&[inp.clear[word].0], upper), inp.clear[word].1),
            };
            s = s + v[row]?.0.shift(shift).times(l);
            most = most.max(degree + v[row]?.1);
        }
    }
    Some((s, most))
}

/// Runs the rows as a straight-line program in one half: V of every row, modulo q_hf.
fn run(w: &Wirings, ip: &Inner, inp: &Inputs) -> Result<Vec<Fh>, String> {
    let (rows, zero) = (1usize << ip.lr, Fh::int(0, inp.q));
    // Each row's cells: gamma's for a row of MC, and one cell for a row of WE, or of WK outside MC.
    let mut cells: Vec<Vec<usize>> = vec![Vec::new(); rows];
    for i in 0..w.gamma.len() {
        if w.gamma[i] != EMPTY {
            cells[ip.mc.0 as usize + i / 32].push(w.gamma[i] as usize);
        }
    }
    for j in 0..1usize << ip.we.1 {
        cells[ip.we.0 as usize + j].push(ip.wec as usize + j);
    }
    if let Some(wkc) = ip.wkc {
        for j in 0..1usize << ip.wk.1 {
            cells[ip.wk.0 as usize + j].push(wkc as usize + j);
        }
    }
    let (mut v, mut left) = (vec![None; rows], Vec::new());
    for r in 0..rows {
        let one = r == ip.mult as usize;
        if r < inp.links.len() || one {
            if !cells[r].is_empty() {
                return Err(format!("row {r} is a link row or ONE and has cells"));
            }
            v[r] = Some(if one { (Fh::int(1, inp.q), 0) } else { (inp.links[r], 1) });
        } else {
            left.push(r);
        }
    }
    // A row is computed once every row that its cells read is known.
    while !left.is_empty() {
        let mut still = Vec::new();
        for &r in &left {
            let mut s = Some((zero, 0));
            for &c in &cells[r] {
                s = s.and_then(|(s, d)| cell(c, w, ip, inp, &v).map(|(x, e)| (s + x, e.max(d))));
            }
            v[r] = s;
            match s {
                None => still.push(r),
                Some((_, d)) if d > MOST_DEGREE => return Err(format!("row {r} has degree {d}")),
                Some(_) => {}
            }
        }
        if still.len() == left.len() {
            return Err(format!("{} rows read each other in a cycle", still.len()));
        }
        left = still;
    }
    Ok(v.into_iter().map(|x| x.map_or(zero, |x| x.0)).collect())
}

/// Random inputs of one half in the order of section 5, with the words of each clear item. Every word that a prover
/// sends is drawn whole, so that a program which reads a part without weight gives another result.
struct Draws<'a> {
    stream: &'a mut mldsa::Stream,
    hf: usize,
    q: u64,
    items: Vec<Vec<u64>>,
}

impl Draws<'_> {
    /// n random words.
    fn words(&mut self, n: usize) -> Vec<u64> {
        let mut b = vec![0u8; 8 * n];
        self.stream.squeeze(&mut b);
        crate::words_of(&b)
    }
    /// The value that five words hold: coordinate i is the limb of half-word i.
    fn value(&self, w: &[u64]) -> Fh {
        Fh { c: core::array::from_fn(|i| limb_of(w, i) % self.q), q: self.q }
    }
    /// n values that are no clear items: link rows or entries of EH.
    fn free(&mut self, n: usize) -> Vec<Fh> {
        let w = self.words(5 * n);
        (0..n).map(|i| self.value(&w[5 * i..])).collect()
    }
    /// ChalF: nine words, with coordinate i = lo + 2^23 hi from word i.
    fn chal(&mut self) -> Fh {
        let w = self.words(9);
        let c = core::array::from_fn(|i| (limb_of(&w, 2 * i) + (limb_of(&w, 2 * i + 1) << 23)) % self.q);
        self.items.push(w);
        Fh { c, q: self.q }
    }
    /// Both(a, b): a values, of which half 1 reads b and holds zero for the others.
    fn both(&mut self, a: usize, b: usize) -> Vec<Fh> {
        let mut out = Vec::new();
        for i in 0..a {
            let w = if self.hf == 0 || i < b { self.words(5) } else { vec![0; 5] };
            out.push(self.value(&w));
            self.items.push(w);
        }
        out
    }
    /// An opened row of the key table: the half's values, filled with zeros to half 0's length.
    fn row(&mut self, np: usize) -> Vec<u64> {
        let mut w = self.words((if self.hf == 0 { 292 } else { 144 } + np) / 2);
        w.resize((292 + np) / 2, 0);
        let values = (0..292 + np).map(|i| limb_of(&w, i)).collect();
        self.items.push(w);
        values
    }
}

/// CLEAR of a half (R8): the items at clear_at and Kw's words at their offsets, no two in one place.
fn clear_of(ip: &Inner, items: &[Vec<u64>], clear_at: &[u64], kw: &[u64]) -> Result<Vec<(u64, u64)>, String> {
    if items.len() != clear_at.len() {
        return Err(format!("{} clear items, but {} offsets", items.len(), clear_at.len()));
    }
    let mut clear = vec![None; ip.nclear];
    let placed = clear_at.iter().zip(items).map(|(&at, w)| (at, &w[..], 1));
    for (at, words, degree) in placed.chain(kw.chunks(2).map(|p| (p[0], &p[1..], 0))) {
        for i in 0..words.len() {
            if at >= (ip.nclear - i) as u64 || clear[at as usize + i].is_some() {
                return Err(format!("the words at {at} leave CLEAR or meet others"));
            }
            clear[at as usize + i] = Some((words[i], degree));
        }
    }
    Ok(clear.into_iter().map(|w| w.unwrap_or((0, 0))).collect())
}

/// Section 5 computed directly in one half.
struct Native {
    /// Left side less right side of checks 1 to 4.
    residual: [Fh; 4],
    /// e[j][h], at 4 j + h.
    e: Vec<Fh>,
    /// eq(xk, key).
    eq_key: Vec<Fh>,
}

/// RX of section 1.
const RX: u64 = 67_083_712;

/// Draws the clear items for s used slots and computes section 5 on them, the link rows and EH.
fn native(ip: &Inner, s: usize, d: &mut Draws, links: &[Fh], eh: &[Fh]) -> Native {
    let (q, nu, t, np) = (d.q, ip.nu as usize, ip.par[2] as usize, power_columns(ip));
    let (zero, one) = (Fh::int(0, q), Fh::int(1, q));
    for i in (0..=nu).rev() {
        d.items.push(vec![(s as u64 >> i) & 1, 0, 0, 0, 0]);
    }
    let wr = d.chal().powers(7 + 107);
    let (mut tf, mut xs) = (vec![zero; nu], vec![zero; nu]);
    for i in (0..nu).rev() {
        tf[i] = d.chal();
    }
    let quot = d.both(256, 256);
    let r = d.chal().powers(257);
    // Check 1: the slot rounds from (r^256 + 1) quot(r), against the link rows LS.
    let mut claim = (r[256] + one) * sum(q, 256, |u| quot[u] * r[u]);
    for i in (0..nu).rev() {
        let (c, x) = (d.both(3, 2), d.chal());
        let d1 = claim - c[0].times(2) - c[1] - c[2];
        claim = c[0] + x * (d1 + x * (c[1] + x * c[2]));
        xs[i] = x;
    }
    let read = d.both(18, 11);
    let (big, small, tr) = (&read[..11], &read[11..17], read[17]);
    let mut et = Fh::int(1 - d.hf as u64, q);
    for i in 0..nu {
        et = et * (one - tf[i] - xs[i] + (tf[i] * xs[i]).times(2));
    }
    let eq_slot = eq_table(&xs, q);
    let e: Vec<Fh> = (0..4 << nu).map(|j| eq_slot[j / 4] * r[64 * (j % 4)]).collect();
    let o = &wr[7..];
    let (sw1, sw2) = (sum(q, 54, |x| o[2 * x] * e[4 * x]), sum(q, 53, |x| o[2 * x + 1] * e[4 * x]));
    let sl = [sw1, sw1.times(64), sw1.times(RX), sw2.times(64), sw2.times(RX)];
    // Both primes are 1 modulo 32, so this is the inverse of 32.
    let over32 = q - (q - 1) / 32;
    let mut ws = [zero; 19];
    for i in 0..5 {
        ws[i] = et * small[i] + big[i] - sl[i];
        ws[14 + i] = (et * small[i]).times(1024) + big[5 + i] - if i == 0 { sw2 } else { sl[i].times(1024) };
    }
    (ws[5], ws[6], ws[13]) = (et * small[5], big[10], zero - et * wr[6]);
    for k in 0..6 {
        ws[7 + k] = zero - (et * wr[k]).times(over32);
    }
    let (sel, sr) = (sum(q, s, |j| eq_slot[j]), sum(q, 256, |u| r[u]));
    let shift = sum(q, 5, |a| small[a]).times(524_091) + sum(q, 6, |k| wr[k]).times(over32);
    let linked = sum(q, 64, |l| r[l] * sum(q, 19, |m| ws[m] * links[l + 64 * m]));
    let check1 = claim - linked - et * (wr[6] * tr - sel * sr * shift);
    // Check 2: the rounds on l and on keys from the 18 values and the opened rows.
    let phi = d.chal().powers(18);
    let named = |gp: usize, a: usize| match (a < 16, gp + 6 * (a % 16)) {
        (true, _) => o[16 * gp + a],
        (false, i) => {
            if i <= 10 {
                o[96 + i]
            } else {
                zero
            }
        }
    };
    // wc in the order of a row's columns: c from 37 on, then c below 37.
    let mut wc = Vec::new();
    for c in 0..36 {
        let (a, cl) = (c / 2, c % 2);
        wc.push(sum(q, 6 - cl, |gp| phi[gp + 6 * cl] * named(gp, a)));
    }
    for c in 0..30 {
        wc.push(phi[11 + c % 5] * wr[c / 5]);
    }
    for k in 0..6 {
        wc.push(phi[16] * wr[k]);
    }
    wc.push(phi[17]);
    let weight: Vec<Fh> = (0..292).map(|j| wc[j / 4] * r[64 * (j % 4)]).collect();
    let mq = d.chal().powers(t + 1);
    let rows: Vec<Vec<u64>> = (0..t).map(|_| d.row(np)).collect();
    let y = |k: usize| sum(q, 292, |j| weight[j].times(rows[k][if j < 144 { j } else { j + np }]));
    let mut claim = sum(q, 18, |i| phi[i] * read[i]) + sum(q, t, |k| mq[t - k] * y(k));
    // The point (xl, xk): bits 5 to 0 of l, then bits nu - 1 to 0 of key.
    let mut p = vec![zero; 6 + nu];
    for i in (0..6).rev().chain((6..6 + nu).rev()) {
        let (m, x) = (d.both(2, 2), d.chal());
        claim = m[0] + x * (claim - m[0].times(2) - m[1] + x * m[1]);
        p[i] = x;
    }
    let last = d.both(2, 2);
    let (fs, us) = (last[0], last[1]);
    let mut r6 = one;
    for k in 0..6 {
        r6 = r6 * (one - p[k] + p[k] * r[1 << k]);
    }
    // X_q is a product over the four groups of power columns, whose power 0 is 1.
    let mut big_x = vec![one; t];
    let mut column = 144;
    for (from, bits) in [(0, 3), (3, 3), (6, nu / 2), (6 + nu / 2, nu / 2)] {
        let eq = eq_table(&p[from..from + bits], q);
        for k in 0..t {
            big_x[k] = big_x[k] * (eq[0] + sum(q, eq.len() - 1, |j| eq[j + 1].times(rows[k][column + j])));
        }
        column += eq.len() - 1;
    }
    let check2 = claim - fs * (us * r6 + sum(q, t, |k| mq[t - k] * big_x[k]));
    // Checks 3 and 4: us against EH, and fs against the link rows LK.
    let (eq_l, eq_key) = (eq_table(&p[..6], q), eq_table(&p[6..], q));
    let check3 = us - sum(q, 1 << nu, |key| eq_key[key] * eh[key]);
    let check4 = fs - sum(q, 64, |l| eq_l[l] * sum(q, 9, |v| links[l + 64 * (19 + v)].shift(v)));
    Native { residual: [check1, check2, check3, check4], e, eq_key }
}

/// Tests the program against section 5 as an identity, in each half: on random inputs, each check's residual is plus
/// or minus the value of a row of CK, and WE and WK hold e[j][h] and eq(xk, key). Kw is words in pairs (offset, word).
/// It gives the row of CK of each check in the last trial.
///
/// The count s of used slots takes 65, 2^nu, a drawn value and those in more, and other counts are not tried. A program
/// that differs at a count passes its trial with chance at most 2^-9: four rows and two signs may match, each with
/// chance the degree 2^10 times the largest mass 2^-22 of a limb modulo q_hf. The draws depend on the tables, and
/// a fresh seed keeps a maker of tables from searching for draws that pass.
pub fn check_program(
    terms: &TermList,
    ip: &Inner,
    kw: [&[u64]; 2],
    clear_at: &[u64],
    seed: &[u8],
    more: &[usize],
) -> Result<[usize; 4], String> {
    // R8 reads the words of CLEAR below 2^14 alone, and all items and words of Kw lie below nclear.
    if ip.nclear > 1 << 14 {
        return Err("nclear passes the part of CLEAR that R8 reads".into());
    }
    let w = wirings(terms, ip)?;
    let mut x = mldsa::Xof::shake256();
    for part in [&w.gamma, &w.beta, &w.alpha] {
        x.absorb(&bytes_of(&part.iter().map(|&e| e as u64).collect::<Vec<_>>()));
    }
    for part in [kw[0], kw[1], clear_at] {
        x.absorb(&bytes_of(&[&[part.len() as u64], part].concat()));
    }
    let mut stream = x.with(seed).finish();
    let slots = 1usize << ip.nu;
    let drawn = 65 + (256 * stream.byte() as usize + stream.byte() as usize) % (slots - 64);
    let mut found = [4; 4];
    for s in [&[65, slots, drawn], more].concat() {
        if s < 65 || s > slots {
            return Err(format!("no proof has {s} used slots"));
        }
        for (hf, q) in [(0, Q), (1, Q2)] {
            let mut d = Draws { stream: &mut stream, hf, q, items: Vec::new() };
            let (links, eh) = (d.free(64 * 28), d.free(slots));
            let want = native(ip, s, &mut d, &links, &eh);
            let v = run(&w, ip, &Inputs { q, clear: clear_of(ip, &d.items, clear_at, kw[hf])?, links, eh })?;
            let (zero, ck, mut rows) = (Fh::int(0, q), &v[ip.ck.0 as usize..], [4; 4]);
            for j in 0..4 {
                let x = want.residual[j];
                for i in 0..4 {
                    if x != zero && (ck[i] == x || ck[i] + x == zero) {
                        rows[j] = i;
                    }
                }
                if rows[j] == 4 {
                    return Err(format!("half {hf}, s = {s}: no row of CK states check {}", j + 1));
                }
            }
            if v[ip.we.0 as usize..][..4 * slots] != want.e[..]
                || v[ip.wk.0 as usize..][..slots] != want.eq_key[..]
            {
                return Err(format!("half {hf}, s = {s}: WE or WK holds other values"));
            }
            found = rows;
        }
    }
    Ok(found)
}
