//! The packed form of a term list, in which the verifier's pins hold their tables: an encoder and a decoder.
//! A list has several packed strings, so the pinned digest fixes a file's bytes. The plain form of
//! aggregate-proof-system.md section 6 is the specified one; this one is smaller.
//!
//! The packed form lists dictionaries of coefficients, patterns of rows and templates, then the terms by
//! template: each distinct (run, coefficient) once with the set of tables that have it, and runs predicted
//! from the template's block before. Every field is a varint tagged with a channel, and a binary range coder
//! models each byte by its channel and its place in the varint. Coefficients in K are coded by family: raw,
//! X^z, an element of the Cantor basis, or sigma^-i(X^z) with sigma the Frobenius map.
use super::*;
use crate::det::HashMap;
use crate::outer::field::*;
mod read;
mod write;

/// A writer of LEB128 varints.
pub(super) struct Wr(pub(super) Vec<u8>);
impl Wr {
    /// Writes a varint.
    pub(super) fn v(&mut self, mut x: u64) {
        loop {
            let b = (x & 0x7f) as u8;
            x >>= 7;
            if x == 0 {
                self.0.push(b);
                break;
            }
            self.0.push(b | 0x80)
        }
    }
}
/// A reader of LEB128 varints.
struct Rd<'a> {
    b: &'a [u8],
    i: usize,
}
impl<'a> Rd<'a> {
    /// Reads a varint below 2^64.
    fn v(&mut self) -> Result<u64, &'static str> {
        let (mut x, mut s) = (0u64, 0);
        loop {
            let b = *self.b.get(self.i).ok_or("short")?;
            self.i += 1;
            if s >= 64 || (s == 63 && b > 1) {
                return Err("varint overflow");
            }
            x |= ((b & 0x7f) as u64) << s;
            if b & 0x80 == 0 {
                return Ok(x);
            }
            s += 7;
        }
    }
    /// Reads a varint as a usize.
    fn u(&mut self) -> Result<usize, &'static str> {
        usize::try_from(self.v()?).map_err(|_| "too large")
    }
    /// Reads a count of at most cap.
    fn n(&mut self, cap: usize) -> Result<usize, &'static str> {
        let n = self.u()?;
        if n > cap { Err("count out of range") } else { Ok(n) }
    }
}
/// sigma^-i(X^z) for i, z < 64: the Moore family. sigma^-i = sigma^(64 - i) on K, so each column is the 64
/// squarings of X^z.
pub(super) fn moore() -> &'static Vec<[u64; 64]> {
    static T: std::sync::OnceLock<Vec<[u64; 64]>> = std::sync::OnceLock::new();
    T.get_or_init(|| {
        let mut t = vec![[0u64; 64]; 64];
        for z in 0..64 {
            let mut x = 1u64 << z;
            for k in 0..64 {
                t[(64 - k) % 64][z] = x;
                x = ksq(x)
            }
        }
        t
    })
}
/// The Cantor basis, computed once.
fn cantor() -> &'static [u64; 64] {
    static T: std::sync::OnceLock<[u64; 64]> = std::sync::OnceLock::new();
    T.get_or_init(cantor_basis)
}
/// The Cantor basis and the Moore family by value.
pub(super) fn k_maps() -> (HashMap<u64, u8>, HashMap<u64, (u8, u8)>) {
    let cantor: HashMap<u64, u8> = cantor().iter().enumerate().map(|(i, &b)| (b, i as u8)).collect();
    let mut moo: HashMap<u64, (u8, u8)> = HashMap::default();
    for i in (1..64).rev() {
        for z in 0..64 {
            moo.insert(moore()[i][z], (i as u8, z as u8));
        }
    }
    (cantor, moo)
}
/// The weights of 0 and 1 add up to this.
const TOTAL: u16 = 2048;
/// A width below this calls for a shift.
const FLOOR: u32 = 1 << 24;
/// The width of the interval in the range coding of LZMA, where L is the interval's low end.
struct Width(u32);
impl Width {
    /// The width before any bit.
    const FULL: Width = Width(u32::MAX);
    /// The offset at which the part for 0 ends and the part for 1 begins.
    #[inline]
    fn split(&self, p: u16) -> u32 {
        self.0 / u32::from(TOTAL) * u32::from(p)
    }
    /// Keeps the part below or above the split `s`, and moves `p` towards the bit seen.
    #[inline]
    fn keep(&mut self, s: u32, p: &mut u16, upper: bool) {
        if upper {
            self.0 -= s;
            *p -= *p / 32;
        } else {
            self.0 = s;
            *p += (TOTAL - *p) / 32;
        }
    }
    /// Whether a shift is due.
    #[inline]
    fn is_short(&self) -> bool {
        self.0 < FLOOR
    }
}
/// The writer: L is the bytes of `head` followed by the four bytes of `tail`.
struct RcEnc {
    head: Vec<u8>,
    tail: u32,
    width: Width,
}
impl RcEnc {
    /// A writer that has coded no bit.
    fn new() -> Self {
        RcEnc { head: vec![0], tail: 0, width: Width::FULL }
    }
    /// Codes `b` (any nonzero value is 1) with the weight `p`, and updates `p`.
    fn bit(&mut self, p: &mut u16, b: u32) {
        let s = self.width.split(*p);
        self.width.keep(s, p, b != 0);
        if b != 0 {
            self.advance(s);
        }
        if self.width.is_short() {
            self.head.push((self.tail >> 24) as u8);
            self.tail <<= 8;
            self.width.0 <<= 8;
        }
    }
    /// Adds `s` to L; as L stays below 256^(length - 1), no carry reaches the first byte.
    fn advance(&mut self, s: u32) {
        let (sum, mut carry) = self.tail.overflowing_add(s);
        self.tail = sum;
        for byte in self.head.iter_mut().rev() {
            if !carry {
                break;
            }
            (*byte, carry) = byte.overflowing_add(1);
        }
    }
    /// The code word.
    fn finish(mut self) -> Vec<u8> {
        self.head.extend_from_slice(&self.tail.to_be_bytes());
        self.head
    }
}
/// The reader: `gap` is the distance of the code word above L, in 32 bits.
struct RcDec<'a> {
    word: &'a [u8],
    taken: usize,
    gap: u32,
    width: Width,
}
impl<'a> RcDec<'a> {
    /// A reader at the start of `word`, or None if its first byte is not 0.
    fn new(word: &'a [u8]) -> Option<Self> {
        if word.first() != Some(&0) {
            return None;
        }
        let mut dec = RcDec { word, taken: 1, gap: 0, width: Width::FULL };
        for _ in 0..4 {
            dec.take();
        }
        Some(dec)
    }
    /// Moves the next byte (0 past the end) into the low end of `gap`, dropping its top byte.
    #[inline]
    fn take(&mut self) {
        let byte = self.word.get(self.taken).copied().unwrap_or(0);
        self.gap = (self.gap << 8) | u32::from(byte);
        self.taken += 1;
    }
    /// Reads a bit with the weight `p`, and updates `p`.
    #[inline]
    fn bit(&mut self, p: &mut u16) -> u32 {
        if self.width.is_short() {
            self.width.0 <<= 8;
            self.take();
        }
        let s = self.width.split(*p);
        let upper = self.gap >= s;
        if upper {
            self.gap -= s;
        }
        self.width.keep(s, p, upper);
        u32::from(upper)
    }
    /// Whether more bytes were taken than the word has.
    fn overrun(&self) -> bool {
        self.taken > self.word.len()
    }
    /// Whether the bytes taken, with one for a pending shift, are exactly the word.
    fn exact(&self) -> bool {
        self.taken + usize::from(self.width.is_short()) == self.word.len()
    }
}
/// A template's entries from its rows, in increasing key, and the patterns: bucketed by matrix, so that they
/// come out sorted by (sel, r, c) when each pattern's columns increase, and sorted otherwise. Refuses a
/// column past 63, a repeated place and an empty template.
fn tpl_entries(rb: u8, rows: &[(u64, usize, u8)], pd: &[Vec<(u8, E)>]) -> Result<Vec<Ent>, &'static str> {
    let mut by: [Vec<Ent>; 4] = Default::default();
    for &(key, p, s) in rows {
        let (sel, row) = ((key & 3) as usize, key >> 2);
        if row >> rb != 0 {
            return Err("row");
        }
        for &(c, e) in &pd[p] {
            if c as usize + s as usize >= 64 {
                return Err("column");
            }
            by[sel].push(Ent { sel: sel as u8, r: row as u8, c: c + s, e: e.0 })
        }
    }
    let mut ents: Vec<Ent> = Vec::with_capacity(by.iter().map(|v| v.len()).sum());
    for v in by {
        ents.extend(v)
    }
    if ents.windows(2).any(|w| (w[0].sel, w[0].r, w[0].c) > (w[1].sel, w[1].r, w[1].c)) {
        ents.sort_by_key(|e| (e.sel, e.r, e.c))
    }
    if ents.windows(2).any(|w| (w[0].sel, w[0].r, w[0].c) == (w[1].sel, w[1].r, w[1].c)) || ents.is_empty() {
        return Err("template");
    }
    Ok(ents)
}
/// The work budget of the decoder: entries of patterns, rows of templates and entries of templates together,
/// per byte of the unpacked fields (honest forms spend under one), plus BUDGET_BASE.
const BUDGET_PER_BYTE: usize = 4;
const BUDGET_BASE: usize = 1 << 16;
/// The records that a move-to-front list keeps.
const MTF: usize = 16;
/// Every (a, z) with sigma^-a(X^z) equal to a value.
fn moore_aliases() -> HashMap<u64, Vec<(u8, u8)>> {
    let mut m: HashMap<u64, Vec<(u8, u8)>> = HashMap::default();
    for a in 0..64 {
        for z in 0..64 {
            m.entry(moore()[a][z]).or_default().push((a as u8, z as u8))
        }
    }
    m
}
/// The longest generated run, of three columns or more, at the start of a row: consecutive columns whose
/// coefficients are sigma^-a(X^(z + j)) on one limb l. Returns (l, a, z, length).
fn gen_run(cs: &[(u8, E)], aliases: &HashMap<u64, Vec<(u8, u8)>>) -> Option<(usize, u8, u8, usize)> {
    let (c0, k0) = cs[0];
    let nz: Vec<usize> = (0..ED).filter(|&l| k0.0[l] != 0).collect();
    if nz.len() != 1 {
        return None;
    }
    let l = nz[0];
    let mut best: Option<(usize, u8, u8, usize)> = None;
    for &(a, z) in aliases.get(&k0.0[l])? {
        let mut n = 1;
        while n < cs.len()
            && (z as usize + n) < 64
            && cs[n].0 as usize == c0 as usize + n
            && cs[n].1 == {
                let mut e = E::ZERO;
                e.0[l] = moore()[a as usize][z as usize + n];
                e
            }
        {
            n += 1
        }
        if n >= 3 && best.is_none_or(|b| n > b.3) {
            best = Some((l, a, z, n))
        }
    }
    best
}
/// A value of K by its family: (0, raw), (1, X^z), (2, beta_i) or (3, sigma^-i(X^z)).
pub(super) fn k_code(k: u64, cantor: &HashMap<u64, u8>, moo: &HashMap<u64, (u8, u8)>) -> (u8, u64) {
    if k.count_ones() == 1 {
        (1, k.trailing_zeros() as u64)
    } else if let Some(&i) = cantor.get(&k) {
        (2, i as u64)
    } else if let Some(&(i, z)) = moo.get(&k) {
        (3, i as u64 | (z as u64) << 6)
    } else {
        (0, k)
    }
}
/// The value of K that a family and its argument name.
pub(super) fn k_value(kind: u8, x: u64) -> Result<u64, &'static str> {
    match kind {
        0 => Ok(x),
        1 if x < 64 => Ok(1 << x),
        2 if x < 64 => Ok(cantor()[x as usize]),
        3 if x < 4096 => Ok(moore()[(x & 63) as usize][(x >> 6) as usize]),
        _ => Err("bad K family"),
    }
}

/// The channels of the fields.
mod ch {
    pub const HDR: u8 = 0;
    pub const KFAM: u8 = 1;
    pub const KARG: u8 = 2;
    pub const CNT: u8 = 3;
    pub const CLIMB: u8 = 4;
    pub const CKIDX: u8 = 5;
    pub const PITEMS: u8 = 6;
    pub const ITEM: u8 = 7;
    pub const GLEN: u8 = 8;
    pub const THEAD: u8 = 9;
    pub const ROWN: u8 = 10;
    pub const ROWOP: u8 = 11;
    pub const PIDX: u8 = 12;
    pub const SHIFT: u8 = 13;
    pub const KSTEP: u8 = 14;
    pub const SSTEP: u8 = 15;
    pub const DROPN: u8 = 16;
    pub const DROP: u8 = 17;
    pub const SETN: u8 = 18;
    pub const SETT: u8 = 19;
    pub const NBLK: u8 = 20;
    pub const SETID: u8 = 21;
    pub const NRUN: u8 = 22;
    pub const THDR: u8 = 23;
    pub const MTF: u8 = 24;
    pub const TRI: u8 = 25;
    pub const MTF2: u8 = 28;
    pub const REC: u8 = 29;
    pub const STR: u8 = 32;
    pub const COEF: u8 = 33;
    pub const N: usize = 34;
}
/// The fields as varints, each byte kept with its channel.
struct Sink {
    plain: Vec<u8>,
    chs: Vec<u8>,
}
impl Sink {
    /// Adds a varint on a channel.
    fn v(&mut self, c: u8, mut x: u64) {
        loop {
            let b = (x & 0x7f) as u8;
            x >>= 7;
            self.plain.push(if x == 0 { b } else { b | 0x80 });
            self.chs.push(c);
            if x == 0 {
                break;
            }
        }
    }
    /// Adds a signed value, zigzagged.
    fn z(&mut self, c: u8, x: i64) {
        self.v(c, ((x << 1) ^ (x >> 63)) as u64)
    }
}
/// Where the decoder reads its fields.
trait Source {
    /// The next byte of a field on channel c, at place at of its varint.
    fn byte(&mut self, c: u8, at: usize) -> Result<u8, &'static str>;
    /// A varint below 2^64.
    fn v(&mut self, c: u8) -> Result<u64, &'static str> {
        let (mut x, mut s) = (0u64, 0);
        loop {
            let b = self.byte(c, s / 7)?;
            if s >= 64 || (s == 63 && b > 1) {
                return Err("varint overflow");
            }
            x |= ((b & 0x7f) as u64) << s;
            if b & 0x80 == 0 {
                return Ok(x);
            }
            s += 7;
        }
    }
    /// A zigzagged signed value.
    fn z(&mut self, c: u8) -> Result<i64, &'static str> {
        let x = self.v(c)?;
        Ok((x >> 1) as i64 ^ -((x & 1) as i64))
    }
    /// A varint as a usize.
    fn u(&mut self, c: u8) -> Result<usize, &'static str> {
        usize::try_from(self.v(c)?).map_err(|_| "too large")
    }
    /// A count of at most cap.
    fn n(&mut self, c: u8, cap: usize) -> Result<usize, &'static str> {
        let n = self.u(c)?;
        if n > cap { Err("count out of range") } else { Ok(n) }
    }
    /// Whether every byte has been read.
    fn done(&self) -> bool;
    /// The number of bytes of the fields in all, for the work budget.
    fn plain_len(&self) -> usize;
}
/// The coded source: each byte by a tree of 256 probabilities chosen by its channel and its place in the
/// varint (0, 1, 2 or later), and at most n bytes.
struct CodedSrc<'a> {
    d: RcDec<'a>,
    probs: Vec<u16>,
    left: usize,
    n: usize,
}
impl<'a> Source for CodedSrc<'a> {
    fn byte(&mut self, c: u8, at: usize) -> Result<u8, &'static str> {
        if self.left == 0 {
            return Err("short");
        }
        self.left -= 1;
        let base = ((c as usize) * 3 + at.min(2)) * 256;
        let mut m = 1usize;
        for _ in 0..8 {
            m = m << 1 | self.d.bit(&mut self.probs[base + m]) as usize
        }
        if self.d.overrun() {
            return Err("coded bytes overrun");
        }
        Ok((m & 255) as u8)
    }
    fn done(&self) -> bool {
        self.left == 0
    }
    fn plain_len(&self) -> usize {
        self.n
    }
}
/// Codes the fields.
fn rc_pack(s: &Sink) -> Vec<u8> {
    let mut w = Wr(Vec::new());
    w.0.extend_from_slice(b"TRC2");
    w.v(s.plain.len() as u64);
    let mut probs = vec![1024u16; ch::N * 3 * 256];
    let mut e = RcEnc::new();
    let mut at = 0usize;
    for (i, (&x, &c)) in s.plain.iter().zip(&s.chs).enumerate() {
        let base = ((c as usize) * 3 + at.min(2)) * 256;
        let mut m = 1usize;
        for k in (0..8).rev() {
            let bit = (x >> k & 1) as u32;
            e.bit(&mut probs[base + m], bit);
            m = m << 1 | bit as usize
        }
        at = if x & 0x80 == 0 || s.chs.get(i + 1) != Some(&c) { 0 } else { at + 1 };
    }
    w.0.extend_from_slice(&e.finish());
    w.0
}

/// The packed form of a term list.
pub trait Pack {
    /// The packed bytes.
    fn encode(&self) -> Vec<u8>;
    /// The list that packed bytes hold; refuses malformed bytes (the last one may stay unread), and any list that Terms::check_form
    /// refuses.
    fn decode(b: &[u8]) -> Result<Terms, &'static str>;
}
impl Pack for Terms {
    fn encode(&self) -> Vec<u8> {
        rc_pack(&write::sink(self))
    }
    fn decode(b: &[u8]) -> Result<Terms, &'static str> {
        if b.len() < 4 || &b[..4] != b"TRC2" {
            return Err("not a TRC2 term list");
        }
        let mut r = Rd { b, i: 4 };
        let n = r.n(1 << 24)?;
        let body = &b[r.i..];
        if body.len() < 5 || body.len() > 2 * n + 64 || n > 8 * body.len() + 4096 {
            return Err("coded length");
        }
        let d = RcDec::new(body).ok_or("coded form")?;
        let mut s = CodedSrc { d, probs: vec![1024u16; ch::N * 3 * 256], left: n, n };
        let t = read::parse(&mut s)?;
        if !s.done() || !s.d.exact() {
            return Err("trailing bytes");
        }
        Ok(t)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_set_of_tables_whose_sum_overflows_is_refused() {
        let mut s = Sink { plain: vec![], chs: vec![] };
        [6, 6, 1, 2, 6, 6, 5, 6, 6, 5].into_iter().for_each(|x| s.v(ch::HDR, x));
        (0..4).for_each(|_| s.v(ch::CNT, 0));
        [(ch::SETN, 1), (ch::SETN, 2), (ch::SETT, 1), (ch::SETT, u64::MAX)]
            .into_iter()
            .for_each(|(c, x)| s.v(c, x));
        assert_eq!(Terms::decode(&rc_pack(&s)), Err("type set"))
    }
    #[cfg(all(feature = "wide", not(feature = "small")))]
    #[test]
    fn each_pinned_list_decodes_and_takes_no_more_bytes() {
        use aggregate_verify::prover as pins;
        let outer =
            [pins::pins_module(), pins::pins_ring(), pins::pins_tree(), pins::pins(), pins::any::pins()];
        for p in outer.into_iter().flatten().map(|p| &p.pin).chain(pins::pins_middle()) {
            assert!(Terms::decode(p.terms()).is_ok() && Terms::decode(&[p.terms(), &[0]].concat()).is_err())
        }
    }
}
