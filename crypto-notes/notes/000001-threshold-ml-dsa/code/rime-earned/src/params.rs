//! The parameters of a row. Where a name differs from the specification's, the field says so.
use crate::Digest;
use crate::Parties;
use crate::Party;
use crate::frame::h;
use mldsa::Set;

/// 2 gamma_2, the width of a cell of HighBits in both formats.
pub(crate) const CELL: u32 = 523_776;
/// The most places that a row refines in one polynomial, and the most scored rows.
pub(crate) const MOST_M: usize = 41;
pub(crate) const MOST_SCORED: usize = 7;
/// The most responses of one state.
pub(crate) const RESPONSES: usize = 4;
/// The integers of a row beside its counts and sizes.
pub(crate) const FIELDS: usize = 49;

/// How a key is shared.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    /// All T parties sign, and each holds one piece.
    Fixed,
    /// Any T of N sign, on replicated pieces.
    Pieces,
    /// Any T of N sign, on small groups and a polynomial.
    Groups,
}

/// A row of parameters, which a description names by its number.
#[derive(Clone, Debug)]
pub struct Row {
    pub(crate) number: u8,
    pub(crate) kind: Kind,
    pub(crate) set: Set,
    pub(crate) t: usize,
    pub(crate) n: usize,
    /// The size of a group with a seed, on small groups.
    pub(crate) h: usize,
    pub(crate) b1: u64,
    pub(crate) bw: u64,
    pub(crate) ba: u64,
    pub(crate) bb: u64,
    /// L0, L, L' and L''.
    pub(crate) l0: u32,
    pub(crate) l: u32,
    pub(crate) ratio: u32,
    pub(crate) fine: u32,
    pub(crate) m: usize,
    pub(crate) hw: usize,
    pub(crate) ha: usize,
    pub(crate) hb: usize,
    pub(crate) cw: u64,
    pub(crate) ca: u64,
    pub(crate) cb: u64,
    pub(crate) d0: u32,
    pub(crate) cap: u32,
    pub(crate) s0: u32,
    pub(crate) ng: usize,
    pub(crate) nk: usize,
    /// The number of candidates, and the bounds pk and sq of the filters.
    pub(crate) listed: usize,
    pub(crate) peak: u32,
    pub(crate) squares: u32,
    /// K, D and C.
    pub(crate) k: usize,
    pub(crate) price: u64,
    pub(crate) ceiling: u64,
    pub(crate) lm: u64,
    /// R1 and R2, the variances of a rest.
    pub(crate) x1: u64,
    pub(crate) x2: u64,
    /// X1 and X2 on replicated pieces, and the widths in thousandths on small groups.
    pub(crate) p1: u64,
    pub(crate) p2: u64,
    pub(crate) gam: u64,
    pub(crate) nb1: u32,
    pub(crate) nb2: u32,
    pub(crate) chi: u64,
    pub(crate) a1: u64,
    pub(crate) a2: u64,
    pub(crate) nr: u64,
    pub(crate) fm: u64,
    pub(crate) fe: u32,
    pub(crate) nc: u64,
    pub(crate) lv: u64,
    pub(crate) dl: u64,
    pub(crate) counts: Vec<u64>,
    pub(crate) sizes: Vec<Size>,
}
/// The groups of one size k on replicated pieces, with vk and the weights w(k, 1), w(k, 2) and so on.
#[derive(Clone, Debug)]
pub(crate) struct Size {
    pub k: usize,
    pub v: u64,
    pub w: Vec<i64>,
}

/// The counts up to and with the first zero.
fn levels(all: &[u64]) -> Vec<u64> {
    let (mut counts, mut open) = (Vec::new(), true);
    for z in 0..all.len() {
        if open {
            counts.push(all[z]);
        }
        open = open && all[z] != 0;
    }
    counts
}
fn kind_of(x: u64) -> Kind {
    match x {
        1 => Kind::Fixed,
        2 => Kind::Pieces,
        _ => Kind::Groups,
    }
}
/// A row from its integers, its counts and its sizes.
pub(crate) fn build(v: &[u64; FIELDS], counts: &[u64], sizes: Vec<Size>) -> Row {
    Row {
        number: v[0] as u8,
        kind: kind_of(v[1]),
        set: if v[2] == 65 { Set::MlDsa65 } else { Set::MlDsa87 },
        t: v[3] as usize,
        n: v[4] as usize,
        h: v[5] as usize,
        b1: v[6],
        bw: v[7],
        ba: v[8],
        bb: v[9],
        l0: v[10] as u32,
        l: v[11] as u32,
        ratio: v[12] as u32,
        fine: v[13] as u32,
        m: v[14] as usize,
        hw: v[15] as usize,
        ha: v[16] as usize,
        hb: v[17] as usize,
        cw: v[18],
        ca: v[19],
        cb: v[20],
        d0: v[21] as u32,
        cap: v[22] as u32,
        s0: v[23] as u32,
        ng: v[24] as usize,
        nk: v[25] as usize,
        listed: v[26] as usize,
        peak: v[27] as u32,
        squares: v[28] as u32,
        k: v[29] as usize,
        price: v[30],
        ceiling: v[31],
        lm: v[32],
        x1: v[33],
        x2: v[34],
        p1: v[35],
        p2: v[36],
        gam: v[37],
        nb1: v[38] as u32,
        nb2: v[39] as u32,
        chi: v[40],
        a1: v[41],
        a2: v[42],
        nr: v[43],
        fm: v[44],
        fe: v[45] as u32,
        nc: v[46],
        lv: v[47],
        dl: v[48],
        counts: levels(counts),
        sizes,
    }
}

fn put(out: &mut Vec<u8>, v: &[u64]) {
    for a in 0..v.len() {
        out.extend_from_slice(&v[a].to_le_bytes());
    }
}
fn put_size(out: &mut Vec<u8>, s: &Size) {
    put(out, &[s.k as u64, s.v]);
    for a in 0..s.w.len() {
        put(out, &[s.w[a] as u64]);
    }
}
fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}
/// The least common multiple of 1 to n.
fn lcm(n: usize) -> u64 {
    let mut out = 1;
    for a in 1..n as u64 + 1 {
        out = out / gcd(out, a) * a;
    }
    out
}

impl Row {
    /// The row of a number, if this build has it.
    pub fn find(number: u8) -> Option<Row> {
        crate::rows::find(number)
    }
    /// The number that a description carries.
    pub fn number(&self) -> u8 {
        self.number
    }
    /// How the key is shared.
    pub fn kind(&self) -> Kind {
        self.kind
    }
    /// The format of key and signature.
    pub fn format(&self) -> Set {
        self.set
    }
    /// The number N of parties.
    pub fn parties(&self) -> usize {
        self.n
    }
    /// The number T of signers.
    pub fn threshold(&self) -> usize {
        self.t
    }
    /// The number K of attempts in a session.
    pub fn attempts(&self) -> usize {
        self.k
    }
    /// The price D of a response, in attempts.
    pub fn price(&self) -> u64 {
        self.price
    }
    /// The ceiling C of a credit.
    pub fn ceiling(&self) -> u64 {
        self.ceiling
    }
    /// The number of samples of the key check, or 0 if the row has none.
    pub fn samples(&self) -> u64 {
        self.nc
    }
    /// The number of the party at bit 0 of a set.
    pub fn first_party(&self) -> Party {
        if self.kind == Kind::Groups { 0 } else { 1 }
    }
    /// The set of all N parties.
    pub fn everyone(&self) -> Parties {
        (1 << self.n) - 1
    }
    /// The polynomials of the first part of a vector, of the second, and of both.
    pub(crate) fn l1(&self) -> usize {
        self.set.params().l
    }
    pub(crate) fn k2(&self) -> usize {
        self.set.params().k
    }
    pub(crate) fn both(&self) -> usize {
        self.l1() + self.k2()
    }
    /// The coefficients of an image, and the scored rows.
    pub(crate) fn places(&self) -> usize {
        256 * self.k2()
    }
    pub(crate) fn scored(&self) -> usize {
        self.k2() - 1
    }
    /// The refined places of an attempt.
    pub(crate) fn refined(&self) -> usize {
        self.scored() * self.m
    }
    /// The terms of a challenge less its fixed coefficient, and the bytes of its value.
    pub(crate) fn terms(&self) -> usize {
        self.set.params().tau - 1
    }
    pub(crate) fn tilde(&self) -> usize {
        self.set.params().hash
    }
    /// Bytes of the set in Open, and of a tag.
    pub(crate) fn set_len(&self) -> usize {
        if self.kind == Kind::Fixed { 0 } else { 8 }
    }
    pub(crate) fn tag_len(&self) -> usize {
        if self.kind == Kind::Fixed { 0 } else { 32 }
    }
    /// g, the size of a holder set.
    pub(crate) fn holders(&self) -> usize {
        self.n - self.t + 1
    }
    /// A rest is kept as 2^10 den times its value.
    pub(crate) fn den(&self) -> u64 {
        match self.kind {
            Kind::Fixed => 1,
            Kind::Pieces => self.odd() << 12,
            Kind::Groups => lcm(self.holders()),
        }
    }
    /// The odd part of den.
    pub(crate) fn odd(&self) -> u64 {
        let whole = lcm(if self.t < self.holders() { self.t } else { self.holders() });
        whole >> whole.trailing_zeros()
    }
    /// w(k, inside), for a size k of the row and inside from 1 to min(k, T).
    pub(crate) fn weight(&self, k: usize, inside: usize) -> i64 {
        let mut found = 0;
        for a in 0..self.sizes.len() {
            if self.sizes[a].k == k {
                found = self.sizes[a].w[inside - 1];
            }
        }
        found
    }
    /// The steps dA and dB of two grids.
    pub(crate) fn coarse_step(&self) -> u32 {
        CELL / self.l
    }
    pub(crate) fn fine_step(&self) -> u32 {
        CELL / self.l / self.ratio
    }
    /// L* at a place of an attempt.
    pub(crate) fn steps(&self, p: usize) -> u32 {
        if p < 256 { self.l0 } else { self.l }
    }
    /// The row whose coarse grid is the grid of row 0.
    pub(crate) fn wide(&self) -> Row {
        let mut twin = self.clone();
        twin.l = self.l0;
        twin.ba = self.bw;
        twin.ha = self.hw;
        twin.ca = self.cw;
        twin
    }
    fn put_sizes(&self, out: &mut Vec<u8>) {
        for a in 0..self.sizes.len() {
            put_size(out, &self.sizes[a]);
        }
    }
    /// The record of the row: its integers in the order of the tables, its counts and its sizes.
    pub(crate) fn record(&self) -> Vec<u8> {
        let format = match self.set {
            Set::MlDsa44 => 44,
            Set::MlDsa65 => 65,
            Set::MlDsa87 => 87,
        };
        let mut x = Vec::new();
        put(&mut x, &[u64::from(self.number), self.kind as u64 + 1, format, self.t as u64, self.n as u64]);
        put(
            &mut x,
            &[self.h as u64, self.b1, self.bw, self.ba, self.bb, u64::from(self.l0), u64::from(self.l)],
        );
        put(&mut x, &[u64::from(self.ratio), u64::from(self.fine), self.m as u64, self.hw as u64]);
        put(&mut x, &[self.ha as u64, self.hb as u64, self.cw, self.ca, self.cb, u64::from(self.d0)]);
        put(&mut x, &[u64::from(self.cap), u64::from(self.s0), self.ng as u64, self.nk as u64]);
        put(&mut x, &[self.listed as u64, u64::from(self.peak), u64::from(self.squares), self.k as u64]);
        put(&mut x, &[self.price, self.ceiling, self.lm, self.x1, self.x2, self.p1, self.p2, self.gam]);
        put(&mut x, &[u64::from(self.nb1), u64::from(self.nb2), self.chi, self.a1, self.a2, self.nr]);
        put(&mut x, &[self.fm, u64::from(self.fe), self.nc, self.lv, self.dl]);
        put(&mut x, &[self.counts.len() as u64]);
        put(&mut x, &self.counts);
        self.put_sizes(&mut x);
        x
    }
    /// The digest of the row.
    pub(crate) fn digest(&self) -> Digest {
        h(b"row").part(&self.record()).public()
    }
}

/// The refined places of an attempt: m places below 256 for each scored row, each list increasing.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Places {
    pub m: usize,
    pub at: Vec<u8>,
}
impl Places {
    /// The row of entry x, from 1 on.
    pub(crate) fn row(&self, x: usize) -> usize {
        1 + x / self.m
    }
    /// The place of entry x among all places.
    pub(crate) fn place(&self, x: usize) -> usize {
        256 * self.row(x) + usize::from(self.at[x])
    }
}
