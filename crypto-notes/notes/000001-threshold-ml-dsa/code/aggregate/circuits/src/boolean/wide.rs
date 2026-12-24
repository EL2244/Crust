//! The slot of the inner proof for unregistered keys: 32 lanes of 32 blocks of 128 steps.
//! Thirty blocks run the block circuit, one for each polynomial of ExpandA, and blocks 30 and 31 run
//! the signature circuit (specs/unregistered-keys.md, section 4).
//! A record's public words are committed words of lanes 30 and 31, and link 3 ties them to the record.
//! The same link ties each copy in `Dst` to its source (specs/unregistered-keys.md, section 5).
use crate::boolean::circuit::*;
use crate::boolean::field::*;
use crate::boolean::keccak::RC;
use crate::boolean::linear_check::Plan;
use crate::boolean::slot::Layout;

/// The log2 of the words of a lane of the slot.
pub const TL: usize = 12;
/// The log2 of the steps of a block.
pub const BL: usize = 7;
/// The log2 of the words of a lane of the signature circuit.
pub const SL: usize = 8;
/// The blocks that run the block circuit, one for each polynomial of ExpandA.
pub const POLYS: usize = 30;
/// The offset in each lane of the signature circuit's first word: block 30, step 0.
pub const SIG_AT: usize = POLYS << BL;
/// The bits of `idx` in the tables of both small circuits.
pub const IDX: usize = 13;
/// The word coordinates of the point that `Wide::table_at` takes.
pub const WORD_BITS: usize = 14;
/// The base word and the count of word coordinates of links 0 to 3 on `O1`.
pub const LINKS: [(usize, usize); 4] = [(28 << TL, 14), (28 << TL, 13), (31 << TL, 12), (30 << TL, 13)];
/// The bits of an address of lanes 30 and 31.
pub const ADDR: usize = 13;
/// The first step of rho in lane 30 of each block.
pub const RHO_AT: usize = 120;
/// The step of `D_b` in lane 30 of each block.
pub const D_AT: usize = 124;
/// The first step of the copies in lane 31.
pub const COPY_AT: usize = 96;
/// The bit planes of a coefficient of `A_hat`.
pub const PLANES: usize = 23;
/// The bit planes of a coefficient of `t1`.
pub const T1_PLANES: usize = 10;
/// The words of a record: rho (4), the planes of `t1` (240), then mu (8).
pub const ROW: usize = 252;
/// A record as words.
pub type Row = [u64; ROW];
/// The words of a column of `O1`; used ranges of the slot are whole columns.
const COLUMN: usize = 1024;

/// The slot circuit for unregistered keys, with the two small circuits that it is built from.
pub struct Wide {
    /// The block circuit, with its generic rows filled with empty ones to 1,024.
    pub block: Circuit,
    /// The signature circuit.
    pub sig: Circuit,
    /// The layout of the signature circuit's words.
    pub sig_layout: Layout,
    /// The whole slot: unit `5 b + i` and generic row `2048 b + g` come from block `b`.
    pub full: Circuit,
    /// The linear check's plans of the block circuit and of the signature circuit.
    pub plans: [Plan; 2],
}
/// The slot word that holds word `j` of block `b`'s circuit.
pub const fn block_word(b: usize, j: usize) -> usize {
    (j >> BL << TL) + (b << BL) + (j & ((1 << BL) - 1))
}
/// The slot word that holds word `j` of the signature circuit.
pub const fn sig_word(j: usize) -> usize {
    (j >> SL << TL) + SIG_AT + (j & ((1 << SL) - 1))
}
/// The slot word at address `a`.
pub const fn word_at(a: usize) -> usize {
    LINKS[3].0 + a
}
/// The pair `(r, c)` such that block `b` computes `A_hat[r][c]`, for `b < 30`.
pub const fn poly(b: usize) -> (usize, usize) {
    let (k, y) = (b & 7, b >> 3);
    if k < 6 { (k, y) } else { (k - 6 + 2 * y, 4) }
}
/// The word `D_b = c + 256 r` that follows rho in block `b`.
pub const fn index_word(b: usize) -> u64 {
    (poly(b).1 + 256 * poly(b).0) as u64
}
/// The address of step `t` of block `k + 8 y` in lane 31.
const fn lane31(k: usize, y: usize, t: usize) -> usize {
    (1 << TL) + ((k + 8 * y) << BL) + t
}
/// The address of plane `e` of `t1[k]`, coefficients `64 y` to `64 y + 63`.
pub const fn t1_at(k: usize, y: usize, e: usize) -> usize {
    lane31(k, y, if e < 4 { 92 + e } else { 115 + e })
}
/// The address of word `i` of mu, in block 31 of lane 31.
pub const fn mu_at(i: usize) -> usize {
    lane31(7, 3, 112 + i)
}
/// Each copy in `Dst` with its source: plane `e` of `A_hat[k][4]`, coefficients `64 y` to `64 y + 63`.
pub fn copies() -> impl Iterator<Item = (usize, usize)> {
    (0..6).flat_map(|k| {
        (0..4).flat_map(move |y| {
            (0..PLANES).map(move |e| (lane31(k, y, COPY_AT + e), lane31(6 + (k & 1), k >> 1, y + 4 * e)))
        })
    })
}
/// Each address of `Pub`.
pub fn public() -> impl Iterator<Item = usize> {
    let rho = (0..POLYS).flat_map(|b| (RHO_AT..128).map(move |t| (b << BL) + t));
    let t1 = (0..24)
        .flat_map(|x| (92..COPY_AT).chain(COPY_AT + PLANES..128).map(move |t| lane31(x % 6, x / 6, t)));
    rho.chain(t1).chain((0..8).map(mu_at))
}
/// The addresses that hold word `x` of a record.
pub fn places(x: usize) -> Vec<usize> {
    match x {
        0..4 => (0..POLYS).map(|b| (b << BL) + RHO_AT + x).collect(),
        4..244 => vec![t1_at((x - 4) / 40, (x - 4) % 40 / T1_PLANES, (x - 4) % T1_PLANES)],
        _ => vec![mu_at(x - 244)],
    }
}
/// The record of the key `pk` and the message hash `mu`.
pub fn row(pk: &[u8; 1952], mu: &[u8; 64]) -> Row {
    let le = |b: &[u8]| b.iter().rev().fold(0u64, |a, x| a << 8 | *x as u64);
    let mut r = [0; ROW];
    for i in 0..4 {
        r[i] = le(&pk[8 * i..8 * i + 8])
    }
    for n in 0..6 * 256 {
        let t = le(&pk[32 + 10 * n / 8..][..2]) >> (10 * n % 8);
        for e in 0..T1_PLANES {
            r[4 + T1_PLANES * (n / 64) + e] |= (t >> e & 1) << (n % 64)
        }
    }
    for i in 0..8 {
        r[244 + i] = le(&mu[8 * i..8 * i + 8])
    }
    r
}
/// Link 3's point `(cs, cw)` from its challenge `u`.
/// The powers `u`, `u^2`, `u^4` and so on give 13 coordinates of `cw`, then `n` of `cs`.
pub fn point(u: E, n: usize) -> (Vec<E>, Vec<E>) {
    let mut cw: Vec<E> = core::iter::successors(Some(u), |x| Some(x.sqr())).take(ADDR + n).collect();
    (cw.split_off(ADDR), cw)
}
/// The record table at `(cs, cw)`, where slot `first + i` holds `rows[i]` and other slots hold zero.
/// Panics if the rows pass the last slot.
pub fn value(rows: &[Row], first: usize, cs: &[E], cw: &[E]) -> E {
    let (s, a) = (eq_table(cs), eq_table(cw));
    assert!(first + rows.len() <= s.len(), "more records than slots");
    let coef: Vec<E> = (0..ROW).map(|x| places(x).iter().map(|p| a[*p]).sum()).collect();
    let index: E = (0..POLYS).map(|b| a[(b << BL) + D_AT] * K(index_word(b))).sum();
    let entry = |r: &Row| {
        let mut acc = EAcc::default();
        r.iter().zip(&coef).for_each(|(w, c)| acc.add_prod_k(*c, K(*w)));
        acc.reduce() + index
    };
    rows.iter().zip(&s[first..]).map(|(r, s)| *s * entry(r)).sum()
}
/// Link 3's weight of each address: bit `b` of the word at address `a` weighs this value times `X^b`.
pub fn word_weights(cw: &[E]) -> Vec<E> {
    let e = eq_table(cw);
    let mut m = vec![E::ZERO; 1 << ADDR];
    public().for_each(|a| m[a] += e[a]);
    for (a, src) in copies() {
        m[a] += e[a];
        m[src] += e[a]
    }
    m
}
/// Puts four copies of `one` after the first 8 coordinates of a point on the plane block's words.
/// The result is a point on link 0's or link 1's word coordinates.
pub fn on_block_l<T: Clone>(wd: &[T], one: &T) -> Vec<T> {
    [&wd[..SL], &vec![one.clone(); TL - SL][..], &wd[SL..]].concat()
}
/// The word coordinates of the linear check's point that a circuit with `tl` step bits reads.
pub fn own_point<T: Clone>(p_j: &[T], tl: usize) -> Vec<T> {
    [&p_j[..tl], &p_j[TL..]].concat()
}

/// Renames each word of the expression `x` by `f`.
fn moved(x: &WordExpr, f: impl Fn(usize) -> usize) -> WordExpr {
    let term = |t: &Term| match *t {
        Term::Rot { word, mask, rot } => Term::Rot { word: f(word as usize) as u32, mask, rot },
        Term::Spread { word, bit, mask } => Term::Spread { word: f(word as usize) as u32, bit, mask },
    };
    WordExpr { terms: x.terms.iter().map(term).collect(), konst: x.konst }
}
impl Wide {
    /// Builds the slot from the given block circuit.
    /// Panics unless both circuits have the units, rows and used words that the slot expects.
    pub fn new(mut block: Circuit) -> Self {
        let (sig, sig_layout) = crate::boolean::slot::wide_signature_circuit();
        let rows = 1 << (IDX - 3);
        assert!(block.gen_rows.len() <= rows && sig.gen_rows.len() <= rows && sig.gen_rows.len() > rows / 2);
        block.gen_rows.resize(rows, GenRow::default());
        for (c, tl) in [(&block, BL), (&sig, SL)] {
            let at = |u: usize| ((u / 5) << BL) + 24 * (u % 5);
            assert!(c.tl == tl && c.units.len() == 5 << (tl - BL));
            assert!(c.units.iter().enumerate().all(|(u, x)| x.t0 == at(u) && x.rc == RC));
            crate::boolean::rounds::validate(c)
        }
        // Lane 30 from step 125 holds public zeros. Lane 31 from step 92 holds public words and copies.
        // So the block circuit uses none of these words.
        let (free, ends) = ((31 << BL) + 4 * PLANES, (30 << BL) + D_AT + 1..31 << BL);
        assert!(block.used.iter().all(|u| u.1 <= free && (u.1 <= ends.start || u.0 >= ends.end)));
        assert!(sig_layout.plane_base == 28 << SL && sig_word(sig_layout.tr[0]) == word_at(mu_at(0)));
        let mut full =
            Circuit { tl: TL, units: vec![], gen_rows: vec![GenRow::default(); 16 << TL], used: vec![] };
        let mut columns = [false; (32 << TL) / COLUMN];
        let mut put = |c: &Circuit, b: usize, f: &dyn Fn(usize) -> usize| {
            for u in &c.units {
                let input = core::array::from_fn(|l| moved(&u.input[l], f));
                full.units.push(Unit { t0: (b << BL) + u.t0, rc: u.rc.clone(), input })
            }
            for (g, r) in c.gen_rows.iter().enumerate() {
                let [a1, b1, c1, a2, b2, c2] =
                    [&r.a1, &r.b1, &r.c1, &r.a2, &r.b2, &r.c2].map(|x| moved(x, f));
                full.gen_rows[(b << (BL + 4)) + g] = GenRow { a1, b1, c1, a2, b2, c2 }
            }
            c.used.iter().flat_map(|u| u.0..u.1).for_each(|j| columns[f(j) / COLUMN] = true)
        };
        for b in 0..POLYS {
            put(&block, b, &|j| block_word(b, j))
        }
        put(&sig, POLYS, &sig_word);
        // Link 3 reads lanes 30 and 31, so their columns are always committed.
        columns[LINKS[3].0 / COLUMN..].fill(true);
        for (i, _) in columns.iter().enumerate().filter(|x| *x.1) {
            match full.used.last_mut() {
                Some(r) if r.1 == i * COLUMN => r.1 += COLUMN,
                _ => full.used.push((i * COLUMN, (i + 1) * COLUMN)),
            }
        }
        Self { plans: [Plan::new(&block), Plan::new(&sig)], block, sig, sig_layout, full }
    }
    /// Builds the slot with the block circuit that runs ExpandA.
    pub fn build() -> Self {
        Self::new(crate::boolean::slot::expand::block().0)
    }
    /// The table of the signature circuit (`which` is 0) or the block circuit (`which` is 1).
    /// The point `col` starts with 14 word coordinates, of which the circuit reads its own low ones.
    pub fn table_at(&self, which: usize, row: &[E], col: &[E], lambda: E) -> E {
        let c = [&self.sig, &self.block][which];
        let col = [&col[..c.log_words()], &col[WORD_BITS..]].concat();
        crate::boolean::linear_check::closing::table_at(c, &[], row, &col, lambda)
    }
}
