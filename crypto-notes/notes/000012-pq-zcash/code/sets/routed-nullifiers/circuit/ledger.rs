//! What consensus computes: schedule, tile keys, entries, trees, tiles, covers and the statement of a part (sections
//! 2.1 to 2.5).
pub use prover::hash::{h, h3, Dg};
pub const fn tw(dom: u64, idx: u64) -> u64 {
    8 << 54 | dom << 44 | idx
}
macro_rules! doms { ($($n:ident = $v:expr),*) => { $(pub const $n: u64 = $v;)* } }
doms!(
    PK = 1,
    CM = 2,
    LEAF = 3,
    MK = 4,
    CK = 5,
    DUM = 6,
    ID = 7,
    LAB = 8,
    PAD = 9,
    TL = 10,
    TILE = 11,
    NOTE = 12,
    COV = 13,
    LIST = 14,
    EMPTY = 15,
    CH = 16,
    PIN = 17,
    STMT = 18,
    FILL = 19
);
pub const Z: Dg = [0; 4];
pub const K: usize = 7;
pub const Q: u64 = 126;
pub const B: u64 = 3;
pub const LOG_L: u32 = 12;
pub const DLIST: usize = 14;
/// bits of the label slots 1 to 4; slot 5 is the era node's
pub const ELL: [u32; 5] = [29, 31, 33, 35, 0];
pub fn hw(t: u64, w: &[u64]) -> Dg {
    let g = |i: usize| *w.get(i).unwrap_or(&0);
    h(t, &std::array::from_fn(g), &std::array::from_fn(|i| g(4 + i)))
}
pub fn empty() -> Dg {
    hw(tw(EMPTY, 0), &[])
}
pub fn chain(w: &[u64]) -> Dg {
    w.chunks(8).enumerate().fold([w.len() as u64, 0, 0, 0], |s, (i, c)| hw(tw(STMT, i as u64), &[&s[..], c].concat()))
}
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Node {
    pub a: u64,
    pub b: u64,
    pub slot: usize,
    pub extra: bool,
}
fn t(w: u64, k: u64) -> u64 {
    if w == 0 || k == 0 { 1 } else { t(w - 1, k) + t(w, k - 1) }
}
/// the schedule node v[b]
pub fn node(b: u64) -> Node {
    let (mut a, mut w, mut k) = ((b - 1) / Q * Q, 4, 5);
    if b % Q == 0 {
        return Node { a, b, slot: 5, extra: false };
    }
    loop {
        let m = a + t(w - 1, k);
        if b == m {
            return Node { a, b, slot: w as usize, extra: false };
        }
        if b < m {
            w -= 1
        } else {
            a = m;
            k -= 1
        }
    }
}
pub fn unit(x: u64) -> Node {
    let v = node(x + 1);
    if v.slot == 1 { v } else { Node { a: x, b: x + 1, slot: v.slot - 1, extra: true } }
}
pub fn canon(mut f: u64) -> Vec<Node> {
    let mut o = vec![];
    while f > 0 {
        o.push(node(f));
        f = node(f).a
    }
    o.reverse();
    o
}
/// the tweak of a node's point: its label, or the identifier for an era node
pub fn point(v: &Node) -> u64 {
    if v.slot == 5 { tw(ID, v.a / Q) } else { tw(LAB, v.b << 1 | v.extra as u64) }
}
/// tweaks of an entry filed at e: identifier, label slots 1 to 4, next identifier; then the bridge flag
pub fn entry_tweaks(e: u64) -> [u64; 7] {
    let j = e / Q;
    let a: Vec<Node> = (e + 1..(j + 1) * Q).map(node).filter(|v| v.a <= e).chain([unit(e)]).collect();
    let l = |w: usize| a.iter().find(|v| v.slot == w).map_or(tw(PAD, e << 3 | w as u64), point);
    [tw(ID, j), l(1), l(2), l(3), l(4), tw(ID, j + 1), (e >= (j + 1) * Q - B) as u64]
}
const fn mask(l: u32) -> u64 {
    (1 << l) - 1
}
/// identifier (4 words), labels (2 words), bridge or zeros (4 words); a label is the low bits of the first word
pub fn entry(mk: &Dg, e: u64) -> Vec<u64> {
    let t = entry_tweaks(e);
    let r: Vec<u64> = (0..4).map(|i| hw(t[1 + i], mk)[0] & mask(ELL[i])).collect();
    [&hw(t[0], mk)[..], &[r[3] | r[0] << 35, r[2] | r[1] << 33], &if t[6] == 1 { hw(t[5], mk) } else { Z }].concat()
}
/// A tile key: 184 bits in three words, most significant first, with a zero last byte.
pub type Key = [u64; 3];
pub const TOP: Key = [!0, !0, !255];
fn join(r: u64, l: u32, p: &[u64]) -> Key {
    if l == 0 {
        [p[0], p[1], p[2] & !255]
    } else {
        [r << (64 - l) | p[0] >> l, p[0] << (64 - l) | p[1] >> l, (p[1] << (64 - l) | p[2] >> l) & !255]
    }
}
pub fn key(mk: &Dg, v: &Node) -> Key {
    let l = ELL[v.slot - 1];
    join(hw(point(v), mk)[0] & mask(l), l, &hw(tw(ID, v.a / Q), mk))
}
/// Ext(E, e, v)
pub fn ext(e: &[u64], v: &Node) -> Key {
    let l = ELL[v.slot - 1];
    join([e[4] >> 35, e[5] >> 33, e[5] & mask(33), e[4] & mask(35), 0][v.slot - 1], l, e)
}
pub type Path = Vec<(usize, [Dg; 2])>;
/// Ternary tagged tree; only the filled prefix of each level is stored.
pub struct Tree {
    lv: Vec<Vec<Dg>>,
    pad: Vec<Dg>,
}
impl Tree {
    pub fn new(dom: u64, d: usize, l: Vec<Dg>, p: Dg) -> Tree {
        let mut t = Tree { lv: vec![l], pad: vec![p] };
        for i in 0..d {
            let (w, p) = (tw(dom, i as u64 + 1), t.pad[i]);
            let v = (0..t.lv[i].len().div_ceil(3))
                .map(|j| h3(w, &t.at(i, 3 * j), &t.at(i, 3 * j + 1), &t.at(i, 3 * j + 2)))
                .collect();
            t.lv.push(v);
            t.pad.push(h3(w, &p, &p, &p));
        }
        t
    }
    fn at(&self, l: usize, i: usize) -> Dg {
        *self.lv[l].get(i).unwrap_or(&self.pad[l])
    }
    pub fn root(&self) -> Dg {
        self.at(self.lv.len() - 1, 0)
    }
    pub fn path(&self, mut i: usize) -> Path {
        (0..self.lv.len() - 1)
            .map(|l| {
                let p = i % 3;
                let s: Vec<Dg> = (0..3).filter(|&x| x != p).map(|x| self.at(l, i - p + x)).collect();
                i /= 3;
                (p, [s[0], s[1]])
            })
            .collect()
    }
}
/// root, point, interval, size, and era | 2^depth << 20 | 2^(slot-1) << 48
pub type Rec = [u64; 8];
pub const NULL: Rec = [0, 0, 0, 0, 0, 0xffff_ffff, 0, 0];
pub struct Tile {
    pub v: Node,
    pub a: u64,
    pub b: u64,
    pub u: Vec<Key>,
    pub t: Tree,
    pub rec: Rec,
}
/// depth: the least one, or a larger one to stand in for a full tile
pub fn tile(v: Node, a: u64, b: u64, mut u: Vec<Key>, depth: Option<usize>) -> Tile {
    let n = u.len();
    u.push([0; 3]);
    u.sort();
    let m = n / 3 + 1;
    u.resize(3 * m + 1, TOP);
    let d = depth.unwrap_or((0..).find(|&d| 3 * 3usize.pow(d) > n).unwrap() as usize);
    let t = Tree::new(
        TILE,
        d,
        (0..m).map(|i| hw(tw(TL, 0), &u[3 * i..3 * i + 4].concat())).collect(),
        hw(tw(TL, 0), &[TOP; 4].concat()),
    );
    let r = t.root();
    Tile {
        v,
        a,
        b,
        u,
        t,
        rec: [r[0], r[1], r[2], r[3], point(&v), a | b << 32, n as u64, v.a / Q | 1 << (20 + d) | 1 << (47 + v.slot)],
    }
}
#[derive(Clone, Default)]
pub struct Gap {
    pub keys: [u64; 12],
    pub g: usize,
    pub path: Path,
}
impl Tile {
    /** the leaf in which k would lie */
    pub fn gap(&self, k: &Key) -> Gap {
        let i = self.u.partition_point(|x| x < k).max(1) - 1;
        Gap { keys: self.u[i - i % 3..i - i % 3 + 4].concat().try_into().unwrap(), g: i % 3, path: self.t.path(i / 3) }
    }
}
pub fn cover_digest(r: &[Rec]) -> Dg {
    r.iter().enumerate().fold(Z, |y, (i, r)| hw(tw(COV, i as u64 + 1), &[&y[..], r].concat()))
}
#[derive(Clone, Copy, Default)]
pub struct Note {
    pub nk: Dg,
    pub ak: Dg,
    pub rcm: Dg,
    pub val: u64,
    pub mu: u64,
    pub amt: u64,
    pub pos: u64,
    pub eta: Dg,
}
pub fn cm(rcm: &Dg, pk: &Dg, val: u64) -> Dg {
    hw(tw(CM, 0), &[&rcm[..], pk, &[val]].concat())
}
/// pos = height << 32 | index
pub fn leaf(x: &Dg, mu: u64, amt: u64, pos: u64, eta: &Dg) -> Dg {
    hw(tw(LEAF, 0), &[&x[..], &[mu, amt, pos], eta].concat())
}
pub fn ck(mk: &Dg, s: u64, ctr: u64) -> Dg {
    hw(tw(CK, s), &[&mk[..], &[ctr]].concat())
}
impl Note {
    pub fn lam(&self) -> Dg {
        leaf(
            &cm(&self.rcm, &hw(tw(PK, 0), &[self.nk, self.ak].concat()), self.val),
            self.mu,
            self.amt,
            self.pos,
            &self.eta,
        )
    }
    pub fn mk(&self) -> Dg {
        hw(tw(MK, 0), &[self.nk, self.rcm, self.lam()].concat())
    }
}
pub fn input_digest(zeta: &Dg, om: &[Dg]) -> Dg {
    let m = om.len().div_ceil(2).max(1);
    let o = |j: usize| *om.get(j - 1).unwrap_or(&empty());
    let mut y = o(1);
    for i in 1..m {
        y = h3(tw(CH, i as u64), &y, &o(2 * i), &o(2 * i + 1))
    }
    h3(tw(PIN, om.len() as u64), zeta, &y, &o(2 * m))
}
