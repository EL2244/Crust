//! The limited-use signature: a tree over 256 few-time keys, each of 22 trees of 512 leaves.
//! Three bits of an index take two ternary levels, whose ninth place is zero.
use crate::{dom::*, tree::*};
use base::*;
use prover::circuit::*;

pub const TREES: usize = 22;
pub const KEYS: usize = 256;
#[derive(Clone)]
pub struct Sig {
    pub r: Dg,
    pub open: Vec<(Dg, Path)>,
    pub top: Path,
}
pub struct Key {
    seed: Dg,
    roots: Vec<Dg>,
    pub pk: Dg,
}

/// (lower digit, upper digit) of three bits
fn place(v: usize) -> (usize, usize) {
    if v >= 6 { (2, v & 1) } else { (v & 1, v >> 1) }
}
/// Root of a tree of 512 leaves, and the path of leaf i.
fn tree(tw: impl Fn(usize) -> u64, mut v: Vec<Dg>, mut i: usize) -> (Dg, Path) {
    let mut p = vec![];
    let sib = |r: &[Dg; 3], d: usize| (d as u8, [r[(d == 0) as usize], r[2 - (d == 2) as usize]]);
    for g in 0..3 {
        v = v
            .chunks(8)
            .enumerate()
            .map(|(n, ch)| {
                let mut grid = [[Z; 3]; 3];
                for (j, x) in ch.iter().enumerate() {
                    let (lo, hi) = place(j);
                    grid[hi][lo] = *x;
                }
                let mid = grid.map(|r| h3(tw(2 * g + 1), &r[0], &r[1], &r[2]));
                if n == i >> 3 {
                    let (lo, hi) = place(i & 7);
                    p.push(sib(&grid[hi], lo));
                    p.push(sib(&mid, hi));
                }
                h3(tw(2 * g + 2), &mid[0], &mid[1], &mid[2])
            })
            .collect();
        i >>= 3;
    }
    (v[0], p)
}
fn node(t: usize) -> impl Fn(usize) -> u64 {
    move |l| app(FEW_NODE, (t << 8 | l) as u64)
}
fn top(l: usize) -> u64 {
    app(FEW_TOP, l as u64)
}
fn index(d: &Dg, at: usize, n: usize) -> usize {
    (0..n).map(|i| ((d[(at + i) / 64] >> ((at + i) % 64) & 1) as usize) << i).sum()
}

impl Key {
    fn secret(seed: &Dg, k: usize, t: usize, j: usize) -> Dg {
        hw(app(FEW_SK, 0), &[&seed[..], &[k as u64, t as u64, j as u64]].concat())
    }
    fn leaves(seed: &Dg, k: usize, t: usize) -> Vec<Dg> {
        (0..512)
            .map(|j| hw(app(FEW_LEAF, t as u64), &[&Key::secret(seed, k, t, j)[..], &[j as u64, k as u64]].concat()))
            .collect()
    }
    pub fn new(seed: Dg) -> Key {
        let mut roots: Vec<Dg> = (0..KEYS)
            .map(|k| {
                chain(
                    FEW_ROOTS,
                    &(0..TREES).flat_map(|t| tree(node(t), Key::leaves(&seed, k, t), 0).0).collect::<Vec<_>>(),
                )
            })
            .collect();
        roots.resize(512, Z);
        let pk = tree(top, roots.clone(), 0).0;
        Key { seed, roots, pk }
    }
    pub fn sign(&self, m: &Dg) -> Sig {
        let r = h3(app(FEW_R, 0), &self.seed, &self.pk, m);
        let d = h3(app(FEW_DIG, 0), &r, &self.pk, m);
        let k = index(&d, 9 * TREES, 8);
        let open = (0..TREES)
            .map(|t| {
                let j = index(&d, 9 * t, 9);
                (Key::secret(&self.seed, k, t, j), tree(node(t), Key::leaves(&self.seed, k, t), j).1)
            })
            .collect();
        Sig { r, open, top: tree(top, self.roots.clone(), k).1 }
    }
}

fn digits(c: &mut Cx, b: &[Kv]) -> Vec<Digit> {
    b.chunks(3)
        .flat_map(|b| {
            let q = c.mulk(&b[1], &b[2]);
            let r = c.mulk(&b[0], &q);
            [(b[0].xor(&r), q.clone()), (b[1].xor(&q).xor(&r), b[2].xor(&q))]
        })
        .collect()
}
fn number(b: &[Kv]) -> Kv {
    let mut k = Kv::default();
    for (i, x) in b.iter().enumerate() {
        k.acc_bit(x, 1 << i);
    }
    k
}

pub fn verify_in(c: &mut Cx, pk: &Dv, m: &Dv, s: &Sig) {
    let d = call(c, FEW_DIG, 0, &[A::N(&s.r), A::W(pk), A::W(m)]).1;
    let mut b = vec![];
    for w in 0..3 {
        b.extend(c.bits(&d[w], 0, 64));
    }
    let last = andc(c, &d[3], (1 << 14) - 1);
    b.extend(c.bits(&last, 0, 14));
    b.push(Kv::default());
    let k = number(&b[9 * TREES..]);
    let mut roots = vec![];
    for t in 0..TREES {
        let ix = &b[9 * t..9 * t + 9];
        let leaf = call(c, FEW_LEAF, t as u64, &[A::N(&s.open[t].0), A::W(&[number(ix), k.clone()])]).1;
        let dg = digits(c, ix);
        roots.extend(climb_all(c, node(t), &leaf, &dg, &s.open[t].1).pop().unwrap());
    }
    let key = chain_in(c, FEW_ROOTS, &roots);
    let dg = digits(c, &b[9 * TREES..]);
    let root = climb_all(c, top, &key, &dg, &s.top).pop().unwrap();
    c.eqd(&root, pk);
}
