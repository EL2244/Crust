//! A test circuit for any narrow shape: a chain of hash calls with every kind of glue, whose statement does not fix its witness.
use prover::{circuit::*, field::F, hash::*, product::*, region::*};
use std::sync::Arc;

pub const NARROW: [(&str, &str); 8] = [
    ("P_S", "8,25,1,1,8,1,200,5,12,35,19,3,11,17,18/38,325,3@70"),
    ("P_L", "8,25,1,1,8,1,112,5,12,36,18,4,11,16,13/26,188,3@70"),
    ("Au", "12,52,1,1,8,1,288,6,13,43,20,5,12,16,19/60,475,4@71"),
    ("J", "12,52,1,0,0,1,432,6,11,68,19,5,12,17,19/82,690,4@72"),
    ("rel", "12,52,1,1,8,1,376,6,14,39,21,5,13,15,18/85,629,3@62"),
    ("S", "11,52,1,0,0,1,448,6,14,36,18,4,13,16,14/93,781,4@63"),
    ("P", "8,25,1,1,8,1,200,5,12,35,19,3,11,28,19@70"),
    ("A, r = 3, without its region", "12,52,1,1,8,1,401,6,13,46,21,5,13,25,20@71"),
];
pub const CELL: &str = "10,50,1,1,8,1,224,6,12,41,19,4,11,17,20/43,351,4@1";
/// Fills the shape with hash calls, all of which depend on the witness w. The statement is the constant x.
pub fn build(c: &mut Cx, sh: &Shape, w: u64, x: u64) {
    let mut a = c.digest(&[w, 1, 2, 3]);
    for i in 0..(sh.cap() - sh.zb() - 1) as u64 {
        if i % 2 == 0 {
            let (b, k) = (c.bit(a[0].v() & 1 == 1), c.cd(&[7; 4]));
            a = c.node2k(&Kv::default(), &k, &a, &b, &[i, w, 5, 6]);
        } else {
            a = c.hw(tweak(T_APP, 0, 0, i), &a);
            let u = Fv::pack(&a);
            let v = c.mul(&u, &u);
            c.dot([(&u, &v), (&v, a[3].f())], &u);
            if i % 4 == 1 { c.less(&a[..1], &a[1..2]); }
        }
    }
    let k = c.ck(5);
    let free = c.word(x);
    c.public(1, &k);
    c.public(2, &free);
}
pub fn circuit(s: &str) -> Circuit {
    let sh = Shape::parse(s);
    let mut c = Cx::new(Mode::Setup, &sh);
    build(&mut c, &sh, 0, 0);
    c.finish().1.unwrap()
}
pub fn witness(ci: &Circuit, w: u64) -> Witness {
    let mut c = Cx::new(Mode::Witness, &ci.sh);
    build(&mut c, &ci.sh, w, 9);
    c.finish().0
}

/// A small region: bit rows with masks, rotations and adders, and equations g^a g^b = g^(a+b) on 3-bit digits in the product lane.
pub fn region(sh: &Shape) -> Arc<Region> {
    let mut r = Region::new();
    let first = r.io.len() as u32;
    for i in 0..16 * 13 { r.word(i % 32 < 16); }
    let mut last = first;
    for round in 0..3 {
        for a in (0..13).map(|c| first + 16 * c) {
            last = r.seg(round, |r| {
                let m = prg(&[round as u64, 0, 0, 0], 0, 64);
                let t: Vec<N> = (0..16).map(|i| r.sum((0..4).map(|j| (a + (i + j) as u32 % 16, m[4 * i + j], (i * j) as u8)).collect())).collect();
                let (o, p) = (r.add(&t[..8], &t[8..]), r.leaf(last, !0, 5));
                r.and(p, t[3], t[9]);
                o
            });
        }
    }
    let (mut x, g) = (Xl::new(), prover::product_rows::prim(3));
    let tables = [g, g * g, g * g * g * g].map(|h| x.table(&[F::ONE, h]));
    let (one, class) = (x.one(), tables.map(|t| x.class(1, (0..64).map(|l| (0, l, t)).collect())));
    for a in (0..5).map(|q| first + 32 * q) {
        let (u, v) = ([r.id(a), r.id(a + 1), 0], [r.id(a + 2), r.id(a + 3), 0]);
        let o = r.add(&u, &v);
        let digit = |w: u32, i: usize| Leaf::D(class[i], [[w + i as u32, 0]; 4]);
        let mut row = [[Leaf::Z; 9]; 10];
        row.iter_mut().for_each(|gate| gate[8] = one);
        row[0] = [digit(a, 0), digit(a, 1), digit(a + 2, 0), digit(a + 2, 1), one, one, one, one, Leaf::Z];
        row[1] = [digit(o, 0), digit(o, 1), digit(o, 2), one, one, one, one, one, Leaf::Z];
        x.rows.push(row);
    }
    r.x = Some(x);
    r.place(sh);
    Arc::new(r)
}
pub const WITH_REGION: &str = "8,52,1,1,8,1,64,6,6,46,2,4,4,25,2@9";
/// The region on words drawn from w, and a chain of hash calls on some of them. The statement is constant.
pub fn build_region(mode: Mode, sh: &Shape, r: &Arc<Region>, w: u64) -> (Witness, Option<Circuit>) {
    let (mut c, mut words) = (Cx::new(mode, sh), prg(&[w; 4], 0, r.io.len()));
    words[0] = !0;
    let k = c.region(r, &words);
    let mut a = c.hw(tweak(T_APP, 0, 0, 0), &k[1..9]);
    for _ in 0..60 { a = c.hw(tweak(T_APP, 0, 0, 1), &a); }
    assert!(c.ok);
    c.finish()
}
