//! The keyed-data mode: honest proofs verify, and every word of a proof matters.
mod reference;
use prover::{circuit::*, hash::*, pcs::*, prove::*, verify::*};

fn circuit(c: &mut Cx, s: u64) {
    let mut acc = c.digest(&[s, 2, 3, 4]);
    for i in 0..40 { acc = c.hw(tweak(T_APP, 0, 0, i), &acc); }
    for i in 0..4 { c.public(1 + i, &acc[i]); }
    let level = c.word(s % 16);
    c.public(6, &level);
}
fn every_word(ci: &Circuit, x: &[u64; 8], p: &[u64]) {
    assert!(verify(ci, x, p).0);
    for i in 0..p.len() { let mut q = p.to_vec(); q[i] ^= 1 << (i % 64); assert!(!verify(ci, x, &q).0, "word {i}"); }
    for i in 1..8 { let mut y = *x; y[i] ^= 1; assert!(!verify(ci, &y, p).0); }
    assert!(!verify(ci, x, &p[..p.len() - 1]).0 && !verify(ci, x, &[p, &[0]].concat()).0);
}
fn least(sh: &Shape) -> usize {
    let (mut c, sh) = (Cx::native(), Shape { bin: 2, ..sh.clone() });
    verify_in(&mut c, &Circuit::empty(&sh), Default::default(), &Default::default(), &[]);
    c.n.read
}

#[test]
fn narrow() {
    for tree in [0, 2] { for (zk, ns) in [(0, 0), (1, 8)] { for levels in ["28,5,7,20,4,2,6,11,3,3,5,9,0/5,45,2", "28,5,9,8,4,2,8,5,3,3,4,19,0"] {
        let sh = Shape::parse(&format!("7,25,2,{zk},{ns},{tree},{levels}@3"));
        let mut c = Cx::new(Mode::Setup, &sh);
        circuit(&mut c, 0);
        let ci = c.finish().1.unwrap();
        let mut c = Cx::new(Mode::Witness, &sh);
        circuit(&mut c, 5);
        let w = c.finish().0;
        let x = w.x;
        let p = prove(&ci, &ci.vk, w, &[3; 4], false).unwrap();
        assert!((least(&sh)..=least(&sh) + sh.slack()).contains(&p.len()));
        every_word(&ci, &x, &p);
    } } }
}

#[test]
fn wide() {
    for s in ["12,106,1,0,0,0,32,7,9,24,2,4,7,12,1,4,5,6,0/5,50,2@1", "12,106,1,0,0,2,32,7,9,24,2,4,7,12,1,4,5,6,0/5,50,2@1", "13,106,1,0,0,0,48,7,10,19,2,4,8,12,1,4,5,6,0@1"] {
        let (ci, w) = reference::make(s, 8, 300, 1);
        let x = w.x;
        let p = prove_dbg(&ci, &ci.vk, w, &[0; 4], false, &mut Dbg::default()).unwrap();
        every_word(&ci, &x, &p);
    }
}

/// A sealed leaf is h(d + b + T s; s) for the chain value d, computed here one call at a time.
#[test]
fn sealed_leaf() {
    use prover::{field::kmul, keyed::*};
    let (w, at) = (53, base(5) | 2 << LEVEL);
    let f = Fmt { level: 0, w, ns: 8, sid: TERNARY, mk: Some([at, 0, 0, 0]) };
    let (mut msg, key) = (prg(&[3; 4], 0, w), prg(&[4; 4], 0, 64));
    msg.resize(w + 12296, 0);
    let c = commit(&msg, f, 0, 4, 2, &key, &[9; 4], &[]);
    for x in 0..32u64 {
        let mut d: Dg = msg[..4].try_into().unwrap();
        for i in 0..7 { d = h(5 << 54 | 2 << 46 | 5 << 42 | 1 << 40 | (i as u64) << 30 | x, &d, &std::array::from_fn(|j| if 4 + 8 * i + j < w { msg[4 + 8 * i + j] } else { 0 })); }
        let s: [u64; 8] = [0, 1].map(|i| h(9 << 54 | i << 40 | x, &[9; 4], &[0; 8])).concat().try_into().unwrap();
        let y = std::array::from_fn(|q| (0..8).fold(d[q] ^ key[11 + q], |a, k| a ^ kmul(key[q + k], s[k])));
        assert_eq!(c.tr[x as usize / 16][0][x as usize % 16], h(5 << 54 | 2 << 46 | 5 << 42 | 1 << 40 | 127 << 30 | x, &y, &s));
    }
}

/// The root from the leaves, by the text: three index bits in two calls, then binary nodes, and a top pair goes into the chain.
#[test]
fn trees() {
    use prover::keyed::*;
    let tw = |kind: u64, step: usize, i: usize| 5 << 54 | 3 << 46 | 7 << 42 | kind << 40 | 2 << 37 | (step as u64) << 30 | i as u64;
    for sid in [TERNARY, BINARY] { for (m, d, t) in [(3, 4, 3), (3, 5, 2), (4, 6, 5), (4, 6, 4), (7, 7, 3), (7, 8, 3), (7, 9, 2), (8, 11, 3)] {
        let f = Fmt { level: 2, w: 12, ns: 0, sid, mk: Some([base(7) | 3 << LEVEL, 0, 0, 0]) };
        let mut msg = prg(&[d as u64; 4], 0, 12 << m);
        msg.resize((12 << m) + 12296, 0);
        let c = commit(&msg[..(12 << m) + 8], f, m, d, t, &[], &[0; 4], &[]);
        let xs: Vec<u64> = (0..(t as u64) << d).collect();
        let mut v: Vec<Dg> = open_columns(&c, &msg, 12, m, &xs, 1 << m).iter().enumerate().map(|(x, u)| h(tw(1, 0, x), u[..4].try_into().unwrap(), u[4..].try_into().unwrap())).collect();
        let (mut left, mut s) = (d, 0);
        while sid == TERNARY && left >= 3 {
            v = v.chunks(8).enumerate().map(|(i, g)| {
                let mut at = [[[0; 4]; 3]; 3];
                for x in 0..8 { let (c0, c1, c2) = (x & 1, x >> 1 & 1, x >> 2); let (up, low) = if c2 == 0 { (c1, c0) } else if c1 == 0 { (c0, 2) } else { (2, c0) }; at[up][low] = g[x]; }
                let n: Vec<Dg> = (0..3).map(|j| h3(tw(2, 4 * s + j, i), &at[j][0], &at[j][1], &at[j][2])).collect();
                h3(tw(2, 4 * s + 3, i), &n[0], &n[1], &n[2])
            }).collect();
            (left, s) = (left - 3, s + 1);
        }
        while left > 1 {
            v = v.chunks(2).enumerate().map(|(i, p)| h3(tw(2, 4 * s, i), &[0; 4], &p[0], &p[1])).collect();
            (left, s) = (left - 1, s + 1);
        }
        let start = if left == 0 { v.remove(0) } else { [0; 4] };
        let root = v.chunks(2).enumerate().fold(start, |a, (j, p)| h3(tw(3, 0, j), &a, &p[0], p.get(1).unwrap_or(&[0; 4])));
        assert_eq!(c.root, root, "{sid} {d} {t}");
    } }
}

/// Calls are numbered from 0, eight words each, and challenges are the state and then whole output blocks of the last call.
#[test]
fn transcript() {
    for (family, name, level) in [(5, 9, 12), (6, 200, 0)] {
        let mut c = Cx::native();
        let (start, l) = (c.cd(&[1, 2, 3, 4]), c.ck(level));
        let mut tr = Tr::keyed(&c, start, family, name, &l);
        tr.fresh(&mut c, &[7; 11]);
        let (t, m) = (family << 54 | level << 46 | name << 42, [7, 7, 7, 0, 0, 0, 0, 0]);
        let k = h(t, &[1, 2, 3, 4], &[7; 8]);
        let want = [h(t | 1, &k, &m).to_vec(), compress64(&k, &m, t | 1 << 30 | 1, LF).concat(), compress64(&k, &m, t | 2 << 30 | 1, LF).concat()].concat();
        assert_eq!(tr.squeeze(&mut c, 13).iter().map(|x| x.v()).collect::<Vec<_>>(), want);
    }
}

/// The prover's randomness comes in 32-byte outputs of family 9, each under its own tweak.
#[test]
fn coins() {
    let (v, w) = (prover::keyed::coins(&[5; 4], 2, 128), (0..32).map(|i| h(9 << 54 | 1 << 50 | 2 << 40 | i, &[5; 4], &[0; 8])).collect::<Vec<_>>());
    let half = |x: &[u64], i: usize| (x[i / 2] >> (32 * (i % 2))) as u32;
    for i in 0..256 { assert_eq!(half(&v, i), half(&w[i / 128 * 16 + i % 16], i % 128 / 16)); }
}

/// Inside a circuit, an opening computed for another sealing key, level or index is refused.
#[test]
fn opening_is_tied() {
    use prover::keyed::*;
    let sh = Shape::parse("7,25,2,0,0,0,28,5,7,20,4,2,6,11,3,3,5,9,0/5,45,2@3");
    for (sid, d) in [(TERNARY, 5), (TERNARY, 6), (BINARY, 4)] { for index in [0b101_110, 0b011_001] {
        let values: Vec<u64> = prg(&[1; 4], 0, 15).into_iter().chain([3]).chain((0..d).map(|i| index >> i & 1)).collect();
        let run = |m: Mode, v: &[u64]| {
            let mut c = Cx::new(m, &sh);
            let w: Vec<Kv> = v.iter().map(|x| c.word(*x)).collect();
            let at = c.ck(base(2)).xor(&w[15].scale(1 << LEVEL));
            let top = open(&mut c, &mut Rd { p: &prg(&[2; 4], 0, 99), i: 0 }, Fmt { level: 0, w: 13, ns: 8, sid, mk: None }, d, 1, &w[16..], &at, &w[..15], &Dv::default()).1;
            for i in 0..4 { c.public(1 + i, &top[i]); }
            (w, c.finish())
        };
        let (wires, (_, ci)) = run(Mode::Setup, &values);
        let ci = ci.unwrap();
        for i in 0..=values.len() {
            let mut v = values.clone();
            if i < v.len() { v[i] ^= 1; }
            let mut w = run(Mode::Witness, &v).1 .0;
            if i < v.len() { let p = wires[i].f().lc()[0].0 as usize; w.w[(p >> 8) * sh.stride() + (p & 255)] ^= 1; }
            let x = w.x;
            let p = prove_dbg(&ci, &ci.vk, w, &[0; 4], false, &mut Dbg::default()).unwrap();
            assert_eq!(verify(&ci, &x, &p).0, i == v.len(), "{sid} {d} word {i}");
        }
    } }
}
