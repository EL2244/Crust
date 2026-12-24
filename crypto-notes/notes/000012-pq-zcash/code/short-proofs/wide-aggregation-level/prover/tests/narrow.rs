//! On narrow shapes this crate is the proof system of shared/blake3-proof: the same circuits, the same proofs, and each verifies the other's.
macro_rules! demo { ($p:ident, $sh:expr, $k:expr, $n:expr) => {{ use $p::{circuit::*, hash::*}; let sh = Shape::parse($sh);
    let run = |m: Mode, s: u64| { let mut c = Cx::new(m, &sh); if $k > 1 { c.parallel(sh.zb() + 40, $k); } let key = c.digest(&[s, 1, 2, 3]); let mut o = key.clone();
        for i in 0..$k { let x = c.copy(i, |c| { let (mut x, mut f) = (c.digest(&[s, i as u64, 5, 6]), Fv::pack(&key));
            for j in 0..$n { if j % 3 == 0 { let (a, b) = (c.bit(x[0].v() % 3 == 1), c.bit(x[0].v() % 3 == 2)); let t = c.ck(tweak(T_APP, 0, 1, j)); x = c.node(&t, &x, &a, &b, [&[j, 1, s, 2], &[9, j, 9, s]]); }
                else { x = c.hw(tweak(T_APP, 0, 0, j), &[&x[..], &key].concat()); let u = Fv::pack(&x); let v = c.mul(&u, &f); f = c.dot([(&u, &v), (&v, &v), (&f, &u)], &f); x[1] = c.alu(&x[0], &x[1], &Kv::default()).0; } } x }); for j in 0..4 { o[j] = o[j].xor(&x[j]); } }
        for i in 0..4 { c.public(1 + i, &o[i]); } let l = c.word(s & 15); c.public(6, &l); c.finish() };
    (run(Mode::Setup, 0).1.unwrap(), run(Mode::Witness, 7).0) }} }
const KEY: [u64; 4] = [1, 2, 3, 4];
fn both(sh: &str, k: usize, n: u64) { let ((mut a, u), (mut b, w)) = (demo!(narrow, sh, k, n), demo!(prover, sh, k, n)); (a.vk, b.vk) = (KEY, KEY); let x = w.x;
    for s in 0..32 { for (p, q) in [(&a.rep[s], &b.rep[s]), (&a.top[s], &b.top[s])] { assert!(p.ptr == q.ptr && p.ent.iter().map(|e| (e.0, e.1 .0)).eq(q.ent.iter().map(|e| (e.0, e.1 .0)))); } }
    let p = narrow::prove::prove(&a, &KEY, u, &[5; 4], false).unwrap(); let (ok, n) = prover::verify::verify(&b, &x, &p); let m = narrow::verify::verify(&a, &x, &p).1; assert!(ok && (n.hash, n.mul, n.dot, n.aux) == (m.hash, m.mul, m.dot, m.aux));
    for i in (0..p.len()).step_by(7) { let mut q = p.clone(); q[i] ^= 1 << (i % 64); assert!(!prover::verify::verify(&b, &x, &q).0, "word {i}"); }
    if !b.sh.zk { assert!(p == prover::prove::prove(&b, &KEY, w).unwrap()); } }
#[test] fn hiding() { both("10,53,1,1,8,0,54,6,10,8,0,6,5,4,0@9", 1, 300); both("11,50,1,1,8,0,484,6,12,49,3,4,13,26,2@6", 1, 900); }
#[test] fn plain() { both("12,64,1,0,0,0,64,6,10,8,0,6,5,4,0@11", 2, 300); both("11,64,1,0,0,1,40,6,9,8,0,6,4,4,0@13", 1, 400); both("13,52,2,0,0,0,392,6,10,107,4,4,10,46,3,2,12,28,2@7", 16, 200); both("12,52,1,0,0,0,404,6,13,46,5,5,13,25,2@4357", 4, 500); }
