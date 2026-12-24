// differential tests against plain code, and accepted proofs for gadgets called outside their preconditions
use prover::{block::*, circuit::*, field::*, hash::*, pcs::*, prove::*, verify::*};
fn km(mut a: u64, b: u64) -> u64 { let mut r = 0; for i in 0..64 { if b >> i & 1 == 1 { r ^= a; } a = a << 1 ^ if a >> 63 == 1 { 0x1b } else { 0 }; } r }
fn fm(a: F, b: F) -> F { let mut p = [0u64; 5]; for i in 0..3 { for j in 0..3 { p[i + j] ^= km(a.0[i], b.0[j]); } } F([p[0] ^ p[3], p[1] ^ p[3] ^ p[4], p[2] ^ p[4]]) }
fn rf(s: u64, n: usize) -> Vec<F> { prg(&[s; 4], 0, 3 * n).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect() }
fn col(k: &Kv) -> u32 { k.f().lc()[0].0 }
fn forge(name: &str, f: impl FnOnce(&mut Cx) -> Vec<(u32, u64)>) -> [u64; 8] { let sh = Shape::parse("7,49,1,1,8,0,15,6,7,20,4,2,6,11,3,3,5,9,0"); let mut c = Cx::new(Mode::Setup, &sh); let ed = f(&mut c); let (mut w, ci) = c.finish(); let ci = ci.unwrap();
  let st = sh.stride(); let at = |i: u32| (i as usize >> 8) * st + (i as usize & 255); for (i, v) in ed { w.w[at(i)] = v; }
  let ev = |w: &[u64], r: &[(u32, F)]| r.iter().fold(F::ZERO, |s, e| s + e.1.mulk(w[at(e.0)]));
  for _ in 0..4 { for b in sh.zb()..w.used { trace(&mut w.w[b * st..(b + 1) * st], &mut [0; RW], &mut [0; RW]); }
    for n in 0..ci.top[3].ptr.len() { let r = ci.top[3].row(n); let e = ev(&w.w, r); for x in r { if (x.0 > sh.one() && x.0 < sh.one() + 8) || [J_LF, J_CUR].contains(&(x.0 as usize & 255)) { for t in 0..3 { if x.1.0[t] == 1 { w.w[at(x.0)] ^= e.0[t]; } } } } } }
  w.ab[0] = (0..ci.top[0].ptr.len()).map(|n| (ev(&w.w, ci.top[0].row(n)), ev(&w.w, ci.top[1].row(n)))).collect(); w.x = std::array::from_fn(|i| w.w[at(sh.one() + i as u32)]); w.ok = true; let x = w.x;
  let ok = prove(&ci, &ci.vk, w, &[9; 4], false).map_or(false, |p| verify(&ci, &x, &p).0); println!("forge {name}: accepted={ok} x={:x?}", &x[1..]); x }
fn main() {
  for i in 0..64 { for j in 0..64 { assert_eq!(kmul(1 << i, 1 << j), km(1 << i, 1 << j)); } }
  let e = |i: usize| { let mut a = F::ZERO; a.0[i / 64] = 1 << (i % 64); a };
  for i in 0..192 { assert_eq!(e(i).sq(), fm(e(i), e(i))); for j in 0..192 { assert_eq!(e(i) * e(j), fm(e(i), e(j))); assert_eq!(cmul(&e(i), &e(j)), fm(e(i), e(j))); if j < 64 { assert_eq!(e(i).mulk(1 << j), fm(e(i), e(j))); } } }
  let (a, b) = (rf(1, 200000), rf(2, 200000)); let mut s = F::ZERO;
  for (x, y) in a.iter().zip(&b) { let p = fm(*x, *y); assert_eq!(*x * *y, p); s += p; assert_eq!(x.sq(), fm(*x, *x)); assert_eq!(x.mulk(y.0[1]), fm(*x, F::k(y.0[1]))); assert_eq!(fm(*x, x.inv()), F::ONE); assert_eq!(km(x.0[0], kinv(x.0[0])), 1); }
  assert_eq!(dot(&a, &b), s); assert_eq!(F::ZERO.inv(), F::ZERO);
  let lm = LinMap::new(&a[..64]); for y in &b[..1000] { assert_eq!(lm.word(0, y.0[0]), (0..64).filter(|i| y.0[0] >> i & 1 == 1).fold(F::ZERO, |s, i| s + a[i])); }
  for y in &b[..2000] { let x = y.0[0] >> 34; assert_eq!(omega_fast(x), omega(x)); let w = omega(x); assert_eq!(km(w, w) ^ w, omega(x >> 1)); }
  for y in &b[..20] { let x = y.0[0] >> 44; for (p, t) in tensor(x, 9).iter().enumerate() { assert_eq!(*t, (0..9).filter(|i| p >> i & 1 == 1).fold(1, |s, i| km(s, omega(x >> i)))); } }
  for i in 0..64 { for (j, l) in lagrange(F::k(omega(i))).iter().enumerate() { assert_eq!(*l, if i == j as u64 { F::ONE } else { F::ZERO }); } }
  let t = eq_table(&a[..6], F::ONE); for x in 0..64 { assert_eq!(t[x], (0..6).fold(F::ONE, |s, i| fm(s, if x >> i & 1 == 1 { a[i] } else { a[i] + F::ONE }))); }
  println!("field: basis-complete (64^2, 192^2) and 200000 random cases agree");
  let m = mats(); let row = |k: usize, r: usize| &m.col[k][m.ptr[k][r] as usize..m.ptr[k][r + 1] as usize];
  let ap = apply(|y| a[y], |x, y| *x + *y); for k in 0..3 { for r in 0..1 << 14 { assert_eq!(ap[k][r], row(k, r).iter().fold(F::ZERO, |s, &y| s + a[y as usize])); assert!(r & 255 < RW || row(k, r).is_empty()); assert!(row(k, r).iter().all(|&y| (y as usize & 255) < J_AUX)); } }
  let l = left_mul([b[0], b[1], b[2]], &b[3..67], &b[100..356]); assert_eq!(dot(&l, &a[..1 << 14]), (0..3).fold(F::ZERO, |s, k| (0..1 << 14).fold(s, |s, r| s + b[k] * b[3 + (r >> 8)] * b[100 + (r & 255)] * ap[k][r])));
  for n in 0..300u64 { let mut z = prg(&[n; 4], 5, 256); let sel = z[J_LF] >> 57 & 63; for u in 0..12 { if sel >> (u / 2) & 1 == 1 { z[if u < 4 { J_K + u } else { J_M + u - 4 }] = z[J_CUR + u % 4]; } }
    let (mut x, mut y) = ([0; RW], [0; RW]); trace(&mut z, &mut x, &mut y); assert!(check(&z));
    for j in 0..RW { for i in 0..64 { for (k, v) in [&x, &y].iter().enumerate() { assert_eq!(v[j] >> i & 1, row(k, ix(j, i)).iter().fold(0, |s, &y| s ^ (z[y as usize & 255] >> (y >> 8) & 1))); } } }
    let (k, mm): (Dg, [u64; 8]) = (z[J_K..J_K + 4].try_into().unwrap(), z[J_M..J_M + 8].try_into().unwrap());
    if z[J_LF] >> CTL & 1 == 1 { assert_eq!(z[J_OUT..J_OUT + 4], compress(&k, &mm, z[J_T], z[J_LF] & 0xff_0000_00ff)); }
    let by: Vec<u8> = k.iter().chain(&mm).flat_map(|x| x.to_le_bytes()).collect(); let t = z[J_T] >> 6; let mut xo = blake3::Hasher::new_keyed(by[..32].try_into().unwrap()).update(&by[32..]).finalize_xof(); xo.set_position(64 * t); let mut o = [0u8; 32]; xo.fill(&mut o);
    assert_eq!(o.to_vec(), h(t, &k, &mm).iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>()); }
  println!("block: apply over F = mats * v; rows >= RW empty; columns < J_AUX; left_mul; trace() satisfies and returns Az, Bz on 300 random blocks; h = blake3 crate");
  let zb = 64 * 256;
  forge("control (honest alu 0+0+0; x1 = sum, x2 = carry)", |c| { let (x, y, i) = (c.ck(0), c.ck(0), c.word(0)); let o = c.alu(&x, &y, &i); c.public(1, &o.0); c.public(2, &o.1); vec![] });
  forge("control (alu, cin proved a bit, set to 1/X; must fail)", |c| { let (x, y, i) = (c.ck(0), c.ck(0), c.bit(false)); let o = c.alu(&x, &y, &i); c.public(1, &o.0); c.public(2, &o.1); vec![(col(&i), kinv(2))] });
  forge("alu cin = 1/X: 0+0 has sum 0, carry 1", |c| { let (x, y, i) = (c.ck(0), c.ck(0), c.word(0)); let o = c.alu(&x, &y, &i); c.public(1, &o.0); c.public(2, &o.1); vec![(col(&i), kinv(2))] });
  let nd = |c: &mut Cx, k: usize, bit: bool| { let cur = c.digest(&[1, 2, 1, 2]); let t = c.ck(tweak(T_APP, 0, 0, 0)); let (e, z) = (if bit { c.bit(false) } else { c.word(0) }, c.ck(0));
    let o = match k { 3 => c.node(&t, &cur, &e, &z, [&[5; 4], &[6; 4]]), 2 => c.node2(&t, &cur, &e, &[5; 4]), _ => c.node4(&t, [In::Zero, In::Zero, In::Zero, In::Zero], &[cur[0].clone(), cur[1].clone()], &e, &z, &[1, 2, 5, 5, 6, 6, 7, 7]).1 };
    c.public(1, &o[0]); c.public(2, &cur[0]); (col(&cur[0]), col(&e)) };
  for (k, n, d) in [(3, 3, 15), (2, 12, 60), (4, 4, 12)] { let a = forge(&format!("control (honest arity-{k} node; x1 = root word, x2 = leaf word)"), |c| { nd(c, k, false); vec![] });
    forge(&format!("control (arity-{k}, position proved a bit; must fail)"), |c| { let p = nd(c, k, true); vec![(p.0, 0xbad), (zb + 256 + J_CUR as u32 + 2, if k == 4 { 0xbad } else { 1 }), (p.1, kmul(n, kinv(d)))] });
    let b = forge(&format!("arity-{k} node, non-bit position: same root, foreign leaf"), |c| { let p = nd(c, k, false); vec![(p.0, 0xbad), (zb + 256 + J_CUR as u32 + 2, if k == 4 { 0xbad } else { 1 }), (p.1, kmul(n, kinv(d)))] }); assert_eq!(a[1], b[1]); }
  for (s, v) in [("control honest", LF), ("bit 56 set: IV replaced by zero", LF | 1 << 56), ("bit 8 set: ignored", LF | 256)] {
    let x = forge(&format!("compress, variable lf, {s} (x1 = out word, x2 = lf)"), |c| { let (t, l) = (c.ck(7), c.word(LF)); let o = c.compress(&t, &l, &std::array::from_fn(|_| In::Zero), None).1; c.public(1, &o[0]); c.public(2, &l); vec![(col(&l), v)] });
    println!("   native compress gives {:x}", compress(&[0; 4], &[0; 8], 7, x[2])[0]); }
  forge("selk(b; 2, 3) with non-bit b gives 0xbad", |c| { let (b, x, y) = (c.word(0), c.ck(2), c.ck(3)); let o = c.selk(&b, &x, &y); c.public(1, &o); vec![(col(&b), 0xbaf), (col(&o), 0xbaf)] });
  forge("div(0,0) is free", |c| { let z = Fv::default(); let q = c.div(&z, &z); let w = c.word(0); c.eq(&q, w.f()); c.public(1, &w); vec![(q.lc()[0].0, 0xbad), (col(&w), 0xbad)] });
}
