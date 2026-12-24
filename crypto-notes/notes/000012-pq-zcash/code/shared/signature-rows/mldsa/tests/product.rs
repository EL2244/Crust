use prover::{region::*, circuit::*, field::*, hash::*, prove::*, verify::*, product::*}; use mldsa::{native::{self, S65, S87}, *}; use std::sync::Arc;
fn wit(g: &Gad, x: u64) -> Vec<u64> { let (pk, sk) = native::keygen(&g.s, &[x as u8; 32], g.shared().then_some(&RHO0)); let k = native::key(&g.s, &pk); let mut w = g.blank(); g.put_key(&mut w, &k); g.wit(&w, &k, &[0; 4], &native::sig_decode(&g.s, &stock::sign(&g.s, &sk, &[1; 32], CTX, &[0; 32])).unwrap()).unwrap() }
const SH: &str = "11,50,1,1,8,0,382,6,8,46,2,4,8,25,2";
fn fl(n: u64, k: usize) -> Vec<F> { prg(&[n; 4], 0, 3 * k).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect() }
// matrix used by V / decide, contracted with the bits of a random word vector, equals the MLE of the table-lookup semantics
#[test] fn matrix_is_semantics() { for (s, v, n) in [(S65, 5, 1), (S65, 5, 2), (S87, 5, 2), (S65, 6, 2), (S87, 6, 2)] { let sh = Shape::parse(SH); let mut g = Gad::rows(s, v, false, n); g.r.place(&sh); let x = g.r.x.as_ref().unwrap(); let e = x.e();
  let mut w = prg(&[7; 4], 0, g.r.io.len()); w[0] = !0; g.r.run(&mut w); let p = fl(3, 40); let (er, t) = (eq_table(&p[30..36], F::ONE), x.fill(|i| w[i as usize], &[]));
  let (c, gw, ev) = (eq_table(&p[..4], F::ONE), gatew(&p[4..8]), eq_table(&p[8..e + 2], F::ONE)); let mut a = F::ZERO;
  for r in 0..x.rows.len() { for l in 0..64 { let mut u = F::ZERO; for q in 0..10 { let mut y = F::ZERO; for k in 0..9 { y += c[k] * t[80 * r + l / 8 * 10 + q][k].get(l % 8); } u += y * gw[q]; } a += u * er[l] * ev[r]; } }
  let mut at = std::collections::HashMap::new(); for (i, q) in g.r.pos.iter().enumerate() { assert!(at.insert(*q, w[i]).is_none()); } let mut b = F::ZERO;
  for l in 0..64 { let mut el = vec![F::ZERO; 64]; el[l] = F::ONE; for (q, y) in x.leftw(F::ONE, &p, &x.phi(&er, &el)) { if at[&q] >> l & 1 == 1 { b += y; } } } assert!(a == b);
  let (ej, eb, el) = (eq_table(&fl(4, 8), F::ONE), eq_table(&fl(5, g.r.s), F::ONE), eq_table(&fl(6, 6), F::ONE)); let y = x.eval(&c[..9], &p[4..8], &[&p[30..36], &p[8..e + 2]].concat(), &ej[..x.nw], &eb, &el);
  assert!(y == bil(&x.lanes(F::ONE, &p, &ej, &eb), &er, &el) && y == x.leftw(F::ONE, &p, &x.phi(&er, &el)).iter().fold(F::ZERO, |s, z| s + z.1 * ej[z.0 as usize & 255] * eb[z.0 as usize >> 8]));
  // every monomial word is the output of an AND row of its bits; words read by nobody
  let id = |n: N| if let Node::Id(w) = g.r.nodes[n as usize] { w } else { !0 }; let rows: std::collections::HashSet<_> = g.r.rows.iter().map(|r| (id(r[0]), id(r[1]), id(r[2]))).collect(); let mut m = 0;
  for l in x.rows.iter().flatten().flatten() { if let Leaf::D(c, d) = l { let k = &x.cls[*c as usize]; for u in 0..4 { if k.l.iter().any(|y| y.0 == u as u8) { let [b, o] = d[u]; assert!(k.n == 0 || b > 0); for (i, r) in [(b, b + 1, o), (b, b + 2, o + 1), (b + 1, b + 2, o + 2), (o, b + 2, o + 3)].iter().enumerate() { if i < [0, 0, 1, 4][k.n as usize] { assert!(rows.contains(r), "{r:?}"); m += 1; } } } } } }
  let mut rd = vec![false; w.len()]; let ix: std::collections::HashMap<_, _> = g.r.pos.iter().enumerate().map(|(i, q)| (*q as usize, i)).collect(); let mut bo = vec![0u64; w.len()]; g.r.entries(|_, _, _, c, l| bo[ix[&c]] |= 1 << l); for u in x.used() { rd[u as usize] = true; }
  let un = (0..w.len()).filter(|&i| !rd[i] && bo[i] == 0).count(); let mut both = 0; for j in 0..n { for y in g.z.iter().chain(&g.v).flatten() { for i in 0..64 - y.m.leading_zeros() { let q = (y.w + i) as usize + j * g.span; assert!(rd[q] && bo[q] == !0); both += 1; } } for q in g.hashed() { let q = q as usize + j * g.span; assert!(g.r.io[q] && (rd[q] || bo[q] == !0)); } }
  let np = 18 + 5 * e + 32 + 6 * e + 2 * e.saturating_sub(13);
  println!("k {} var {v} rows {n}: e {e} s {} nblk {} mono {m} unread {un} shared planes {both} pads {np} last col {}", s.k, g.r.s, g.r.nblk, wpad(np - 1).1); } }
#[test] fn two_rows_forced() { for (s, v) in [(S65, 5)] { let sh = Shape::parse(SH); let mut g = Gad::rows(s, v, false, 2); g.r.place(&sh); let rg = Arc::new(g.r.clone()); let mut w = [wit(&g, 3), wit(&g, 4)[1..].to_vec()].concat(); assert!(g.r.check(&mut w));
  let cir = |m, w: &Vec<u64>| { let mut c = Cx::new(m, &sh); c.region(&rg, w); c.finish() }; let ci = cir(Mode::Setup, &w).1.unwrap(); let px = [1, 0, 0, 0, 0, 0, 0, 0]; let pr = |wt, force| prove_dbg(&ci, &ci.vk, wt, &[3; 4], false, &mut Dbg { force, ..Default::default() });
  assert!(verify(&ci, &px, &pr(cir(Mode::Witness, &w).0, false).unwrap()).0); let (mut rej, mut acc) = (0, 0);
  // Flip one bit in a sample of both signatures' input words and evaluate the relation, which must reject every flip.
  // Of those that only the product lane rejects, a sample is forced through the prover, and the verifier must reject the proofs.
  let mut free = vec![]; for i in 1..w.len() { if (i % 7 == 0) || i % g.span < 700 { let mut u = w.clone(); u[i] ^= 1 << (i * 11 % 64); let k = u[i]; let ok = g.r.run(&mut u).1; if u[i] == k { if ok && rg.x.as_ref().unwrap().ok(&u) { acc += 1; println!("accepted flip word {i}"); } else { rej += 1; if ok { free.push(i); } } } } } assert_eq!(acc, 0);
  let mut f = 0; for &i in free.iter().rev().step_by(free.len() / 12) { let mut u = w.clone(); u[i] ^= 1 << (i * 11 % 64); assert!(!verify(&ci, &px, &pr(cir(Mode::Witness, &u).0, true).unwrap()).0); f += 1; }
  // committed word changed behind the builder (derived words incl. monomials and c planes)
  for i in (1..w.len()).step_by(w.len() / 14) { let mut t = cir(Mode::Witness, &w).0; let q = rg.pos[i] as usize; t.w[(q >> 8) * sh.stride() + (q & 255)] ^= 2; assert!(!verify(&ci, &px, &pr(t, true).unwrap()).0); f += 1; }
  // row 1 ring words swapped with row 0's
  let t: usize = g.parts[..4].iter().map(|x| x.1).sum(); let mut u = w.clone(); for i in t..=g.span { u.swap(i, i + g.span); } assert!(!g.r.check(&mut u));
  println!("k {} var {v}: rej {rej} acc {acc} only-product {} forced {f}", s.k, free.len()); } }
fn sm() -> Shape { Shape::parse("9,50,1,1,8,0,66,6,8,46,2,4,8,25,2") }
// a region word that is not io cannot enter a host constraint
#[test] #[should_panic(expected = "not io")] fn nonio_pair() { let s = sm(); let mut r = Region::new(); let (a, b) = (r.word(false), r.word(false)); let (x, y) = (r.id(a), r.id(b)); r.and(x, y, 0); r.place(&s);
  let mut c = Cx::new(Mode::Setup, &s); let k = c.region(&Arc::new(r), &[!0, 5, 6, 0]); c.eqk(&k[1], &k[2]); c.finish(); }
#[test] #[should_panic(expected = "not io")] fn nonio_one() { let s = sm(); let mut r = Region::new(); let a = r.word(false); let x = r.id(a); r.and(x, x, 0); r.place(&s);
  let mut c = Cx::new(Mode::Setup, &s); let k = c.region(&Arc::new(r), &[!0, 5, 0]); c.public(1, &k[1]); c.finish(); }
// repeat() shifts row words and leaves the constant word in place
#[test] fn repeat_const() { let mut x = Xl::new(); let (one, bit) = (x.one(), x.class(1, (0..64).map(|l| (0, l, 2)).collect())); let mut g = [[one; 9]; 10]; for (q, w) in [(0, 1), (1, 0)] { g[q][0] = Leaf::D(bit, [[w, 0]; 4]); } x.rows.push(g); x.repeat(1, 1);
  assert_eq!(x.rows[1..].iter().map(|g| [0, 1].map(|q| if let Leaf::D(_, w) = g[q][0] { w[0][0] } else { 9 })).collect::<Vec<_>>(), [[1, 0], [2, 0]]); }
// a same-length edit of a row after place is refused at setup
#[test] #[should_panic(expected = "region changed after place")] fn edit_after_place() { let s = sm(); let mut r = Region::new(); let a = r.word(true); let x = r.id(a); r.and(x, x, 0); r.place(&s); let z = r.rows.len() - 1; r.rows[z] = [x, x, 0];
  Cx::new(Mode::Setup, &s).region(&Arc::new(r), &[!0, 5, 0]); }
