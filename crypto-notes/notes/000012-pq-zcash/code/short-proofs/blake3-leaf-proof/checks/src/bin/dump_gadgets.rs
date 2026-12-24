// prints Setup matrices and witnesses of one-gadget circuits, constants and test vectors as Lean data
use prover::{block::{trace, RW}, circuit::*, field::*, hash::*, pcs::*, verify::*};
fn lc(l: &[(u32, F)]) -> String { format!("[{}]", l.iter().map(|(i, c)| format!("({},⟨0x{:x}#64,0x{:x}#64,0x{:x}#64⟩)", i, c.0[0], c.0[1], c.0[2])).collect::<Vec<_>>().join(",")) }
fn j(v: Vec<String>) -> String { format!("[{}]", v.join(",\n  ")) }
fn ks(v: &[Kv]) -> Vec<Fv> { v.iter().map(|k| k.f().clone()).collect() }
fn ws(c: &mut Cx, n: usize) -> Vec<Kv> { (0..n).map(|_| c.word(0)).collect() }
fn dv(v: &[Kv]) -> Dv { std::array::from_fn(|i| v[i].clone()) }
fn g(name: &str, f: impl FnOnce(&mut Cx) -> (Vec<Fv>, Vec<Fv>)) { let sh = Shape::parse("11,49,1,1,8,0,512,6,12,48,18,4,12,28,19"); let mut c = Cx::new(Mode::Setup, &sh); let (i, o) = f(&mut c); let (w, ci) = c.finish(); let (ci, x) = (ci.unwrap(), w.x);
  let st = sh.stride(); let mut full = w.w.clone(); for z in full.chunks_mut(st) { trace(z, &mut [0; RW], &mut [0; RW]); }
  let wit: Vec<String> = full.iter().enumerate().filter(|(n, v)| n % st >= 166 && **v != 0).map(|(n, v)| format!("({},0x{:x}#64)", n / st * 256 + n % st, v)).collect(); // the witness, without the trace of the compression
  assert!(verify(&ci, &x, &prover::prove::prove(&ci, &ci.vk, w, &[3; 4], false).unwrap()).0); // the hypotheses of each theorem are satisfiable
  assert!(ci.rep.iter().all(|m| m.ptr.is_empty()) && (4..8).chain(9..16).all(|s| ci.top[s].ptr.is_empty())); let t = &ci.top;
  let n = t[0].ptr.len(); assert!(t[1].ptr.len() == n && t[2].ptr.len() == n); let d = t[S_DC].ptr.len(); assert!((16..32).all(|s| t[s].ptr.len() == d));
  println!("def {name}_g : Glue := ⟨{},\n {},\n {}⟩", j((0..n).map(|r| format!("({},{},{})", lc(t[0].row(r)), lc(t[1].row(r)), lc(t[2].row(r)))).collect()), j((0..t[3].ptr.len()).map(|r| lc(t[3].row(r))).collect()),
    j((0..d).map(|r| format!("({},{})", j((0..8).map(|k| format!("({},{})", lc(t[S_DA + k].row(r)), lc(t[S_DB + k].row(r)))).collect()), lc(t[S_DC].row(r)))).collect()));
  println!("def {name}_i : List Lc := {}\ndef {name}_o : List Lc := {}", j(i.iter().map(|x| lc(x.lc())).collect()), j(o.iter().map(|x| lc(x.lc())).collect()));
  println!("def {name}_w : List (Nat × K) := [{}]", wit.join(",")); }
fn kl(n: &str, v: &[u64]) { println!("def {n} : List K := [{}]", v.iter().map(|x| format!("0x{:x}#64", x)).collect::<Vec<_>>().join(",")); }
fn main() { println!("import BlakeMatrices.FieldsComputable\n-- Generated from the gadget matrices; do not edit\nset_option maxRecDepth 100000\nnamespace GadgetData\nopen TowerField");
  let sh = Shape::parse("11,49,1,1,8,0,512,6,12,48,18,4,12,28,19"); println!("def one : Nat := {}\ndef zb : Nat := {}", sh.one(), sh.zb());
  g("bit", |c| (vec![], ks(&[c.bit(false)])));
  g("bitsA", |c| { let w = c.word(0); let b = c.bits(&w, 0, 64); (ks(&[w]), ks(&b)) });
  g("bitsB", |c| { let w = c.word(0); let b = c.bits(&w, 18, 64); (ks(&[w]), ks(&b)) });
  g("bitsC", |c| { let w = c.word(0); let b = c.bits(&w, 3, 11); (ks(&[w]), ks(&b)) });
  g("selk", |c| { let w = ws(c, 3); let o = c.selk(&w[0], &w[1], &w[2]); (ks(&w), ks(&[o])) });
  g("eqd", |c| { let w = ws(c, 8); c.eqd(&dv(&w), &dv(&w[4..])); (ks(&w), vec![]) });
  g("mul", |c| { let e: Vec<Fv> = (0..3).map(|_| c.elem(F::ONE)).collect(); let o = vec![c.mul(&e[0], &e[1]), c.mul_add(&e[0], &e[1], &e[2]), c.div(&e[0], &e[1]), c.not(&e[0])]; c.eq(&e[1], &e[2]); (e, o) });
  g("mulk", |c| { let w = ws(c, 2); let o = c.mulk(&w[0], &w[1]); (ks(&w), ks(&[o])) });
  for (nm, n) in [("dot9", 9), ("dot11", 11)] { g(nm, |c| { let e: Vec<Fv> = (0..2 * n + 1).map(|_| c.elem(F::ONE)).collect(); let o = c.dot(e[..n].iter().zip(&e[n..2 * n]), &e[2 * n]); (e, vec![o]) }); }
  g("alu", |c| { let w = ws(c, 3); let o = c.alu(&w[0], &w[1], &w[2]); (ks(&w), ks(&[o.0, o.1, o.2])) });
  g("less", |c| { let w = ws(c, 8); let o = c.less(&w[..4], &w[4..]); (ks(&w), ks(&[o])) });
  g("hw", |c| { let w = ws(c, 10); let o = c.hw(tweak(9, 3, 5, 7), &w); (ks(&w), ks(&o)) });
  g("cmp", |c| { let w = ws(c, 14); let o = c.compress(&w[12], &w[13], &std::array::from_fn(|i| In::Wire(&w[i])), None).1; let a = c.word(0); (ks(&w), ks(&[&o[..], &[a]].concat())) });
  g("node", |c| { let w = ws(c, 7); let o = c.node(&w[4], &dv(&w), &w[5], &w[6], [&[0; 4], &[0; 4]]); (ks(&w), ks(&o)) });
  g("node2", |c| { let w = ws(c, 6); let o = c.node2(&w[4], &dv(&w), &w[5], &[0; 4]); (ks(&w), ks(&o)) });
  g("node4", |c| { let w = ws(c, 9); let o = c.node4(&w[6], std::array::from_fn(|i| In::Wire(&w[i])), &[w[4].clone(), w[5].clone()], &w[7], &w[8], &[0; 8]); (ks(&w), ks(&[&o.1[..], &o.0[4..]].concat())) });
  g("pub", |c| { let w = c.word(0); c.public(3, &w); (ks(&[w]), vec![]) });
  g("pop", |c| { let w = ws(c, 4); c.publish_or_preimage(&[0; 4], &dv(&w), [0; 12], &[0; 4]); (ks(&w), vec![]) });
  g("round", |c| { let w = ws(c, 4); let mut t = c.elem(F::ZERO); let t0 = t.clone(); let mut tr = Tr::new(dv(&w), T_TR, 5 << 32); let r = round(c, &mut tr, &mut Rd { p: &[], i: 0 }, &mut t); let m = tr.more(c);
    ([ks(&w), vec![t0]].concat(), [ks(&tr.st), ks(&m), vec![r, t]].concat()) });
  g("opn", |c| { let b = ws(c, 4); let (d, r) = open(c, &mut Rd { p: &[], i: 0 }, Fmt { level: 1, w: 15, salt: false, ns: 0, bin: false, zero: 0, sid: 5 << 32 }, 4, 3, &b, &Kv::default()); (ks(&b), ks(&[&r[..], &d[..]].concat())) });
  let es = |c: &mut Cx, n: usize| -> Vec<Fv> { (0..n).map(|_| c.elem(F::ONE)).collect() };
  g("eqt", |c| { let r = es(c, 3); let o = eq_tab(c, &r, 5); (r, o) });
  g("fld", |c| { let r = es(c, 6); let o = fold(c, &r[3..], &r[..3]); (r, vec![o]) });
  g("mle", |c| { let r = es(c, 16); let o = mle(c, &r[5..], &r[..5]); (r, vec![o]) });
  g("eqp", |c| { let r = es(c, 6); let o = [vec![eq_pt(c, &r[..3], &r[3..]), eq_at(c, &r[..3], 5)], powers(c, &r[0], 4)].concat(); (r, o) });
  g("slot", |c| { let r = es(c, 15); let o = slot_coef(c, 1, &r[..9], &r[9..12], &r[12..]); (r, o) });
  g("publish", |c| { let w = ws(c, 4); c.publish(&dv(&w)); (ks(&w), vec![]) });
  kl("cantor", cantor()); kl("fixedR", &(0..6).map(fixed_r).collect::<Vec<_>>()); kl("dotW", &(0..8).map(dot_w).collect::<Vec<_>>());
  for j in 0..64 { kl(&format!("moore{j}"), &moore()[j]); } println!("def moore : List (List K) := [{}]", (0..64).map(|j| format!("moore{j}")).collect::<Vec<_>>().join(","));
  // field vectors (a, b, a*b, a^2, a^-1, a.mulk(b0)) and hash vectors from the blake3 crate (key, msg, t, out)
  let v = prg(&[11; 4], 0, 6 * 24); let mut o = vec![]; for (n, c) in v.chunks(6).enumerate() { let (a, b) = if n == 0 { (F([!0; 3]), F([!0; 3])) } else { (F([c[0], c[1], c[2]]), F([c[3], c[4], c[5]])) }; for x in [a, b, a * b, a.sq(), a.inv(), a.mulk(b.0[0])] { o.extend(x.0); } } kl("fvec", &o);
  let v = prg(&[12; 4], 0, 13 * 6); let mut o = vec![]; for c in v.chunks(13) { let t = c[12] >> 6; let by: Vec<u8> = c[..12].iter().flat_map(|x| x.to_le_bytes()).collect();
    let mut x = blake3::Hasher::new_keyed(by[..32].try_into().unwrap()).update(&by[32..]).finalize_xof(); x.set_position(64 * t); let mut b = [0u8; 32]; x.fill(&mut b);
    o.extend(&c[..12]); o.push(t); o.extend(b.chunks(8).map(|x| u64::from_le_bytes(x.try_into().unwrap()))); } kl("hvec", &o);
  println!("end GadgetData"); }
