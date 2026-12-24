use base::{failed, hk_in, without, A::{N, W}, Dg, Z}; use prover::{circuit::*, field::*, hash::prg, prove::*, verify::*}; use std::any::Any; use step::*;
// small insecure shapes
const C: &str = "11,53,1,1,8,1,192,6,11,8,0,5,7,4,0@1"; const B: &str = "12,64,1,0,0,1,192,6,10,8,0,5,6,4,0@2"; const WD: &str = "13,106,1,0,0,1,48,7,10,19,0,4,7,12,0,4,5,6,0@3";
fn leaf(c: &mut Cx, _: &[Dv], _: Option<&dyn Any>) -> Dv { c.cd(&Z) }
/// root = H(child root, x)
fn link(c: &mut Cx, r: &[Dv], w: Option<&dyn Any>) -> Dv { let x = w.map_or(Z, |w| *w.downcast_ref::<Dg>().unwrap()); hk_in(c, "st", &[W(&r[0]), N(&x)]).1 }
fn join(c: &mut Cx, r: &[Dv], _: Option<&dyn Any>) -> Dv { let mut v = r.to_vec(); while v.len() > 1 { v = v.chunks(2).map(|p| hk_in(c, "st", &[W(&p[0]), W(&p[1])]).1).collect(); } v.pop().unwrap() }
fn reg(system: System, cyclic: bool, wide: bool) -> Registry { let mut t = vec![Entry::new(1, "null", C, (0, 0), &[], 1, 3, leaf), Entry::new(2, "link", C, (1, 300), &[1, 2, 3], 1, 3, link), Entry::new(3, "arr", C, (1, 300), &[4], 1, 3, link), Entry::new(4, "j", B, (1, 300), &[1, 2, 3], 2, 3, join)];
    if wide { t.push(Entry::new(8, "w", WD, (1, 300), &[2, 3], 4, 4, join).shared(400)); t.push(Entry::new(16, "top", B, (301, 301), &[8], 1, 5, link)); }
    Registry::new(Params { kdf: Kdf::Words(1), cyclic, system, pers: "test" }, t) }
fn co() -> Coins { Coins::default() }
fn force(f: impl FnOnce(&mut Cheat)) -> Cheat { let mut c = Cheat { force: true, ..Default::default() }; f(&mut c); c }
#[test] fn chains_joins_and_wide_steps() { for sys in [System::StandIn, System::Real] { let r = reg(sys, false, true); let n = r.step(1, 0, &[], &(), &co()).unwrap();
    let a = r.step(2, 1, &[&n], &[1u64; 4], &co()).unwrap(); let b = r.step(2, 280, &[&a], &[2u64; 4], &co()).unwrap(); let j = r.step(4, 281, &[&a, &b], &(), &co()).unwrap(); let x = r.step(3, 282, &[&j], &[3u64; 4], &co()).unwrap();
    let w = r.step(8, 283, &[&a, &b, &x, &x], &(), &co()).unwrap(); let t = r.step(16, 301, &[&w], &[4u64; 4], &co()).unwrap();
    for o in [&n, &a, &b, &j, &x, &w, &t] { assert!(r.check_bytes(&o.encode(), &o.root) && o.encode().len() == r.size(o.id) && !r.check_bytes(&o.encode(), &[9; 4])); let mut q = o.clone(); q.rank += 1; assert!(!r.check(&q)); }
    assert!(r.step(2, 280, &[&b], &Z, &co()).is_none() && r.step(2, 301, &[&b], &Z, &co()).is_none()); } }
#[test] fn tagged_keys_bind_and_no_accumulator() { let mut p = Entry::new(4, "p", C, (0, 0), &[], 1, 3, leaf); p.ib = None; let mut m = Entry::new(8, "mix", B, (5, 9), &[], 1, 4, join); m.slots = vec![Slot { ids: vec![4], exact: Some(0), ..Default::default() }, Slot { ids: vec![2], least: 3, bind: true, ..Default::default() }];
    let r = Registry::new(Params { kdf: Kdf::Tagged(1), cyclic: false, system: System::Real, pers: "test" }, vec![Entry::new(1, "null", C, (0, 0), &[], 1, 2, leaf), Entry::new(2, "link", C, (1, 21), &[1, 2], 1, 2, link), p, m]);
    let (n, p) = (r.step(1, 0, &[], &(), &co()).unwrap(), r.step(4, 0, &[], &(), &co()).unwrap()); let [a, b] = [2, 3].map(|k| r.step(2, k, &[&n], &Z, &co()).unwrap());
    assert!(p.acc.is_empty() && r.step(8, 5, &[&p, &a], &(), &co()).is_none() && r.check(&r.step(8, 5, &[&p, &b], &(), &co()).unwrap())); }
#[test] fn cyclic_profile_rerandomizes() { let r = reg(System::Real, true, false); let n = r.step(1, 0, &[], &(), &co()).unwrap(); let a = r.step(2, 7, &[&n], &Z, &co()).unwrap(); assert!(r.check(&r.step(2, 7, &[&a], &Z, &co()).unwrap())); }
#[test] fn fast_tables_agree_with_the_matrices() { let r = reg(System::Real, false, true); for id in [2, 8, 16] { assert!(fold::decide(&r.c, r.format[id].unwrap(), r.dense(id))); } }
#[test] fn session_tag_repeats_and_os_bytes_do_not() { let r = reg(System::Real, false, false); let n = r.step(1, 0, &[], &(), &co()).unwrap(); let t = Coins { tag: Some([5; 4]), ..co() };
    let s = |c: &Coins, x: u64| r.step(2, 1, &[&n], &[x; 4], c).unwrap(); assert!(s(&t, 1) == s(&t, 1) && s(&t, 1).acc != s(&t, 2).acc && s(&co(), 1).acc != s(&co(), 1).acc); assert!(r.check(&s(&Coins { tape: true, ..co() }, 1))); }
/// The attack is refused, also with any one of several named checks deleted, and is accepted once all are deleted.
fn attack(names: &[&'static str], f: impl Fn() -> bool) { assert!(!f(), "accepted: {names:?}"); if names.len() > 1 { for n in names { assert!(!without(&[n], &f), "accepted without {n} alone"); } }
    failed(); assert!(without(names, &f), "refused without {names:?}: {:?}", failed()); }
fn real() -> (Registry, Object) { let r = reg(System::Real, false, false); let n = r.step(1, 0, &[], &(), &co()).unwrap(); (r, n) }
fn go(r: &Registry, id: usize, rank: u64, k: &[&Object], ch: Cheat) -> Object { r.step_with(id, rank, k, vec![], &Z, &co(), &ch).unwrap() }
/// An object with any root, proved for a circuit without constraints, which replaces the table's entry.
fn fake(r: &mut Registry, id: usize, like: usize, acc: &[u64]) -> Object { fake_with(r, id, like, acc, Dbg::default()) }
fn fake_with(r: &mut Registry, id: usize, like: usize, acc: &[u64], mut dbg: Dbg) -> Object { let sh = r.entry(like).shape.clone(); let mut ci = Circuit::empty(&sh); (ci.kdf, ci.vk) = (r.p.kdf, r.reg);
    let mut a = Object { id, rank: 1, root: [6; 4], acc: acc.to_vec(), proof: vec![] }; let mut c = Cx::new(Mode::Witness, &sh);
    for (i, x) in r.statement(&a).into_iter().chain([id as u64, 1, 0]).enumerate() { let w = c.ck(x); c.public(1 + i, &w); }
    a.proof = prove_dbg(&ci, &r.reg, c.finish().0, &Z, false, &mut dbg).unwrap(); r.c[id] = Some(ci); a }
/// A valid proof whose accumulator is false: a join over a fake child, folded on the altered table.
fn false_accumulator(r: &Registry, n: &Object) -> Object { let mut u = reg(System::Real, false, false); let f = fake(&mut u, 2, 2, &n.acc); let j = go(&u, 4, 2, &[&f, n], force(|_| ())); assert!(r.verify(&j)); j }
#[test] fn attacks_on_ranks_and_roots() {
    attack(&["step.child.rank"], || { let (r, n) = real(); let a = go(&r, 2, 5, &[&n], force(|_| ())); r.check(&go(&r, 2, 5, &[&a], force(|_| ()))) });
    attack(&["step.band", "check.band"], || { let (r, n) = real(); r.check(&go(&r, 2, 301, &[&n], force(|_| ()))) });
    attack(&["step.band"], || { let (r, n) = real(); let a = go(&r, 1, 3, &[], force(|_| ())); r.check(&go(&r, 4, 5, &[&a, &n], force(|_| ()))) });
    attack(&["step.td.root"], || { let (r, n) = real(); r.check(&go(&r, 2, 1, &[&n], force(|c| (c.root, c.sim) = (Some([7; 4]), Some(0))))) });
    attack(&["step.td.zero"], || { let (r, n) = real(); r.check(&go(&r, 2, 1, &[&n], force(|c| c.root = Some([7; 4])))) });
    attack(&["step.child.reg"], || { let (r, _) = real(); let n = go(&r, 1, 0, &[], force(|c| c.own_reg = Some([3; 4]))); r.check(&go(&r, 2, 1, &[&n], force(|c| c.reg = Some([3; 4])))) });
    attack(&["check.proof"], || { let (r, n) = real(); r.check_bytes(&n.encode(), &[1; 4]) });
    attack(&["check.length"], || { let (r, n) = real(); r.check_bytes(&[&n.encode()[..n.encode().len() - 1]].concat(), &Z) || r.decode(&[n.encode(), vec![0]].concat(), &Z).is_some() });
    let slots = |k: u64| { let mut m = Entry::new(4, "j", B, (9, 9), &[], 1, 3, join); m.slots = vec![Slot { ids: vec![2], exact: Some(4), ..Default::default() }, Slot { ids: vec![2], least: 3, ..Default::default() }];
        let r = Registry::new(Params { kdf: Kdf::Words(1), cyclic: false, system: System::Real, pers: "test" }, vec![Entry::new(1, "null", C, (0, 0), &[], 1, 3, leaf), Entry::new(2, "link", C, (1, 21), &[1, 2], 1, 3, link), m]);
        let n = go(&r, 1, 0, &[], force(|_| ())); let [a, b] = [[5, 3], [4, 2]][k as usize].map(|k| go(&r, 2, k, &[&n], force(|_| ()))); r.check(&go(&r, 4, 9, &[&a, &b], force(|_| ()))) };
    attack(&["step.child.exact"], || slots(0)); attack(&["step.child.least"], || slots(1)); }
#[test] fn attacks_on_the_fold() {
    attack(&["check.decide"], || { let (r, n) = real(); r.check(&false_accumulator(&r, &n)) });
    attack(&["step.fold.value"], || { let (r, n) = real(); r.check(&go(&r, 3, 3, &[&false_accumulator(&r, &n)], force(|_| ()))) });
    attack(&["step.fold.value", "check.decide"], || { let (r, n) = real(); r.check(&go(&r, 2, 1, &[&n], force(|c| c.value = F::ONE))) });
    // three selectors at once name the unlisted id 7
    attack(&["step.pick.one"], || { let t = || vec![Entry::new(1, "null", C, (0, 0), &[], 1, 3, leaf), Entry::new(2, "a", C, (1, 9), &[1, 2, 4], 1, 3, link), Entry::new(4, "b", C, (1, 9), &[1], 1, 3, link)];
        let p = Params { kdf: Kdf::Words(1), cyclic: false, system: System::Real, pers: "test" }; let (r, mut u) = (Registry::new(p, t()), Registry::new(p, t())); let n = go(&r, 1, 0, &[], force(|_| ()));
        let f = fake(&mut u, 7, 1, &n.acc); u.e[7] = u.e[1].clone(); r.check(&go(&u, 2, 2, &[&f], force(|c| c.pick = Some(vec![1; 3])))) }); }
/// With no selector set the child is id 0, whose table holds the matrices of a hash call. They read the first 64 blocks, which in a hiding shape
/// hold the masks, so a proof with zero masks meets them for any root.
#[test] fn attack_on_the_empty_pick() {
    fn shared(coef: &[F], rows: &[F], word: &[F], blk: &[F]) -> F { let mut r = rows.to_vec(); r.resize(1 << 14, F::ZERO); Mv::blocks(word, blk, 3).dot(coef, &r) }
    fn weights(coef: &[F], rows: &[F], comb: &[F]) -> Vec<F> { (0..256).map(|p| shared(coef, rows, &(0..256).map(|j| if j & 3 == p & 3 { comb[j >> 2] } else { F::ZERO }).collect::<Vec<_>>(),
        &(0..64).map(|b| if b == p >> 2 { F::ONE } else { F::ZERO }).collect::<Vec<_>>())).collect() }
    attack(&["step.pick.some"], || { let ((r, n), mut u) = (real(), reg(System::Real, false, false)); let sh = Shape::parse(C);
        let masks = (vec![0; sh.zb() * sh.stride()], fold::elems(&prg(&Z, 1, 3 << sh.m(0))));
        let f = fake_with(&mut u, 0, 1, &n.acc, Dbg { rnd: Some(masks), weights: Some(weights), ..Default::default() }); u.e[0] = u.e[1].clone();
        let mut c = Cx::native(); let (key, st) = (c.cd(&r.reg), r.statement(&f)); let x = [st[0], st[1], st[2], st[3], 0, 1, 0].map(|w| c.ck(w));
        let k = verify_in(&mut c, u.c[0].as_ref().unwrap(), key, &x, &f.proof); let e = |p: &[Fv]| eq_table(&vals(p), F::ONE);
        r.check(&go(&u, 2, 2, &[&f], force(|c| (c.pick, c.hint) = (Some(vec![0; 3]), shared(&vals(&k.coef), &e(&k.xg), &e(&k.rw[..8]), &e(&k.rw[8..])))))) }); }
/// A selector other than 0 and 1 switches both tests of the trapdoor branch on, so step.td.bit has no attack.
#[test] fn trapdoor_selector_need_not_be_a_bit() { assert!(!without(&["step.td.bit"], || { let (r, n) = real(); r.check(&go(&r, 2, 1, &[&n], force(|c| (c.root, c.sim) = (Some([7; 4]), Some(2)))))
    || r.check(&go(&r, 2, 1, &[&n], force(|c| c.sim = Some(2)))) })); }
/// Fold a false accumulator with the first pad chosen late, so that the first challenge is 0.
fn late_pad(how: u8) -> bool { let (r, n) = real(); let j = false_accumulator(&r, &n); let (seed, k) = ([8; 4], 3 * r.format[3].unwrap().rounds()); let rnd = prg(&seed, 0, k + 23);
    let fp = |p: &[u64]| base::keyed(&base::kdom("fp"), p); let first = go(&r, 3, 3, &[&j], force(|c| c.seed = Some(seed))); let mut p = rnd[..k].to_vec(); for i in 0..3 { p[i] ^= first.acc[i]; }
    let y: Dg = std::array::from_fn(|q| (0..8).fold(fp(&rnd[..k])[q] ^ rnd[k + 11 + q], |a, i| a ^ kmul(rnd[k + q + i], rnd[k + 15 + i])));
    r.check(&go(&r, 3, 3, &[&j], force(|c| { c.seed = Some(seed); match how { 0 => (), 1 => c.commitment = Some(base::keyed(&base::kdom("fc"), &[&y[..], &rnd[k + 15..]].concat())), 2 => c.masked = Some(y),
        _ => c.shift = Some(std::array::from_fn(|q| rnd[k + 11 + q] ^ fp(&rnd[..k])[q] ^ fp(&p)[q])) } c.pads = Some(p); }))) }
#[test] fn attacks_on_the_pads() { attack(&["step.pad.absorb"], || late_pad(0)); attack(&["step.pad.commit"], || late_pad(1)); attack(&["step.pad.mask"], || late_pad(2));
    attack(&["step.pad.absorb"], || late_pad(3)); }
/// Applications that break IMP0 are accepted outside the circuit and refused by the step.
#[test] fn applications_must_meet_imp0() {
    let carry = |c: &mut Cx, _: &[Dv], _: Option<&dyn Any>| { let (x, two) = (c.word(5), c.word(2)); c.alu(&x, &x, &two); c.cd(&Z) };
    let compare = |c: &mut Cx, _: &[Dv], _: Option<&dyn Any>| { let (x, y) = (c.word(1), c.word(1 << 20)); let l = c.less(&[x], &[y]); let one = c.ck(1); c.eqk(&l, &one); c.cd(&Z) };
    let gates = |c: &mut Cx, _: &[Dv], w: Option<&dyn Any>| { let mut x = c.digest(&[1; 4]); for _ in 0..1 + w.is_some() as usize { x = hk_in(c, "st", &[W(&x)]).1; } x };
    let r = Registry::new(Params { kdf: Kdf::Words(1), cyclic: false, system: System::Real, pers: "test" }, vec![Entry::new(1, "carry", C, (0, 0), &[], 1, 3, carry), Entry::new(2, "gates", C, (0, 0), &[], 1, 3, gates), Entry::new(3, "compare", WD, (0, 0), &[], 1, 3, compare)]);
    for id in 1..4 { assert!(r.apply(id, &[], &()).is_some() && !r.step(id, 0, &[], &(), &co()).is_some_and(|o| r.check(&o)), "{id}"); } }
/// With a corrupted table the output check stops a step over NULL as well as one over a real child.
#[test] fn output_check_sees_a_corrupted_table() { let (mut r, n) = real(); r.dense(2); let a = r.step(2, 1, &[&n], &Z, &co()).unwrap();
    let mut bad = r.c[3].clone().unwrap(); bad.top[0].ent[5].1 += F::ONE; r.c[3] = Some(bad);
    assert!(r.step(2, 2, &[&n], &Z, &co()).is_none() && r.step(2, 2, &[&a], &Z, &co()).is_none()); }
/// A failed output check starts a new attempt, with 8 in all.
#[test] fn a_failed_output_check_is_tried_again() { use std::sync::atomic::{AtomicUsize, Ordering::Relaxed}; static RUNS: AtomicUsize = AtomicUsize::new(0);
    let counted = |c: &mut Cx, r: &[Dv], w: Option<&dyn Any>| { RUNS.fetch_add(w.is_some() as usize, Relaxed); link(c, r, w) };
    let mut r = Registry::new(Params { kdf: Kdf::Words(1), cyclic: false, system: System::Real, pers: "test" }, vec![Entry::new(1, "null", C, (0, 0), &[], 1, 2, leaf), Entry::new(2, "link", C, (1, 9), &[1, 2], 1, 2, counted), Entry::new(3, "other", C, (1, 9), &[1], 1, 2, link)]);
    let n = r.step(1, 0, &[], &(), &co()).unwrap(); assert!(r.step(2, 1, &[&n], &Z, &co()).is_some()); RUNS.store(0, Relaxed);
    let mut bad = r.c[3].clone().unwrap(); bad.top[0].ent[5].1 += F::ONE; r.c[3] = Some(bad);
    assert!(r.step(2, 1, &[&n], &Z, &co()).is_none() && RUNS.load(Relaxed) == 8); }
/// No switch outside reg alters Check.
#[test] fn a_deleted_test_of_check_changes_reg() { let (r, n) = real(); let all = ["check.length", "check.band", "check.proof", "check.decide", "check.decide.second"];
    let j = false_accumulator(&r, &n); let late = go(&r, 1, 3, &[], force(|_| ()));
    assert!(without(&all, || !r.check_bytes(&n.encode(), &[1; 4]) && !r.check(&j) && r.check_keep(&j).is_none() && !r.check(&late) && r.decode(&[n.encode(), vec![0]].concat(), &Z).is_none()));
    let mut regs: Vec<Dg> = all.iter().map(|x| without(&[x], || reg(System::StandIn, false, false).reg)).chain([reg(System::StandIn, false, false).reg]).collect(); regs.sort(); regs.dedup(); assert_eq!(regs.len(), 6); }
/// The bytes under reg, and what they bind.
#[test] fn reg_has_its_layout() { let r = reg(System::Real, false, false); let r = Registry::new(Params { kdf: Kdf::Tagged(1), ..r.p }, r.e.iter().flatten().rev().cloned().collect()); let mut w = [&[1, 0, 0][..], &base::kdom("agg"), &prover::hash::plain(prover::wide::digest())].concat();
    for (id, band, slots) in [(1, (0, 0), 0), (2, (1, 300), 1), (3, (1, 300), 1), (4, (1, 300), 2)] { w.extend([id, band.0, band.1, slots, 3]); w.extend(r.digest[id as usize]); }
    assert_eq!(r.reg, base::b2("test", &base::bytes(&w)));
    let with = |f: &dyn Fn(&mut Entry)| { let mut t = vec![Entry::new(3, "b", C, (1, 9), &[1, 2], 1, 2, link), Entry::new(1, "null", C, (0, 0), &[], 1, 2, leaf), Entry::new(2, "a", C, (1, 9), &[1], 1, 2, link)]; f(&mut t[0]);
        Registry::new(Params { kdf: Kdf::Tagged(1), cyclic: false, system: System::Real, pers: "test" }, t).reg };
    let mut v = vec![with(&|_| ()), with(&|e| e.slots[0].ids = vec![1, 3]), with(&|e| e.slots[0].ids = vec![2]), with(&|e| e.slots[0].least = 1), with(&|e| e.slots[0].least = 2), with(&|e| e.slots[0].exact = Some(0)),
        with(&|e| e.slots[0].exact = Some(1)), with(&|e| e.padded = false), with(&|e| e.trapdoor = false)]; v.sort(); v.dedup(); assert_eq!(v.len(), 9); }
/// A registry with hashes of its own draws pads, salts, masks and leaf keys from them.
#[test] fn coins_from_given_hashes() { let (mut r, n) = real(); thread_local!(static TAGS: std::cell::RefCell<Vec<String>> = Default::default());
    r.hashes = Some(Hashes { h2: |t, x, n| { TAGS.with_borrow_mut(|v| v.push(t.into())); cshake(t, &x.concat(), n) },
        f: |k, t, x, n| { TAGS.with_borrow_mut(|v| v.push(t.into())); if t == "lkey" { vec![7; n] } else { base::words(&cshake(t, &[k, x].concat(), 8 * n)) } } });
    let s = |c: &Coins| r.step(2, 1, &[&n], &Z, c).unwrap(); let (a, t) = (s(&co()), Coins { tag: Some([5; 4]), ..co() });
    assert_eq!(TAGS.take(), ["pc.binary", "pc.trace", "pc.s0", "pc.z", "pc.os", "pc", "salt", "lkey", "zone", "mask"]);
    assert!(a.proof[4..12] == [7; 8] && a.acc != s(&co()).acc && s(&t) == s(&t) && s(&t) != s(&Coins { hedge: [1; 4], ..t.clone() }) && r.step(1, 0, &[], &(), &co()).is_some()); }
/// Without the dense point the step over NULL is released, which shows the child.
#[test] fn attack_on_the_dense_point() { attack(&["step.dense"], || { let (mut r, n) = real(); r.dense(2); let mut bad = r.c[3].clone().unwrap(); bad.top[0].ent[5].1 += F::ONE; r.c[3] = Some(bad);
    r.step(2, 2, &[&n], &Z, &co()).is_some() }); }
#[test] fn stand_in_needs_proved_children() { attack(&["step.child.proof"], || { let r = reg(System::StandIn, false, false); let mut n = r.step(1, 0, &[], &(), &co()).unwrap(); n.root = [1; 4]; r.step(2, 1, &[&n], &Z, &co()).is_some() }); }
/// Every word of an object matters.
#[test] fn altered_words_are_refused() { let r = reg(System::Real, false, true); let n = r.step(1, 0, &[], &(), &co()).unwrap(); let a = r.step(2, 1, &[&n], &Z, &co()).unwrap();
    let (j, w) = (r.step(4, 2, &[&a, &n], &(), &co()).unwrap(), r.step(8, 2, &[&a; 4], &(), &co()).unwrap());
    for o in [&a, &j, &w] { for i in 0..o.acc.len() + o.proof.len() { let mut q = o.clone(); *q.acc.iter_mut().chain(&mut q.proof).nth(i).unwrap() ^= 1 << (i % 64); assert!(!r.check(&q), "{} {i}", o.id); } } }
/// The named checks that no attack defeats. The two of bind repeat values that the child's last transcript state fixes.
#[test] fn checks_without_an_attack() { let names = |s: &'static str| s.split('"').filter(|w| w.starts_with("step.") || w.starts_with("check.")).collect::<std::collections::BTreeSet<_>>();
    let lists = |s: &'static str, call| s.split(call).skip(1).flat_map(|x| names(x.split(']').next().unwrap())).collect::<Vec<_>>();
    let attacked = [lists(include_str!("step.rs"), "attack(&["), lists(include_str!("second.rs"), "without(&[")].concat();
    let left: Vec<_> = names(concat!(include_str!("../src/lib.rs"), include_str!("../src/fold.rs"))).into_iter().filter(|n| !attacked.contains(n)).collect();
    assert_eq!(left, ["step.bind.region", "step.bind.tie", "step.td.bit"]); }
