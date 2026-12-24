use wide::{bases::{trace, *}, block::{self, *}, circuit::*, f8::F8, merge::Batch, prove::*, shape::*, slow, transcript::*, verify::*, weights::*, *};
fn rnd(s: &mut u64) -> u64 { *s = s.wrapping_add(0x9e3779b97f4a7c15); let z = (*s ^ *s >> 30).wrapping_mul(0xbf58476d1ce4e5b9); let z = (z ^ z >> 27).wrapping_mul(0x94d049bb133111eb); z ^ z >> 31 }
fn rf(s: &mut u64) -> F { F([rnd(s), rnd(s), rnd(s)]) }
fn both(d: &Description, x: &[u64; 8], p: &[u64]) -> Result<usize, &'static str> { let (a, b) = (verify(d, x, p).map(|r| r.calls), slow::verify(d, x, p)); assert_eq!(a, b); a }

#[test] fn embedding() { let b = bases(); assert_eq!(b.v.iter().fold(0, |s, v| s ^ v), 1);
    for n in 0..256 { let (i, j, k) = (n & 3, n >> 2 & 3, n >> 4 & 3); assert_eq!(trace(kmul(b.lambda[i], kmul(b.v[j], b.v[k])), 8), (i == j && j == k) as u64); }
    for i in 0..16 { for j in 0..16 { assert_eq!(trace(kmul(b.beta[i], b.delta[j]), 16), (i == j) as u64); } } }
#[test] fn block_is_blake3() { let s = &mut 1; for i in 0..20 { let mut w: Vec<u64> = (0..WORDS).map(|_| rnd(s)).collect(); w[W_CTR] >>= 6; w[W_LF] = 64 | 27 << 32; let u = block::trace(&w); output(&u, &mut w);
    let by = |w: &[u64]| w.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>(); let mut o = [0; 32]; let mut r = blake3::Hasher::new_keyed(&by(&w[W_CV..W_CV + 4]).try_into().unwrap()).update(&by(&w[..8])).finalize_xof();
    r.set_position(64 * w[W_CTR]); r.fill(&mut o); assert_eq!(by(&w[W_OUT..W_OUT + 4]), o); assert!(holds(&u));
    for q in [(17 * i) % 336, 4 * S_OUT + i % 8, 4 * S_MSG + i % 16, 4 * S_CV + i % 8, 4 * S_CTR + i % 2] { let mut v = u; v[q] ^= 1 << (rnd(s) % 32); assert!(!holds(&v)); }
    let j = i % 6; let mut v = u; v[4 * S_CTR + 3] |= 1 << (SEL_BIT + j); assert!(!holds(&v)); for c in 0..4 { v[4 * (S_CUR + j % 2) + c] = v[4 * SEL[j] + c]; } assert!(holds(&v)); } }
#[test] fn backward_is_the_transpose() { let s = &mut 2; let (f, e, a): (Vec<F>, Vec<F>, F) = ((0..BITS).map(|_| rf(s)).collect(), (0..GATES).map(|_| rf(s)).collect(), rf(s));
    let ([x, y, z], (m, m0)) = (forward(&f, F::ONE), backward(&e, a)); assert_eq!(dot(&e, &z) + a * dot(&e, &x) + a.sq() * dot(&e, &y), dot(&m, &f) + m0);
    assert_eq!((0..GATES).filter(|&g| !(x[g].is_zero() && y[g].is_zero() && z[g].is_zero())).count(), 11776); }

/// A chain of hash calls in each of 2^kb copies, with one product, one dot group and the last output of copy 0 public.
fn chain(shape: u64, kb: usize) -> (Circuit, Table) { chain_from(shape, kb, 1, 1) }
/// The same, for a statement with x_0 = one and x_6 = tier.
fn chain_from(shape: u64, kb: usize, one: u64, tier: u64) -> (Circuit, Table) { let sh = listed(shape).unwrap(); let (k, n, s) = (1usize << kb, 20, &mut 3); let tb = k; let at = |b: usize, w: usize| (64 * b + w) as u32; let e = |row: usize, word: u32, coef: F| Entry { row: row as u32, word, coef };
    let mut w = vec![0u64; WORDS * sh.blocks()]; let (mut rep, mut top) = (Part::default(), Part::default()); let mut row = 0;
    for j in 0..n { let b = tb + j * k; for (wd, v) in [(W_CTR, j as u64), (W_LF, 64 | 27 << 32)] { rep.ent[3].extend([e(row, at(0, 0), F::k(v)), e(row, at(b, wd), F::ONE)]); row += 1; for c in 0..k { w[WORDS * (b + c) + wd] = kmul(v, one); } }
        for c in 0..k { for i in 0..12 { w[WORDS * (b + c) + i] = if j > 0 && i >= 8 { w[WORDS * (b - k + c) + W_OUT + i - 8] } else { rnd(s) }; } let o = &mut w[WORDS * (b + c)..][..WORDS]; output(&block::trace(o), o); }
        if j > 0 { for i in 0..4 { rep.ent[3].extend([e(row, at(b - k, W_OUT + i), F::ONE), e(row, at(b, W_CV + i), F::ONE)]); row += 1; } } }
    rep.groups = row.div_ceil(8); rep.dots = 1..2; let (mut a, mut bb) = (vec![F8::zero(); (rep.groups << kb) + 1], vec![F8::zero(); (rep.groups << kb) + 1]);
    rep.ent[0].push(e(2, at(tb, 0), F::Y)); rep.ent[1].push(e(2, at(tb, 1), F::ONE)); rep.ent[2].push(e(2, at(tb, 24), F::Y)); rep.ent[2].push(e(8, at(tb, 25), F::ONE));
    for i in 0..8 { rep.ent[0].push(e(8 + i, at(tb, i), F::ONE)); rep.ent[1].push(e(8 + i, at(tb + k, i), F::ONE)); }
    for c in 0..k { let o = WORDS * (tb + c); w[o + 24] = kmul(w[o], w[o + 1]); a[c].set(2, F([0, w[o], 0])); bb[c].set(2, F::k(w[o + 1]));
        for i in 0..8 { let (x, y) = (w[o + i], w[o + WORDS * k + i]); w[o + 25] ^= kmul(x, y); a[k + c].set(i, F::k(x)); bb[k + c].set(i, F::k(y)); } }
    let last = tb + (n - 1) * k; let mut x = [one, 0, 0, 0, 0, 9, tier, 0]; for i in 0..4 { x[1 + i] = w[WORDS * last + W_OUT + i]; top.ent[3].extend([e(i, at(0, 1 + i), F::ONE), e(i, at(last, W_OUT + i), F::ONE)]); }
    top.groups = 1; w[..8].copy_from_slice(&x); let c = Circuit { number: 9, shape: sh, kb, tb, rep, top, public: std::array::from_fn(|j| at(0, j)) }; let t = Table { w, a, b: bb, x }; assert!(satisfied(&c, &t) == (one == 1)); (c, t) }
fn setup(shape: u64, kb: usize) -> (Description, Table) { let (c, t) = chain(shape, kb); (Description::new(&describe(&[&c])).unwrap(), t) }

#[test] fn honest() { for (s, kb) in [(7, 0), (7, 2), (8, 1), (8, 5), (3, 4)] { let (d, mut t) = setup(s, kb); let p = prove(&d, &d.circuits[0], &mut t).unwrap(); assert_eq!(both(&d, &t.x, &p), Ok(d.circuits[0].shape.cost().0)); } }
#[test] fn committed_trace_is_the_blocks() { let (d, mut t) = setup(7, 1); prove(&d, &d.circuits[0], &mut t).unwrap(); for b in t.w.chunks(WORDS).step_by(37) { let mut o = b.to_vec(); output(&block::trace(b), &mut o); assert_eq!(o, b); } }
#[test] fn invalid_traces() { let (d, t) = setup(8, 2); let c = &d.circuits[0]; let mut p = Prover::new(c);
    // a carry in a used and in an unused block, an output, a message bit, a selector, each also with a prover that forces the checks of steps 3 and 7, and in the committed rows alone
    for (b, y, why) in [(9, 777, "step 7"), (8000, 128 * 83 + 127, "step 7"), (8000, 128 * S_OUT + 3, "step 7"), (9, 128 * S_OUT + 3, "step 3"), (5000, 128 * S_MSG, "step 7"), (5000, 128 * S_CTR + 96 + SEL_BIT, "step 7")] {
        let mut u = t.clone(); u.w[WORDS * 5000 + W_CUR] = 1; p.flip = Some((b, y, false)); let pf = p.prove(&d.digest, c, &mut u).unwrap(); assert_eq!(both(&d, &u.x, &pf), Err(why));
        let mut u = t.clone(); u.w[WORDS * 5000 + W_CUR] = 1; p.cheat = true; let pf = p.prove(&d.digest, c, &mut u).unwrap(); assert_eq!(both(&d, &u.x, &pf), Err("step 9")); p.cheat = false;
        let mut u = t.clone(); p.flip = Some((b, y, true)); let pf = p.prove(&d.digest, c, &mut u).unwrap(); assert_eq!(both(&d, &u.x, &pf), Err("step 9")); }
    // a free bit is no fault
    let mut u = t.clone(); p.flip = Some((9, 128 * 103 + 5, false)); let pf = p.prove(&d.digest, c, &mut u).unwrap(); assert!(both(&d, &u.x, &pf).is_ok()); }
#[test] fn invalid_wiring() { let (d, t) = setup(7, 2); let c = &d.circuits[0];
    let bad = |f: &dyn Fn(&mut Table)| { let mut u = t.clone(); f(&mut u); assert!(!satisfied(c, &u)); let p = prove(&d, c, &mut u).unwrap(); assert_eq!(both(&d, &u.x, &p), Err("step 3"));
        let mut p = Prover::new(c); p.cheat = true; let p = p.prove(&d.digest, c, &mut u).unwrap(); assert_eq!(both(&d, &u.x, &p), Err("step 9")); };
    bad(&|u| u.w[WORDS * 6 + 24] ^= 1); bad(&|u| u.w[WORDS * 7 + 25] ^= 1); bad(&|u| u.w[WORDS * 13 + W_CTR] ^= 1); bad(&|u| u.w[WORDS * 13 + W_CV] ^= 1);
    bad(&|u| u.a[1].add_at(2, F::ONE)); bad(&|u| u.b[5].add_at(7, F::ONE)); bad(&|u| u.x[1] ^= 1); bad(&|u| { u.x[1] ^= 1; u.w[1] ^= 1 }); }
#[test] fn corrupted_proofs() { let (d, mut t) = setup(7, 1); let p = prove(&d, &d.circuits[0], &mut t).unwrap(); let front = d.circuits[0].shape.front().iter().sum::<usize>() + 20;
    for i in (0..p.len()).filter(|i| if *i < front { i % 3 == 0 } else { i % 11 == 0 || i + 400 > p.len() }) { let mut q = p.clone(); q[i] ^= 1 << (i % 64); assert!(verify(&d, &t.x, &q).is_err(), "word {i}"); if i % 50 == 0 { assert!(both(&d, &t.x, &q).is_err()); } }
    assert_eq!(both(&d, &t.x, &p[1..]), Err("length")); for (j, v, why) in [(0, 2, "x0"), (5, 8, "circuit number"), (6, 0, "tier"), (6, 63, "tier"), (6, 2, "step 2"), (7, 1, "step 2")] { let mut x = t.x; x[j] = v; assert_eq!(both(&d, &x, &p), Err(why)); } }
#[test] fn descriptions_with_two_circuits() { let ((a, mut t), (mut b, _)) = (chain(7, 1), chain(8, 2)); let d = Description::new(&describe(&[&a, &b])).unwrap(); let p = prove(&d, &a, &mut t).unwrap(); assert_eq!(both(&d, &t.x, &p), Err("circuit number"));
    b.number = 4; let d = Description::new(&describe(&[&b, &a])).unwrap(); let p = prove(&d, &a, &mut t).unwrap(); assert!(both(&d, &t.x, &p).is_ok()); }
/// For each check that a prover can aim at, a false proof that this check alone refuses.
#[test] fn each_check_is_needed() { let (d, t) = setup(7, 2); let c = &d.circuits[0];
    let alone = |why: &'static str, x: &[u64; 8], p: &[u64]| { assert_eq!(both(&d, x, p), Err(why)); DELETED.set(why); let r = both(&d, x, p); DELETED.set(""); assert!(r.is_ok(), "{why}: {r:?}"); };
    let run = |u: &Table, f: &dyn Fn(&mut Prover)| { let mut p = Prover::new(c); f(&mut p); p.prove(&d.digest, c, &mut u.clone()).unwrap() };
    for (one, tier, why) in [(2, 1, "x0"), (1, 0, "tier"), (1, 63, "tier")] { let u = chain_from(7, 2, one, tier).1; alone(why, &u.x, &run(&u, &|_| {})); }
    for word in [WORDS * 6 + 24, WORDS * 7 + 25] { let mut u = t.clone(); u.w[word] ^= 1; alone("step 2", &u.x, &run(&u, &|p| p.true_c = true)); }
    let mut u = t.clone(); u.x[1] ^= 1; u.w[1] ^= 1; alone("step 3", &u.x, &run(&u, &|_| {}));
    alone("step 7", &t.x, &run(&t, &|p| p.flip = Some((9, 777, false)))); alone("grinding", &t.x, &run(&t, &|p| p.lazy = true));
    let mut p = run(&u, &|p| p.cheat = true); alone("step 9", &u.x, &p);
    // the last equation is linear in an opened symbol of the last level, so one changed symbol mends it
    let (sh, l) = (&c.shape, c.shape.lv.len() - 1); let at = p.len() - 6 * sh.m(l) - 8 * height(sh.lv[l].d) - sh.leaf(l);
    DELETED.set("root"); let residue = |p: &[u64]| { let _ = verify(&d, &u.x, p); RESIDUE.get() }; let r0 = residue(&p); p[at] ^= 1; let s = r0 * (r0 + residue(&p)).inv(); p[at] ^= 1; DELETED.set("");
    for i in 0..3 { p[at + 8 * i] ^= s.0[i]; } alone("root", &u.x, &p); }
/// A wallet proof made against empty matrices passes the merge circuit, and only the check of acc refuses it.
#[test] fn the_outer_verifier_needs_acc() { use base::{circuit::*, prove::*}; let mut b = Batch::new("toy", 2); let (real, x) = (b.merge.wallet().clone(), [6; 4]);
    let mut c = Cx::new(Mode::Witness, &real.sh); for i in 0..4 { let w = c.ck(x[i]); c.public(1 + i, &w); } let empty = Circuit { vk: real.vk, ..Circuit::empty(&real.sh) };
    b.proofs[1].proof = prove(&empty, &real.vk, c.finish().0, &[1; 4], false).unwrap(); b.proofs[1].stmt = x; b.proofs[0] = b.proofs[1].clone(); assert!(b.merge.witness(&b.children()).is_none());
    b.merge.reg.c[1] = Some(empty); let (mut t, mut a) = b.table(); b.merge.reg.c[1] = Some(real); let m = &b.merge; a.proof = wide::prove::prove(&m.desc, m.circuit(), &mut t).unwrap();
    assert!(both(&m.desc, &m.statement(&a.stmt, &a.acc), &a.proof).is_ok() && !m.decide(&a.acc) && !m.outer(&a, |d, x, p| wide::verify::verify(d, x, p).is_ok())); }
/// The forgery at the end of Section B: a coefficient chosen after the proof.
#[test] fn digest_binds_every_coefficient() { let (d, mut t) = setup(7, 1); let c = &d.circuits[0]; t.x[1] ^= 1; t.w[1] ^= 1; let p = prove(&d, c, &mut t).unwrap(); assert_eq!(both(&d, &t.x, &p), Err("step 3"));
    let (rd, tr, nw) = (&mut Reader(&p), &mut Transcript::new(Tweaks { tier: 1, shape: 7 }, d.digest), c.shape.nw); tr.absorb(&[rd.words(4), &t.x].concat()); let r = squares(tr.chal(), nw);
    let xi = scatter(&order1(nw), &(0..nw).map(|_| tr.round(&rd.elems(2))).collect::<Vec<_>>()); let v = rd.elems(3); let a = tr.round(&v);
    let mut cl = v[2] + a * v[0] + a.sq() * v[1] + a.frob(2) * mle(&t.x.map(F::k), &xi[..3]);
    let s: Vec<F> = (0..c.shape.nu() + 6).map(|_| { let m = rd.elems(2); let z = tr.round(&m); cl = plain(cl, &m, z); z }).collect(); let s = scatter(&order3(c.shape.nu(), c.kb), &s); let w = rd.elems(1)[0];
    let mut f = c.clone(); let x0 = xi_at(&f, &r, &xi, a, &s); f.rep.ent[3][5].coef += F::ONE; let slope = xi_at(&f, &r, &xi, a, &s) + x0; f.rep.ent[3][5].coef += F::ONE + (cl * w.inv() + x0) * slope.inv();
    assert!(!satisfied(&f, &t)); let honest = Description::new(&describe(&[&f])).unwrap(); assert!(both(&honest, &t.x, &p).is_err());
    assert!(both(&Description { circuits: vec![f], digest: d.digest, calls: 0 }, &t.x, &p).is_ok()); }
#[test] fn merge_end_to_end() { let b = Batch::new("small", 14); let (mut t, mut a) = b.table(); let m = &b.merge; a.proof = prove(&m.desc, m.circuit(), &mut t).unwrap();
    assert_eq!(both(&m.desc, &t.x, &a.proof), Ok(6880)); assert_eq!(8 * a.proof.len(), 428600); let v = |d: &Description, x: &[u64; 8], p: &[u64]| verify(d, x, p).is_ok();
    assert!(m.outer(&a, v)); let mut x = a.clone(); x.stmt[0] ^= 1; assert!(!m.outer(&x, v)); let mut x = a.clone(); x.acc[7] ^= 1; assert!(!m.outer(&x, v)); }
#[test] fn section_i_counts() { for (id, calls, bytes) in [(1, 33125, 2099248), (2, 19425, 1222488), (3, 6880, 428600), (4, 32587, 2064944), (5, 36041, 2284080)] { let c = listed(id).unwrap().cost(); assert_eq!((c.0, 8 * c.1), (calls, bytes)); } }
#[test] fn full_size_merges() { for (kind, n) in [("small", 112), ("large148", 72)] { let b = Batch::new(kind, n); let (mut t, mut a) = b.table(); let m = &b.merge; a.proof = prove(&m.desc, m.circuit(), &mut t).unwrap();
    assert_eq!(both(&m.desc, &t.x, &a.proof), Ok(m.circuit().shape.cost().0)); assert!(m.outer(&a, |d, x, p| verify(d, x, p).is_ok())); } }
