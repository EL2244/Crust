fn later(w: &mut PayWit, epochs: u64) { w.x += epochs * P.e(); for a in &mut w.acts { a.dl = w.x; } w.fee.dl = w.x; }
/// The NOTE of Act 0 with another range or link, which is true because it says nothing of the chain.
fn note_as(w: &mut PayWit, t: &mut Tree, te: u64, link: Dg) { let a = &mut w.acts[0]; let lam = v::kh("cm", &[&a.l, &[1]]); *t = Tree::leaf(fact_note(a.l[4], te, &lam, &nf_key(&lam, &a.nk.0, &a.rcm.0, &a.bl.0), &link)); (a.te, a.path) = (te, vec![]); }
fn off(w: &mut PayWit, i: usize) { (w.acts[i].on, w.acts[i].field) = (0, [0; 5]); }
fn repart(w: &mut PartWit) { for c in &mut w.cells { for i in 0..4 { if c.open[i] == 1 { c.list[i] = c.desc[i].digest(); } } } }
const FAKE: Dg = [7; 4];
/// Once the check is deleted, the step exports this root.
fn goal(l: &Lab, name: &'static str, last: Last, root: Dg) -> Last { if !base::on(name) { assert_eq!(l.r.apply(last.0, &[last.1.root, Z], &*last.2), Some(root), "{name}"); } last }
fn times(u: u64, a: &Dg) -> Dg { a.map(|x| kmul(u, x)) }
/// Solve a linear system over GF(2^64); each row ends with its right side.
fn solve(mut m: Vec<Vec<u64>>) -> Vec<u64> { for i in 0..m.len() { let p = (i..m.len()).find(|r| m[*r][i] != 0).unwrap(); m.swap(i, p); let k = kinv(m[i][i]); let row: Vec<u64> = m[i].iter().map(|x| kmul(*x, k)).collect();
    for r in &mut m { let f = r[i]; for (x, y) in r.iter_mut().zip(&row) { *x ^= kmul(f, *y); } } m[i] = row; } m.iter().map(|r| r[r.len() - 1]).collect() }
/// The coefficients that combine four digests to FAKE.
fn to_fake(d: &[Dg; 4]) -> Vec<u64> { solve((0..4).map(|q| vec![d[0][q], d[1][q], d[2][q], d[3][q], FAKE[q]]).collect()) }
/// A selector u that is not a bit turns old into (1 + u) old + u new. Four steps with true values new reach FAKE from Z.
fn four(l: &Lab, name: &'static str, id: usize, new: [Dg; 4], wrap: impl Fn(Dg) -> Tree, wit: impl Fn(usize, u64, Dg) -> Box<dyn Any>) -> Last {
    let (c, mut u, mut left) = (to_fake(&new), [0; 4], 1); for i in (0..4).rev() { u[i] = kmul(c[i], kinv(left)); left = kmul(left, 1 ^ u[i]); }
    let (mut cur, mut last) = (Z, None); for i in 0..4 { let next = xor(&times(1 ^ u[i], &cur), &times(u[i], &new[i])); last = Some(goal(l, name, (id, wrap(cur), wit(i, u[i], cur)), wrap(next).root)); cur = next; }
    assert_eq!(cur, FAKE); last.unwrap() }
/// The same through the bit that skips a stage.
fn skips(l: &Lab, name: &'static str, id: usize, wit: impl Fn(u64, u64) -> Box<dyn Any>) -> Last {
    four(l, name, id, std::array::from_fn(|i| l.r.apply(id, &[Z, Z], &*wit(i as u64, 0)).unwrap()), Tree::leaf, |i, u, _| wit(i as u64, 1 ^ u)) }
/// The same through the bit of the Act or Fee at place k of Pay.
fn entries(l: &mut Lab, name: &'static str, k: usize) -> Last { let a = l.a.clone(); let pl: Vec<Plan> = (0..4).map(|_| l.w.payment(&a, 1, [false; 2])).collect(); let anc = l.w.anc.digest();
    let place = |e: Dg| { let mut q = [Z; 4]; q[k] = e; q };
    four(l, name, PAY, std::array::from_fn(|i| pl[i].items[k].fact(&P, l.w.x(), 0).unwrap()), |e| Lab::shaped(place(e), Z, anc), |i, u, old| { let mut w = l.pay_on(&Tree::empty(), &pl[i], Some(&a.sign(l.sg(), &pl[i].msg(&pl[i].all()))[0]), None);
        for j in 0..3 { off(&mut w, j); } (w.ground, w.keys, w.fee.on, w.kept[k]) = ([0; 3], [[0; 4]; 4], 0, 1); if k < 3 { w.acts[k].on = u } else { w.fee.on = u }
        w.src = Source { imp: Imp { on: 1, path: vec![] }, lift: 1, quad: place(old), anc, ..Default::default() }; Box::new(w) }) }
fn only_part(l: &Lab, w: PartWit) -> Box<dyn Any> { Box::new(CoWit { sig: skip_sig(l.sg()), part: w, mix: skip_mix() }) }
fn own_source(l: &mut Lab, f: impl FnOnce(&Plan, &mut PayWit)) -> Last { let a = l.a.clone(); let pl = l.w.payment(&a, 1, [false; 2]); let s = Lab::shaped([FAKE; 4], pl.b(), l.w.anc.digest()); let mut w = l.keep_source(&s, &s, &pl); f(&pl, &mut w); (PAY, s, Box::new(w)) }
const ATTACKS: &[Attack] = &[
    // values and actions
    ("an output whose value wraps around", &["value.max"], |l| l.pay(false, |_, _, _, w| { w.acts[2].d.v = 60u64.wrapping_sub(1000); w.fee.d.v += 1000; reseal(w) })),
    ("a commitment to another message", &["com.tie"], |l| l.pay(false, |_, _, _, w| { off(w, 0); off(w, 1); (w.ground, w.keys, w.fee.on) = ([0; 3], [[0; 4]; 4], 0); let a = &mut w.acts[2];
        (a.psi, a.d.id) = (v::com("cm", &FAKE, &a.s1), v::com("cm", &FAKE, &a.rcm.1)); set_hints(vec![("com.message", FAKE.to_vec())]) })),
    ("another's note under the thief's account", &["act.spend.pk"], |l| l.pay(false, |l, pl, _, w| { l.thief_signs(pl, w); let k = l.thief.policy.ak; for a in &mut w.acts { a.d.au = k; } w.acts[2].l[..4].copy_from_slice(&k); w.fee.d.au = k; reseal(w) })),
    ("a nullifier of another commitment", &["act.spend.cm"], |l| l.pay(false, |_, _, _, w| { w.acts[0].l[0] ^= 1; reseal(w) })),
    ("a second nullifier by a spare word", &["act.spend.zero"], |l| l.pay(false, |_, _, _, w| { w.acts[0].l[5] = 1; reseal(w) })),
    ("a second nullifier by another birth epoch", &["act.new.epoch"], |l| l.pay(false, |_, _, _, w| { w.acts[0].l[4] -= 1; reseal(w) })),
    ("a note spent as new two epochs on", &["act.new.age"], |l| l.pay(false, |_, _, _, w| { later(w, 2); reseal(w) })),
    ("a spend before the note's epoch", &["act.e0.order", "act.new.age"], |l| l.pay(false, |_, _, _, w| { w.x -= P.e(); for a in &mut w.acts { a.dl = w.x; } w.fee.dl = w.x; reseal(w) })),
    ("an epoch that is not the expiry's", &["expiry.low"], |l| l.pay(false, |_, _, _, w| { let s = [w.acts[0].s1, w.acts[1].s1]; later(w, 2); reseal(w); (w.acts[0].s1, w.acts[1].s1) = (s[0], s[1]);
        set_hints(vec![("expiry.parts", vec![w.x ^ K * P.e(), K & 1, K / 2])]) })),
    ("an expiry that rewrites the fact's kind", &["expiry.high"], |l| l.pay(false, |_, _, _, w| { off(w, 0); off(w, 1); (w.ground, w.keys, w.fee.on, w.x) = ([0; 3], [[0; 4]; 4], 0, 1 << 56) })),
    ("a free second tachygram", &["act.spend.mask"], |l| l.pay(false, |_, _, _, w| w.acts[0].s1[0] ^= 1)),
    ("a descriptor that names another note", &["act.spend.id"], |l| l.pay(false, |_, _, _, w| { w.acts[0].d.id = FAKE; relist(w) })),
    ("a spend past its deadline", &["act.spend.deadline"], |l| l.pay(false, |_, _, _, w| { w.acts[0].dl = w.x - 1; reseal(w) })),
    ("a spend with no evidence", &["act.field.spend"], |l| l.pay(false, |_, _, _, w| w.acts[0].field = [0; 5])),
    ("a new note that is not in the tree", &["act.new.root"], |l| l.pay(false, |_, _, _, w| w.acts[0].path[3].1 = FAKE)),
    ("a NOTE for another epoch than its link", &["act.old.te"], |l| l.pay(true, |l, _, t, w| note_as(w, t, K + 5, l.w.anc.t[0]))),
    ("a NOTE on the empty link", &["act.old.link"], |l| l.pay(true, |_, _, t, w| { w.anc.t[0] = Z; note_as(w, t, K, Z) })),
    ("an epoch left unread", &["act.old.gap"], |l| l.pay(true, |l, _, t, w| { note_as(w, t, K - 1, l.w.anc.t[1]); w.acts[0].field = [0, 0, 0, 0, 1]; later(w, 1); reseal(w) })),
    ("a NOTE that the child does not hold", &["import.root"], |l| l.pay(true, |_, _, t, _| *t = Tree::empty())),
    ("an import that stops nowhere", &["import.stop"], |l| { let j = l.two(); let s = Lab::states(&j, &[&[0, 1, 2, 3, 4, 5, 6, 7]]); let w = build::mix(&Tree::leaf(s[0].fact()), &j.plan, &s, None, true).unwrap().0;
        set_hints(vec![("import.stop", vec![0; 64])]); (CO, Tree::empty(), Box::new(CoWit { sig: skip_sig(l.sg()), part: skip_part(), mix: w })) }),
    ("an output of the kind mint", &["act.out.kind"], |l| l.pay(false, |_, _, _, w| { w.acts[2].kind = MINT; reseal(w) })),
    ("a pad of another account", &["act.out.au"], |l| l.pay(false, |_, _, _, w| { w.acts[2].l[..4].copy_from_slice(&FAKE); reseal(w) })),
    ("a commitment not bound to its pad", &["act.out.psi"], |l| l.pay(false, |_, _, _, w| { let a = &mut w.acts[2]; a.psi = FAKE; a.d.id = cm(0, a.d.v, &FAKE, &a.rcm.0, &a.pk, &a.rcm.1); relist(w) })),
    ("an output to another payee than signed", &["act.out.id"], |l| l.pay(false, |_, _, _, w| w.acts[2].pk = FAKE)),
    ("change to another key than signed", &["fee.id"], |l| l.pay(false, |_, _, _, w| w.fee.pk = FAKE)),
    ("a fee above the cap", &["fee.cap"], |l| l.pay(false, |_, _, _, w| w.fee.fee = w.fee.cap + 1)),
    ("a fee above the slot", &["fee.room"], |l| l.pay(false, |_, _, _, w| { (w.fee.cap, w.fee.fee) = (99, 99); reseal(w) })),
    ("a fee fact past its deadline", &["fee.deadline"], |l| l.pay(false, |_, _, _, w| { w.fee.dl = w.x - 1; reseal(w) })),
    // balance and signatures
    ("a false balance", &["join.val"], |l| l.pay(false, |_, _, _, w| w.vbal += 1)),
    ("a walk that starts with value", &["walk.zero"], |l| l.pay(false, |_, _, _, w| { w.walk.val = 9; w.vbal += 9 })),
    ("b for another list", &["join.list"], |l| l.pay(false, |_, _, _, w| w.d = FAKE)),
    ("b for a longer list", &["join.pos", "join.cnt"], |l| l.pay(false, |_, _, _, w| w.n1 = 8)),
    ("positions that nobody opened", &["join.cnt"], |l| l.pay(false, |l, _, t, w| { let k = WalkState { pos: 4, d: list_step(&Z, &[FAKE; 4]), ak: [l.a.policy.ak, Z, Z, Z], ..Default::default() };
        *t = Tree::leaf(k.fact()); (w.walk, w.n1) = (WalkWit { imp: Imp { on: 1, path: vec![] }, pos: 4, d: k.d, ..Default::default() }, 8); relist(w) })),
    ("an approval of one position used for all", &["join.mask"], |l| l.pay(false, |l, pl, _, w| { let m = pl.msg(&[2]); w.mask = pl.mask(&[2]); w.signer.check = (w.signer.kd, m, l.a.sign(l.sg(), &m)[0].sig.clone()) })),
    ("another's spend under the thief's approval", &["walk.key.same"], |l| l.pay(false, |l, pl, _, w| l.thief_signs(pl, w))),
    ("an opened position with no key", &["walk.key.some"], |l| l.pay(false, |l, pl, _, w| { l.thief_signs(pl, w); w.keys = [[0; 4]; 4] })),
    ("the account Z", &["walk.key.nonzero"], |l| l.pay(false, |_, _, _, w| { w.acts[2].d.au = Z; w.acts[2].l[..4].fill(0); w.keys[2] = [0, 1, 0, 0]; reseal(w) })),
    ("a policy met from the start", &["ok.zero"], |l| l.pay(false, |l, _, _, w| { w.ok.ak[0] = l.a.policy.ak; w.signer = SignerWit { check: l.sg().filler(), ..Default::default() } })),
    ("no valid signature", &["sig.verify"], |l| l.pay(false, |l, _, _, w| w.signer.check.2 = l.sg().filler().2)),
    ("a signature under another key", &["signer.check.key"], |l| l.pay(false, |l, pl, _, w| { let (k, p) = (w.signer.kd, w.signer.leaf.clone()); l.thief_signs(pl, w); (w.signer.kd, w.signer.leaf) = (k, p) })),
    ("a signature on another message", &["signer.check.msg"], |l| l.pay(false, |l, _, _, w| w.signer.check = (w.signer.kd, FAKE, l.a.sign(l.sg(), &FAKE)[0].sig.clone()))),
    ("a signature of another scheme", &["signer.check.alg"], |l| { let p = &l.a.policy; l.a.policy = Policy { alg: ALG_ML_F, ak: ak(ALG_ML_F, 1, &p.tree[4][0]), ..p.clone() }; l.pay(false, |_, _, _, _| ()) }),
    ("a SIG and b that share the path and import nothing", &["pay.path.one"], |l| l.pay(false, |_, _, _, w| { (w.ground, w.keys, w.signer.imported, w.vbal) = ([0, 1, 0], [[0; 4]; 4], 1, 77) })),
    ("one of two signatures", &["join.need"], |l| l.second(|l, _, pl, t, ok| l.pay_on(t, pl, None, Some(ok)))),
    ("an unfinished OK read as finished", &["ok.range"], |l| l.second(|l, _, pl, t, ok| { let mut w = l.pay_on(t, pl, None, Some(ok)); (w.ok.need, w.ok.last) = (0, kmul(ok.need << 8 ^ ok.last << 16, kinv(1 << 16))); w })),
    ("a fee fact read as b", &["pay.n1.range"], |l| l.pay(false, |_, _, t, w| { *t = Tree::leaf(fact_f(w.x, 5, &w.m, &FAKE)); (w.ground, w.keys, w.vbal, w.d) = ([0, 1, 0], [[0; 4]; 4], 5, FAKE); w.n1 = kmul(7 ^ w.x << 8, kinv(1 << 8)) })),
    ("one member twice", &["signer.rising"], |l| l.second(|l, a, pl, t, ok| l.pay_on(t, pl, Some(&a.sign(l.sg(), &ok.msg)[0]), Some(ok)))),
    ("a second signer of another policy", &["signer.policy"], |l| l.second(|l, _, pl, t, ok| { let o = Account::new(&mut base::Rng::new(5), 1, 3); l.pay_on(t, pl, Some(&o.sign(l.sg(), &ok.msg)[0]), Some(ok)) })),
    ("a new policy over an unmet one", &["signer.start.need"], |l| l.second(|l, _, pl, t, ok| { let mut w = l.pay_on(t, pl, Some(&l.thief.sign(l.sg(), &ok.msg)[0]), Some(ok)); (w.signer.start, w.keys) = (1, [[0, 1, 0, 0]; 4]); w })),
    // sources and lifts
    ("facts of a source that the child does not hold", &["pay.source.imported"], |l| { let a = l.a.clone(); let pl = l.w.payment(&a, 1, [false; 2]); let s = Lab::shaped([FAKE; 4], Z, l.w.anc.digest());
        let mut w = l.keep_source(&s, &s, &pl); w.src.imp.on = 0; (PAY, Tree::empty(), Box::new(w)) }),
    ("a spend moved from an invented anchor, unlifted", &["pay.source.lifted"], |l| { let a = l.a.clone(); let pl = l.w.payment(&a, 1, [false; 2]); let s = Lab::shaped([FAKE; 4], Z, FAKE); let mut w = l.keep_source(&s, &s, &pl); w.src.lift = 0; (PAY, s, Box::new(w)) }),
    ("an anchor outside the ring", &["lift.ring"], |l| { let a = l.a.clone(); let pl = l.w.payment(&a, 1, [false; 2]); let s = Lab::shaped([FAKE; 4], Z, FAKE); let w = l.keep_source(&s, &s, &pl); (PAY, s, Box::new(w)) }),
    ("another anchor passed off as the same", &["lift.same"], |l| { let a = l.a.clone(); let pl = l.w.payment(&a, 1, [false; 2]); let s = Lab::shaped([FAKE; 4], Z, FAKE); let w = l.keep_source(&s, &s, &pl); set_hints(vec![("lift.word", vec![0])]); (PAY, s, Box::new(w)) }),
    ("a spend carried through the slot for b", &["pay.b.source"], |l| { let a = l.a.clone(); let pl = l.w.payment(&a, 1, [false; 2]); let s = Lab::shaped([Z; 4], pl.items[0].fact(&P, l.w.x(), 0).unwrap(), FAKE);
        let mut w = l.keep_source(&s, &s, &pl); (w.kept, w.prev, w.src.lift, w.ground) = ([0; 4], [0; 2], 0, [1, 0, 0]); (PAY, s, Box::new(w)) }),
    ("earlier cells from an invented anchor", &["chain.lift"], |l| l.cell(|_, t, w| { *t = Tree::at(Tree::sn(Tree::leaf(FAKE), Tree::empty()), FAKE); w.chain = ChainWit { imp: Imp { on: 1, path: vec![] }, chain: FAKE, rest: Z, anc: FAKE, ring: vec![] } })),
    ("assembly from an invented anchor", &["asm.lift"], |l| { let t = Tree::at(Tree::leaf(FAKE), FAKE); let mut w = AsmWit { anc: l.w.anc, add: vec![1], entries: vec![AsmEntry { v: FAKE, from: [1, 0, 0, 0], path: vec![] }], ..Default::default() };
        w.src[0] = AsmSource { imp: Imp { on: 1, path: vec![] }, t: FAKE, anc: FAKE, ring: vec![] }; (J, t, Box::new(JoinWit { both: 0, fin: FinWit { asm: w, ..skip_fin() } })) }),
    ("assembly from a source that is off", &["asm.from.on"], |l| { let mut w = AsmWit { anc: l.w.anc, add: vec![1], entries: vec![AsmEntry { v: FAKE, from: [1, 0, 0, 0], path: vec![] }], ..Default::default() };
        w.src[0].t = FAKE; (J, Tree::empty(), Box::new(JoinWit { both: 0, fin: FinWit { asm: w, ..skip_fin() } })) }),
    ("a kept subtree that the child does not hold", &["keep.open"], |l| l.cell(|_, _, w| w.keep = KeepWit { drops: vec![(1, FAKE, FAKE)], keep: 1 })),
    ("a cell opened with another descriptor", &["cell.open"], |l| l.cell(|_, _, w| w.list[2] = FAKE)),
    ("a 61st cell", &["walk.room"], |l| l.cell(|l, t, w| { let k = WalkState { pos: 240, d: FAKE, ak: [l.a.policy.ak, Z, Z, Z], ..Default::default() }; *t = Tree::leaf(k.fact()); w.walk = WalkWit { imp: Imp { on: 1, path: vec![] }, pos: 240, d: FAKE, ..Default::default() } })),
    // parts
    ("a part that opens a position falsely", &["part.open"], |l| { let j = l.two(); l.part(&j, 0, |_, w| w.cells[0].desc[0].v += 5) }),
    ("a fee slot inside the list", &["part.fee.last"], |l| { let j = l.two(); l.part(&j, 0, |_, w| { w.cells[0].desc[1].y = FEE; repart(w) }) }),
    ("a fee slot in a step that does not finish", &["part.fee.last"], |l| { let j = l.two(); l.part(&j, 1, |_, w| (w.finish, w.floor) = (0, [0; 3])) }),
    ("a list with no fee slot", &["part.fee.last"], |l| { let j = l.two(); l.part(&j, 1, |_, w| { w.cells[1].desc[3].y = OUT; repart(w) }) }),
    ("a part with no approval", &["part.ok"], |l| { let j = l.two(); l.part(&j, 0, |t, w| { *t = Tree::empty(); (w.ok, w.keep) = Default::default() }) }),
    ("a part short of a signature", &["part.need"], |l| { let j = l.two(); let m = j.plan.msg(&j.masks[2]); let (_, t, ok) = build::sig(l.sg(), 4, &Tree::empty(), None, &m, &j.accounts[2].sign(l.sg(), &m)[..1]).unwrap();
        let w = build::part(&t, &j.plan, &j.masks[2], &mut WalkState { ak: ok.ak, ..Default::default() }, 2, Some(&ok)).unwrap().0; (CO, t, Box::new(CoWit { sig: skip_sig(l.sg()), part: w, mix: skip_mix() })) }),
    ("an empty part", &["part.cnt"], |l| { let mut j = l.two(); j.masks[0].clear(); l.part(&j, 0, |_, _| ()) }),
    ("a cell used after an unused one", &["part.unused.last"], |l| { let a = l.a.clone(); let pl = l.w.payment(&a, 4, [false; 2]); let mut w = build::part(&Tree::empty(), &pl, &[], &mut WalkState::default(), 3, None).unwrap().0;
        w.cells[1].used = 0; (CO, Tree::empty(), Box::new(CoWit { sig: skip_sig(l.sg()), part: w, mix: skip_mix() })) }),
    ("a share below the floor", &["part.floor.sign"], |l| { let mut j = l.two(); j.masks[0] = vec![2]; j.accounts[0] = j.accounts[2].clone(); j.plan.com = Z; l.part(&j, 0, |_, _| ()) }),
    ("the floor not tested", &["part.floor.some"], |l| { let mut j = l.two(); j.masks[0] = vec![2]; j.accounts[0] = j.accounts[2].clone(); j.plan.com = Z; l.part(&j, 0, |_, w| w.floor = [0; 3]) }),
    ("the floor taken as off", &["part.floor.off"], |l| { let mut j = l.two(); j.masks[0] = vec![2]; j.accounts[0] = j.accounts[2].clone(); j.plan.com = Z; l.part(&j, 0, |_, w| w.floor = [1, 0, 0]) }),
    ("a mask taken as the common payment", &["part.floor.com"], |l| { let mut j = l.two(); j.masks[0] = vec![2]; j.accounts[0] = j.accounts[2].clone(); j.plan.com = Z; l.part(&j, 0, |_, w| w.floor = [0, 1, 0]) }),
    ("a floor out of range", &["part.flo.range"], |l| { let mut j = l.two(); j.plan.flo = 1 << 60; l.part(&j, 1, |_, _| ()) }),
    ("one position counted twice", &["parts.disjoint"], |l| l.mix(&[&[0, 1, 2, 3], &[0, 5, 6, 7]], |_| ())),
    ("b from part of the list", &["mix.full"], |l| l.mix(&[&[0, 1, 2, 3]], |w| w.bundle = 1)),
    ("value from a part that is off", &["parts.zero"], |l| l.mix(&[&[0, 1, 2, 3, 4, 5, 6, 7]], |w| w.parts.push(PartIn { z: 9, ..Default::default() }))),
    ("a part that covers nothing", &["parts.cnt"], |l| l.mix(&[&[0, 1, 2, 3, 4, 5, 6, 7], &[]], |_| ())),
    ("b for an empty list", &["mix.some"], |l| l.mix(&[&[0]], |w| (w.parts, w.n1, w.bundle) = (vec![], 0, 1))),
    ("a pad on an unpadded part", &["edge.party.some"], |l| l.mix(&[&[0, 1]], |w| w.edges[3] = Edge { on: 1, u: FAKE, s: [1; 12] })),
    ("two ends with different pads", &["close.symmetric"], |l| l.close([&[0, 1, 2, 3], &[4, 5, 6, 7]], |s| s[0].edges[0].1 = FAKE)),
    ("a pad toward oneself", &["close.diagonal"], |l| l.close([&[0, 1, 2, 3], &[4, 5, 6, 7]], |s| s[0].edges.push((0, FAKE, [1; 12])))),
    ("a pad toward an absent party", &["close.absent"], |l| { let mut x = l.close([&[0, 1, 2, 3], &[4, 5, 6, 7]], |s| s[0].edges.push((5, FAKE, [1; 12]))); let t = &mut x.2.downcast_mut::<JoinWit>().unwrap().fin.close.tags; t[5][0] = t[0][5]; x }),
    ("closing part of the list", &["close.full"], |l| l.close([&[0, 1, 2], &[4, 5, 6, 7]], |_| ())),
    ("closing nothing", &["close.some"], |_| (J, Tree::empty(), Box::new(JoinWit { both: 0, fin: FinWit { close: CloseWit::default(), ..skip_fin() } }))),
    // ranges of packed fields
    ("an at node read as a SIG", &["signer.alg.range"], |l| { l.a.policy = Policy::new(kmul(6, kinv(256)), 1, vec![(Z, Z)], |_| Z);
        l.pay(false, |l, pl, t, w| { *t = Tree::at(Tree::empty(), pl.msg(&pl.all())); (w.signer.imported, w.signer.check) = (1, l.sg().filler()) }) }),
    ("a threshold of 257 met by one signature", &["signer.t.range"], |l| { let s = Signed { policy: Policy::new(ALG_AP, 257, l.a.policy.members.clone(), |_| Z), ..l.a.sign(l.sg(), &FAKE).remove(0) };
        let w = build::sig(l.sg(), 1, &Tree::empty(), None, &FAKE, &[s.clone()]).unwrap().0;
        goal(l, "signer.t.range", (CO, Tree::empty(), Box::new(CoWit { sig: w, part: skip_part(), mix: skip_mix() })), v::sn(&Z, &fact_ok(0, 0, &FAKE, &[s.policy.ak, Z, Z, Z]))) }),
    ("six positions counted as eight", &["parts.n1.range"], |l| { let j = l.two(); let all = Lab::states(&j, &[&[0, 1, 2, 3, 4, 5]])[0];
        let s = Lab::states(&j, &[&[0, 1], &[2, 3], &[4, 5]]); let t = leaves(&s.iter().map(|x| x.fact()).collect::<Vec<_>>()); let mut w = build::mix(&t, &j.plan, &s, None, true).unwrap().0;
        w.n1 ^= 256; for p in &mut w.parts { p.cnt = 3; } goal(l, "parts.n1.range", (CO, t, Box::new(CoWit { sig: skip_sig(l.sg()), part: skip_part(), mix: w })), PartState { cnt: 8, ..all }.fact()) }),
    ("five positions counted as seven", &["walk.range.in", "walk.range.out", "walk.room"], |l| { let a = l.a.clone(); let pl = l.w.payment(&a, 2, [false; 2]);
        let mut k = WalkState { pos: 4, cnt: 2, cov: [3, 0, 0, 0], d: FAKE, ak: [a.policy.ak, Z, Z, Z], ..Default::default() }; let t = Tree::leaf(k.fact()); let mut w = build::part(&t, &pl, &[4, 5, 6], &mut k, 1, None).unwrap().0;
        (w.walk.pos, w.walk.cnt) = (260, 3); let g = v::sn(&t.root, &WalkState { cnt: 7, ..k }.fact()); goal(l, "walk.room", (CO, t, only_part(l, w)), g) }),
    // selectors that are not bits, with a forged fact
    ("three of three with two signatures", &["signer.bit"], |l| { let a = Account::new(&mut l.w.r, 3, 3); let pl = l.w.payment(&a, 1, [false; 2]); let m = pl.msg(&pl.all()); let s = a.sign(l.sg(), &m);
        let (_, t, ok) = build::sig(l.sg(), 4, &Tree::empty(), None, &m, &s[..1]).unwrap(); let mut w = l.pay_on(&t, &pl, Some(&s[1]), Some(&ok)); w.signer.on = 2; (PAY, t, Box::new(w)) }),
    ("value from a position that is not opened", &["act.type"], |l| { let mut w = CellWit { anc: l.w.anc, ..Default::default() }; w.acts[0].spend = kinv(2);
        let k = WalkState { pos: 4, val: 14, d: list_step(&Z, &[Z; 4]), ..Default::default() }; let g = v::sn(&Z, &v::sn(&Lab::shaped([Z; 4], Z, l.w.anc.digest()).root, &k.fact())); goal(l, "act.type", (CELL2, Tree::empty(), Box::new([w, skip_cell()])), g) }),
    ("a spend counted as an output", &["part.type"], |l| { let a = l.a.clone(); let pl = l.w.payment(&a, 2, [false; 2]); let mut k = WalkState { ak: [a.policy.ak, Z, Z, Z], ..Default::default() };
        let w = build::part(&Tree::empty(), &pl, &[0], &mut k, 1, None).unwrap().0; set_hints(vec![("part.type", vec![0, kinv(2)])]);
        goal(l, "part.type", (CO, Tree::empty(), only_part(l, w)), v::sn(&Z, &WalkState { val: k.val.wrapping_neg(), ..k }.fact())) }),
    ("a pad added at both ends", &["edge.party"], |l| { let j = l.two(); let s = Lab::states(&j, &[&[0, 1]]); let t = Tree::leaf(s[0].fact()); let seat = Seat { p: 6, edges: vec![(0, FAKE, [1; 12])] };
        let (mut w, _, o) = build::mix(&t, &j.plan, &s, Some(&seat), true).unwrap(); w.party = std::array::from_fn(|q| [0, 1, 3].contains(&q) as u64);
        goal(l, "edge.party", (CO, t, Box::new(CoWit { sig: skip_sig(l.sg()), part: skip_part(), mix: w })), PartState { z: s[0].z.wrapping_add(FAKE[0]), ..o }.fact()) }),
    ("a path whose step reads neither child", &["path.bit"], |l| { set_hints(vec![("path.bit", vec![kinv(5)])]);
        goal(l, "path.bit", (ARR, leaves(&[Z, Z]), Box::new(PickWit { entries: vec![(FAKE, Imp { on: 1, path: vec![(false, Z)] })], form: [1, 0] })), FAKE) }),
    ("an import that stops at five places", &["import.one"], |l| { let mut x = vec![FAKE]; for i in 0..4 { x.push(v::sn(&x[i], &Z)); }
        let mut b = solve((0..5).map(|q| if q < 4 { x.iter().map(|y| y[q]).chain([0]).collect() } else { vec![1; 6] }).collect()); b.resize(64, 0); set_hints(vec![("import.stop", b)]);
        goal(l, "import.one", (ARR, Tree::empty(), Box::new(PickWit { entries: vec![(FAKE, Imp { on: 1, path: vec![] }); 8], form: [1, 0] })), FAKE) }),
    ("any fact as a sum of four sources", &["asm.from"], |l| { let (f, anc): ([Dg; 4], _) = (std::array::from_fn(|_| l.w.r.dg()), l.w.anc.digest()); let t = Tree::packed(&f.map(|x| Tree::at(Tree::leaf(x), anc)));
        let c = to_fake(&f); let root = (0..63).fold(kinv(c.iter().fold(0, |a, x| a ^ x)), |a, _| kmul(a, a));
        let w = AsmWit { anc: l.w.anc, add: vec![1], entries: vec![AsmEntry { v: times(root, &FAKE), from: std::array::from_fn(|j| kmul(root, c[j])), path: vec![] }],
            src: f.map(|x| AsmSource { imp: build::imp(&t, &v::at(&x, &anc), 6).unwrap(), t: x, anc, ring: vec![] }), ..Default::default() };
        goal(l, "asm.from", (J, t, Box::new(JoinWit { both: 0, fin: FinWit { asm: w, ..skip_fin() } })), v::sn(&Z, &Lab::shaped([FAKE, Z, Z, Z], Z, anc).root)) }),
    ("any root in two runs of Pick", &["pick.form"], |l| { let (a, on) = (l.w.r.dg(), Imp { on: 1, path: vec![(false, Z)] }); let t = leaves(&[a, Z]); let tree = |e: Dg| v::sn(&v::quad(&[e, Z, Z, Z]), &v::quad(&[Z; 4]));
        let c = to_fake(&[a, t.root, tree(a), tree(Z)]); let s = c[0] ^ c[1] ^ c[2]; let mid = times(kinv(s), &xor(&FAKE, &times(c[3], &tree(Z))));
        goal(l, "pick.form", (ARR, t, Box::new(PickWit { entries: vec![(a, on)], form: [kmul(c[0], kinv(s)), kmul(c[1], kinv(s))] })), mid);
        goal(l, "pick.form", (ARR, Tree::leaf(mid), Box::new(PickWit { entries: vec![], form: [1 ^ s ^ c[3], s] })), FAKE) }),
    ("any fact in four runs of Pay, by an action", &["act.bit"], |l| entries(l, "act.bit", 2)),
    ("any fact in four runs of Pay, by the fee", &["fee.bit"], |l| entries(l, "fee.bit", 3)),
    ("any root in four steps, by Sig", &["sig.bit"], |l| skips(l, "sig.bit", CO, |i, skip| Box::new(CoWit { sig: SigWit { skip, msg: [i; 4], ..skip_sig(l.sg()) }, part: skip_part(), mix: skip_mix() }))),
    ("any root in four steps, by Part", &["part.bit"], |l| skips(l, "part.bit", CO, |i, skip| only_part(l, PartWit { skip, cells: vec![PartCell { used: 1, list: [[i; 4]; 4], ..Default::default() }], ..Default::default() }))),
    ("any root in four steps, by Cell", &["cell.bit"], |l| skips(l, "cell.bit", CELL2, |i, skip| Box::new([CellWit { skip, list: [[i; 4]; 4], ..Default::default() }, skip_cell()]))),
    ("any root in four steps, by Asm", &["asm.bit"], |l| skips(l, "asm.bit", J, |i, skip| Box::new(JoinWit { both: 0, fin: FinWit { asm: AsmWit { skip, anc: Anchor { k: i, ..l.w.anc }, ..Default::default() }, ..skip_fin() } }))),
    // selectors that are not bits, with too little freedom to reach a chosen value: the export holds a multiple or a sum of digests, which is no tree of facts
    ("a multiple of an import", &["pick.bit"], |l| goal(l, "pick.bit", (ARR, Tree::leaf(FAKE), Box::new(PickWit { entries: vec![(FAKE, Imp { on: 2, path: vec![] })], form: [1, 0] })), times(2, &FAKE))),
    ("a multiple of a kept entry", &["pay.kept.bit"], |l| own_source(l, |_, w| w.kept[0] = 2)),
    ("a multiple of b", &["pay.ground"], |l| own_source(l, |pl, w| (w.ground, w.n1, w.vbal, w.d) = ([2, 0, 0], 4, pl.vbal, list_digest(&pl.list())))),
    ("a sum of two chains, with no source", &["pay.prev"], |l| l.pay(false, |_, _, _, w| (w.prev, w.src.prev) = ([1, 1], FAKE))),
    ("a sum of the version and b", &["pay.bare.bit"], |l| l.pay(false, |_, _, _, w| w.bare = 2)),
    ("a multiple of a chain", &["chain.bit"], |l| l.cell(|l, t, w| { let anc = l.w.anc.digest(); *t = Tree::at(leaves(&[FAKE, Z]), anc); w.chain = ChainWit { imp: Imp { on: 2, path: vec![] }, chain: FAKE, rest: Z, anc, ring: vec![] } })),
    ("a multiple of the child's root", &["keep.bit"], |l| l.cell(|_, t, w| { *t = Tree::leaf(FAKE); w.keep.keep = 2 })),
    ("a sum of a root and a union", &["join.bit"], |_| (J, Tree::leaf(FAKE), Box::new(JoinWit { both: 2, fin: skip_fin() }))),
    ("a sum of the two exports of Mix", &["mix.bit"], |l| l.mix(&[&[0, 1]], |w| w.bare = 2)),
    ("a multiple of a tag", &["edge.bit"], |l| l.mix(&[&[0, 1]], |w| { w.party[0] = 1; w.edges[3] = Edge { on: 2, u: FAKE, s: [1; 12] } })),
    ("a sum of a root and the export of Close", &["close.bit"], |l| { let mut x = l.close([&[0, 1, 2, 3], &[4, 5, 6, 7]], |_| ()); x.2.downcast_mut::<JoinWit>().unwrap().fin.close.skip = 2; x }),
];
/// The checks without an attack, and what else enforces them.
const IMPLIED: &[(&str, &str)] = &[
    ("act.e0.range", "e0 is at most e, which is below 2^20 for epochs of 4,096 blocks"),
    ("act.field", "each nonzero selector keeps its own tests, and two at once contradict each other or put the climb under a key that no tree uses"),
    ("act.te.range", "te is k or k - 1 of the anchor, and at an invented anchor a spend asserts only its openings"),
    ("carry.bit", "pay.ground, part.type and edge.party make these words bits"),
    ("expiry.bit", "the adder admits two other values; both put e above 2^63, where no spend passes, and leave x in range"),
    ("mix.cnt.range", "true parts on disjoint sets count at most 240 positions"),
    ("ok.bit", "any other value demands both the import and the zero state"),
    ("part.floor", "the sum is the bit finish, and each nonzero selector keeps its own test"),
    ("parts.bit", "any other value demands a count that is both zero and nonzero"),
    ("parts.cnt.range", "the count can only absorb the field p; Mix needs the row Z, and Close a total below 256"),
    ("pay.source.bit", "a part that is used forces both words to 1"),
    ("signer.import.on", "an import by a signer that is off only adds tests"),
    ("signer.need", "below zero, need never returns to 0, and no step imports the resulting word"),
    ("signer.start.on", "a start by a signer that is off repeats the first key, which is already met"),
    ("walk.bit", "any other value demands both the import and the zero state"),
    ("walk.key", "the sum is the bit open, and each nonzero selector keeps its own test"),
];
