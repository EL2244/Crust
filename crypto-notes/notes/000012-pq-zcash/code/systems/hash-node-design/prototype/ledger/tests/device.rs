//! Attacks of a lying host on the device and on wallets.
mod common; use common::*;
type W = World<Toy>;
fn start() -> W { let mut w = standin(short(), 4); for n in [2, 1, 1] { w.user(n); } let s = w.share(1, 2, &[0, 1, 2]); w.mint(&[(0, 0, 9000), (0, 1, 5000), (1, 0, 9000), (2, 0, 9000), (0, s, 9000), (0, 0, 50)]);
    let mut b = w.block(); b.coinbase = vec![(w.script(0, 0), 7000), (w.script(1, 0), 7000)]; w.apply(b).unwrap(); w.settle(); w }
fn show(w: &W, u: usize, q: &Request) -> Res<()> { w.users[u].dev.show::<Toy>(&w.c.rules, q).map(|_| ()) }
fn find(q: &mut Request, f: impl Fn(&Opening) -> bool) -> &mut (usize, usize, Opening) { q.mask.iter_mut().find(|x| f(&x.2)).unwrap() }
fn simple(names: &[&'static str], edit: impl Fn(&mut W, &mut Request)) { attack(names, || { let mut w = start(); let p = w.build(0, &[0], &[w.payee(1, 6000)]).unwrap(); let mut q = p.request(0, &w.users[0].w); edit(&mut w, &mut q); show(&w, 0, &q) }) }
/// Keep only the spend in the mask, with the descriptor that its opening gives.
fn spend_only(w: &W, q: &mut Request) { q.mask.retain(|x| matches!(x.2, Opening::Spend { .. })); let (p, _, Opening::Spend { lambda, theta0, s_a, v }) = q.mask[0].clone() else { panic!() };
    q.l[p] = facts::values::descriptor(1, v, &w.users[0].w.accts[0].keys.fvk.ak, &facts::values::spend_id(&lambda, q.dl, &theta0), &s_a); }
fn half(q: &mut Request) -> &mut PayHalf { match &mut q.slots[0].1 { Half::Whole(h) => h, _ => panic!() } }
fn coin(w: &W, n: u8) -> (X, Vec<(Dg, u64, u32)>) { let id = w.c.blocks[1].coinbase_id(); (X { ins: vec![(id, n)], ..Default::default() }, vec![(w.c.utxo[&(id, n)].0, 7000, 0)]) }
fn joint(w: &mut W, gives: [u64; 2]) -> Plan { w.joint(&[(0, vec![], gives[0]), (1, vec![], gives[1])], vec![w.payee(2, 4000)], 1).unwrap() }

#[test] fn frame_a1() {
    simple(&["A1.table"], |_, q| q.branch = 7); simple(&["A1.range"], |w, q| { q.dl = 1 << 32; spend_only(w, q) }); simple(&["A1.repeat"], |_, q| { let x = q.mask[0].clone(); q.mask.push(x) });
    simple(&["A1.refs"], |_, q| { q.refs.push(q.refs[0].clone()); find(q, |o| matches!(o, Opening::Dummy { .. })).1 = 1 });
    attack(&["A1.single"], || { let mut w = start(); w.users[0].w = World::restore(&w.users[0].dev, 0, &[w.users[0].dev.single(1, 64)]); w.mint(&[(0, 0, 9000)]); w.settle(); let p = w.build(0, &[0], &[w.payee(1, 6000)]).unwrap(); show(&w, 0, &p.request(0, &w.users[0].w)) });
    simple(&["A1.value"], |w, q| { if let Opening::Spend { v, .. } = &mut find(q, |o| matches!(o, Opening::Spend { .. })).2 { *v = MAX + 1 } spend_only(w, q) });
    attack(&["A1.member"], || { let mut w = start(); w.user(1); let p = w.build(0, &[2], &[w.payee(1, 6000)]).unwrap(); show(&w, 3, &p.request(0, &w.users[0].w)) });
    // a malformed account that lists the device's true keys; the other member is the host's
    let shared = |name: &'static str, t: u8, idx: Dg, other: &dyn Fn(&(Dg, Dg)) -> (Dg, Dg)| attack(&[name], || { let mut w = start(); let (d, p) = (&w.users[0].dev, path(1, true, &idx, t, 2)); let mine = d.member(1, &p); let k = [mine, other(&mine)];
        let za = Za { ver: 1, shared: true, idx, t, members: k.iter().zip([d.view(&p, &roster(t, &k)), [9; 4]]).map(|(m, vb)| Member { kd: m.0, uw: m.1, vb }).collect() };
        w.users[0].w = World::restore(&w.users[0].dev, 0, &[za]); w.mint(&[(0, 0, 9000)]); w.settle(); let p = w.build(0, &[0], &[w.payee(1, 6000)]).unwrap(); show(&w, 0, &p.request(0, &w.users[0].w)) });
    shared("za.tn", 0, [7; 4], &|_| (MAX_DIGEST, [8; 4])); shared("za.kind", 1, [5, 0, 0, 0], &|_| (MAX_DIGEST, [8; 4])); shared("za.sorted", 1, [7; 4], &|_| (Z, [8; 4])); shared("za.distinct", 1, [7; 4], &|m| (MAX_DIGEST, m.1));
    simple(&["A1.shared", "A1.member"], |w, q| q.refs[0] = Ref::Shared(w.users[0].w.accts[0].za.clone())); }
#[test] fn openings_a2() {
    simple(&["A2.descriptor"], |_, q| if let Opening::Spend { v, .. } = &mut find(q, |o| matches!(o, Opening::Spend { .. })).2 { *v -= 3000 });
    simple(&["A2.descriptor"], |_, q| q.dl -= 1); simple(&["A2.descriptor"], |_, q| if let Opening::Fee { cap, .. } = &mut q.mask[3].2 { *cap = 0 });
    simple(&["A2.pay.ct"], |_, q| half(q).ct[0] ^= 1); simple(&["A2.pay.hp"], |_, q| half(q).hp ^= 1); simple(&["A2.pay.out"], |_, q| half(q).out[0] ^= 1); simple(&["A2.pay.mem"], |_, q| half(q).mem[0] ^= 1);
    simple(&["A2.fee.header"], |_, q| q.slots[0].0 = Half::Whole(1)); simple(&["A2.fee.label"], |_, q| q.mask.retain(|x| x.0 % 2 == 1));
    simple(&["A2.pay.place"], |w, q| { let (k, to) = (w.users[0].w.accts[0].keys.fvk.clone(), w.address(1, 0)); let theta = pay_theta(&k.ovk(), &q.l[0], 1, &Z); let (n, h) = pay::<Toy>(&k.ovk(), &to, 6000, &pad_of(&theta, &k.ak), b"thanks", &Z).unwrap();
        q.mask.retain(|x| x.0 % 2 == 0); (q.mask[1].0, q.l[1], q.slots[0].1) = (1, descriptor(&theta, 2, 6000, &k.ak, &n.cm()).0, Half::Whole(h)) });
    simple(&["A2.pay.label"], |_, q| { q.mask.retain(|x| x.0 == 2); }); simple(&["A2.fee.cap"], |u, q| if let Opening::Fee { w, cap, theta } = &mut q.mask[3].2 { *cap = *w + 1; let k = &u.users[0].w.accts[0].keys.fvk; q.l[3] = descriptor(theta, 3, *w, &k.ak, &FeeSlot::new(&k.chg(), &q.l[0], *w).fo(*cap, q.dl)).0 });
    simple(&["A2.fee.place"], |w, q| { q.mask[3].2 = Opening::Dummy { id: Z, theta: Z }; q.l[3] = descriptor(&Z, 2, 0, &w.users[0].w.accts[0].keys.fvk.ak, &Z).0 }); simple(&["A2.occurs"], |_, q| q.refs.push(Ref::Single { ver: 1, idx: 1 }));
    let address = |name: &'static str, edit: &dyn Fn(&mut Address)| attack(&[name], || { let mut w = start(); let mut to = w.payee(1, 6000); edit(&mut to.to); let p = without(&[name], || w.build(0, &[0], &[to])).unwrap(); show(&w, 0, &p.request(0, &w.users[0].w)) });
    address("adr.check", &|a| a.check[0] ^= 1); address("adr.net", &|a| { a.ver = 9; a.check = a.fingerprint()[..16].try_into().unwrap() });
    let own = |names: &[&'static str], edit: &dyn Fn(&mut Request)| attack(names, || { let mut w = start(); let z = w.rng.dg(); let p = w.users[0].w.build(&w.c, &[0], None, &[], X::default(), vec![], 1, &z).unwrap(); let mut q = p.request(0, &w.users[0].w); edit(&mut q); show(&w, 0, &q) });
    own(&["A2.own.header"], &|q| half(q).hp ^= 1); own(&["A2.own.place"], &|q| { q.mask.retain(|x| x.0 == 2); (q.mask[0].0, q.l[1]) = (1, q.l[2]); q.slots[0].0 = Half::Whole(half(q).hp) }); }
#[test] fn transparent_items_a3_and_accounts_a4() {
    simple(&["A3.lock"], |_, q| q.x.expiry = 5); simple(&["A3.phi"], |_, q| q.vbal = -1);
    let shield = |names: &[&'static str], acct: usize, n: u8| attack(names, || { let mut w = start(); let ((x, s), z) = (coin(&w, n), w.rng.dg()); let p = w.users[0].w.build(&w.c, &[acct], Some(vec![]), &[w.payee(1, 6000)], x, s, 1, &z).unwrap(); show(&w, 0, &p.request(0, &w.users[0].w)) });
    shield(&["A3.own"], 0, 1); shield(&["A3.single", "A3.own"], 2, 0);
    // the fee slot of one account keeps what the other account put in
    attack(&["A4"], || { let w = start(); let (u, r) = (&w.users[0].w, &w.c.rules); let t = Terms { layout: layout(&[(2, 0, 0)], 0, 1, &Z)?, dl: 11, vbal: 400, ..Default::default() };
        let mut d = u.draft(r, 0, &Share { accts: vec![1, 0], inputs: u.notes[..2].to_vec(), pays: vec![], gives: 14_000 }, &t, &Z)?; let k = &u.accts[1].keys.fvk; let slot = FeeSlot::new(&k.chg(), &d.at[&0].1.a, 13_600);
        d.ho.insert(0, slot.ho); let e = d.at.get_mut(&3).unwrap(); (e.1.a, e.2) = (descriptor(&Z, 3, slot.w, &k.ak, &slot.fo(0, t.dl)).0, Opening::Fee { w: slot.w, cap: 0, theta: Z });
        show(&w, 0, &Plan::new(&w.c, t, vec![d], None, 0).request(0, u)) }); }
#[test] fn co_payers_a5() {
    let one = |names: &[&'static str], gives: [u64; 2], edit: &dyn Fn(&W, &mut Request)| attack(names, || { let mut w = start(); let p = joint(&mut w, gives); let mut q = p.request(1, &w.users[1].w); edit(&w, &mut q); show(&w, 1, &q) });
    one(&["A5.half", "A5.descriptor"], [2000; 2], &|_, q| q.com[0].v += 1); one(&["A5.descriptor"], [2000; 2], &|_, q| { let p = q.com[0].pos; q.l[p][0] ^= 1 }); one(&["A1.range"], [2000; 2], &|_, q| q.flo = 0);
    one(&["A5.inputs"], [2000; 2], &|w, q| (q.x, q.spent) = coin(w, 1)); one(&["A5.floor"], [2000; 2], &|_, q| q.mask.retain(|x| !matches!(x.2, Opening::Spend { .. })));
    // the payment in common at a position that its delivery half does not serve
    one(&["A5.place"], [2000; 2], &|_, q| { let p = q.com[0].pos; let o = (p - 2..p).find(|i| q.mask.iter().all(|x| x.0 != *i)).unwrap(); (q.com[0].pos, q.l[o]) = (o, q.l[p]); });
    // a payment of the device's own is shown again as a payment in common
    attack(&["A5.disjoint"], || { let mut w = start(); let p = w.build(0, &[0], &[w.payee(1, 6000)]).unwrap(); let mut q = p.request(0, &w.users[0].w); let (k, to) = (w.users[0].w.accts[0].keys.fvk.clone(), w.address(1, 0)); let theta = pay_theta(&k.ovk(), &q.l[0], 2, &Z);
        q.com.push(Common { pos: 2, address: to.encode(), mu: pay_seed::<Toy>(&k.ovk(), &label_out(&pad_of(&theta, &k.ak)), &to.adr(), &Z), theta, au: k.ak, v: 6000, text: b"thanks".to_vec() }); q.flo = 1; show(&w, 0, &q) }); }
/// The maker of a payment in common encapsulates on a seed that no payee can recover. The KEM refuses such a seed too.
#[test] fn seeds_are_canonical() { use delivery::L34; let r = Rules::short(Params::SMALL, L34::CT); let cf = config(&r, System::StandIn, Shapes::TEST); let reg = &*Box::leak(Box::new(granting(&cf)));
    let run = || { let mut w = World::<L34>::new(r.clone(), cf, reg, 8); for _ in 0..3 { w.user(1); } w.mint(&[(0, 0, 9000), (1, 0, 9000)]); w.settle(); let p = w.joint(&[(0, vec![], 2000), (1, vec![], 2000)], vec![w.payee(2, 4000)], 1).unwrap();
        let mut q = p.request(1, &w.users[1].w); let x = &mut q.com[0]; x.mu[31] = 1; let psi = pad_of(&x.theta, &x.au); let (n, h) = without(&["pay.seed", "dk.mu"], || send::<L34>(&w.address(2, 0), &x.mu, x.v, &psi, &x.text)).unwrap();
        let inc = &w.users[2].w.accts[0].inc; assert!(!L34::dec(&inc.sk, &|d| inc.sg(d), &h.ct, &label_out(&psi)).0);
        (q.l[x.pos], q.slots[x.pos / 4].1) = (descriptor(&x.theta, 2, x.v, &x.au, &n.cm()).0, Half::Whole(h)); w.users[1].dev.show::<L34>(&w.c.rules, &q).map(|_| ()) };
    attack(&["pay.seed", "dk.mu"], run); assert_eq!(without(&["pay.seed"], run), Err("pay.enc")); }
#[test] fn the_screen_bounds_the_loss() { // 9,000 go in, 6,000 are named, and the host hides an output of 2,000 under a key of its own
    let mut w = start(); let p = w.joint(&[(0, vec![w.payee(1, 6000)], 2000), (2, vec![], 0)], vec![], 0).unwrap(); let s = w.users[0].dev.show::<Toy>(&w.c.rules, &p.request(0, &w.users[0].w)).unwrap();
    assert!(s.rest == 2000 && s.named.len() == 1 && !careful(&w.c.rules, &s)); let a = &s.accounts[0]; assert_eq!(a.inn - a.kept, 6000 + s.phi + s.cap as i128 + s.rest);
    // change at or under the dust floor is not counted as kept
    let dust = || { let mut w = start(); let p = w.build(0, &[0], &[w.payee(1, 8550)]).unwrap(); let s = w.users[0].dev.show::<Toy>(&w.c.rules, &p.request(0, &w.users[0].w)).unwrap(); (s.accounts[0].kept, s.rest, s.dust) };
    assert!(dust() == (0, 50, 50) && without(&["A2.dust"], dust) == (50, 0, 0)); }
#[test] fn signatures_use_fresh_bits() { let mut w = start(); let p = w.build(0, &[0], &[w.payee(1, 6000)]).unwrap(); let (q, d) = (p.request(0, &w.users[0].w), Device::new(w.users[0].seed, circuits::wallet::sig::Scheme::Real));
    let [a, b] = [0, 1].map(|_| d.approve::<Toy>(&w.c.rules, &q, |_| true).unwrap()); assert!(a.screen == b.screen && a.sigs[0].1 != b.sigs[0].1 && a.sigs.iter().chain(&b.sigs).all(|s| d.scheme.verify(&s.1, &w.users[0].w.accts[0].za.members[0].kd, &a.screen.msg))); }

/// An edited derivation leaves old addresses payable and hides what they receive; the wallet's test of its derivations refuses to start.
#[test] fn an_edited_derivation_hides_payments() { let mut w = start(); w.pay(0, 1, 6000).unwrap(); w.mine_all().unwrap(); let z = w.users[1].dev.single(1, 0);
    let scan = || Wallet::<Toy>::new(vec![Acct::new(z.clone(), None)]).map(|mut x| { x.scan(&w.c); x.balance() });
    assert!(scan() == Ok(15_000) && without(&["keys.text"], scan) == Err("keys.vector") && without(&["keys.text", "keys.vector"], scan) == Ok(0));
    // an edit to the derivation of notes hides the payment and leaves the mint
    assert!(without(&["keys.text.note"], scan) == Err("keys.vector") && without(&["keys.text.note", "keys.vector"], scan) == Ok(9_000)); }
#[test] fn wallets() {
    // a false header or change commitment earns no credit, and a false memo shows no text
    let lie = |edit: &dyn Fn(&mut Tx)| { let mut w = granted(short(), 5); let (a, b) = (w.user(1), w.user(1)); w.mint(&[(a, 0, 9000)]); let p = w.build(a, &[0], &[w.payee(b, 6000)]).unwrap(); let (h, x) = draw(&w.c, &p).unwrap();
        let mut t = p.version(&w.cf.p, x, 0, &[]); edit(&mut t); let v = w.grant(t, h); let k = w.force(&[v], h).unwrap(); w.apply(k).unwrap(); (w.users[b].w.balance(), w.users[a].w.balance(), w.users[a].w.sent.len(), w.users[b].w.notes.first().map(|n| n.text.is_some())) };
    assert_eq!(lie(&|_| ()), (6000, 2600, 1, Some(true)));
    for (name, bit) in [("open.cm", 0), ("open.zero", 60)] { let edit = |t: &mut Tx| t.slots[0].pay.hp ^= 1 << bit; assert!(lie(&edit).0 == 0 && without(&[name], || lie(&edit).0) > 0); }
    let fee = |t: &mut Tx| t.mt.cm_f[0] ^= 1; assert!(lie(&fee).1 == 0 && without(&["scan.change"], || lie(&fee).1) > 0);
    let memo = |t: &mut Tx| t.slots[0].pay.mem[20] ^= 1; assert!(lie(&memo) == (6000, 2600, 1, Some(false)) && without(&["mem.mac"], || lie(&memo).3) == Some(true));
    // replayed bytes do not repeat a nullifier secret or a pad across different payments
    let replay = || { let w = start(); let [p, q] = [6000, 5000].map(|v| w.users[0].w.build(&w.c, &[0], None, &[w.payee(1, v)], X::default(), vec![], 1, &Z).unwrap()); p.tx.l.iter().any(|a| q.tx.l.contains(a)) };
    assert!(!replay() && without(&["build.intent"], replay));
    attack(&["build.read"], || { let mut w = start(); let b = w.c.finish(Block::default()); w.c.apply(w.reg, &b).unwrap(); w.build(0, &[0], &[]).map(|_| ()) });
    let dust = || start().users[0].w.select(&short(), &[0], 9, 9050, &[]).map(|_| ()); assert!(dust() == Err("build.funds") && without(&["build.dust"], dust).is_ok());
    let prove = |names: &[&'static str], f: &dyn Fn(&mut W)| attack(names, || { let mut w = start(); w.idle(2); let p = w.build(0, &[0], &[w.payee(1, 6000)]).unwrap(); f(&mut w); draw(&w.c, &p).map(|_| ()) });
    prove(&["prove.deadline"], &|w| w.idle(8)); prove(&["prove.block"], &|w| { w.undo(1); w.mint(&[(1, 0, 5)]) }); prove(&["prove.spent"], &|w| { w.pay(0, 2, 6000).unwrap(); w.mine_all().unwrap() });
    attack(&["prove.first"], || { let mut w = start(); let p = w.build(0, &[0], &[w.payee(1, 6000)]).unwrap(); w.idle(4); w.finish(0, &p, &[0]).map(|_| ()) });
    attack(&["prove.coin"], || { let mut w = start(); let ((x, s), z) = (coin(&w, 0), w.rng.dg()); let p = w.users[0].w.build(&w.c, &[0], Some(vec![]), &[], x.clone(), s, 1, &z).unwrap(); w.c.utxo.remove(&x.ins[0]); draw(&w.c, &p).map(|_| ()) });
    // mode C: a service withholds the paths of the decoys, or of a note
    for u in [3, 1] { attack(&["history.verdict"], || { let mut w = start(); w.user(1); w.idle(1200); w.users[u].history.served = Some(|_, _, l| vec![vec![None]; l.len()]); w.session(u).map(|_| ()) }); }
    let fork = || { let mut w = start(); w.pay(0, 1, 6000).unwrap(); w.mine_all().unwrap(); w.undo(1); w.balanced() }; assert!(fork() && !without(&["scan.rewind"], fork)); }
