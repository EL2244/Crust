//! Attacks on rules K0 to K7 and on the relay. Pay grants any root here, so each attack meets only the rule that it aims at.
mod common; use common::*;
type W = World<Toy>;
fn start(seed: u64) -> W { let mut w = granted(short(), seed); let (a, _) = (w.user(1), w.user(1)); w.mint(&[(a, 0, 5000), (a, 0, 4000), (a, 0, 3000), (a, 0, 2500)]);
    let mut b = w.block(); b.coinbase = vec![(w.script(0, 0), 7000), (w.script(0, 1), 900)]; w.apply(b).unwrap(); w.settle(); w }
fn now(w: &W) -> (i64, u64) { let h = w.c.rules.default_anchor(w.c.tip()); (h, w.c.rules.default_x(h)) }
/// a plan that spends note n of user 0
fn plan(w: &mut W, n: usize) -> Plan { let (i, z) = (w.users[0].w.notes[n].clone(), w.rng.dg()); w.users[0].w.build(&w.c, &[0], Some(vec![i]), &[w.payee(1, 1000)], X::default(), vec![], 1, &z).unwrap() }
fn ver(w: &W, p: &Plan, x: u64, fee: u64) -> Tx { p.version(&w.c.rules.p, x, fee, &[]) }
fn mine(w: &mut W, txs: &[Tx], edit: impl FnOnce(&mut Block)) -> Res<()> { let h = now(w).0; let v: Vec<Version> = txs.iter().map(|t| w.grant(t.clone(), h)).collect(); let mut b = w.force(&v, h)?; edit(&mut b); w.apply(b) }
/// one version with an edit to its body
fn body(names: &[&'static str], edit: impl Fn(&mut W, &mut Tx)) { attack(names, || { let mut w = start(1); let p = plan(&mut w, 0); let mut t = ver(&w, &p, now(&w).1, 0); edit(&mut w, &mut t); mine(&mut w, &[t], |_| ()) }) }
/// an honest block with an edit to its header
fn header(names: &[&'static str], edit: impl Fn(&mut Block)) { attack(names, || { let mut w = start(1); let p = plan(&mut w, 0); let (h, x) = now(&w); let v = w.grant(ver(&w, &p, x, 0), h); let b = w.force(&[v], h)?; let mut b = w.c.finish(b); edit(std::sync::Arc::make_mut(&mut b)); w.c.apply(w.reg, &b) }) }
fn coin(w: &W, n: u8) -> (Coin, (Dg, u64, u32)) { let id = w.c.blocks[1].coinbase_id(); let o = w.c.utxo[&(id, n)]; ((id, n), (o.0, o.1, n as u32)) }
fn plain(w: &W, ins: &[u8], outs: &[u64]) -> Tx { let c: Vec<_> = ins.iter().map(|n| coin(w, *n)).collect(); let x = X { ins: c.iter().map(|c| c.0).collect(), outs: outs.iter().map(|v| (w.script(1, 0), *v)).collect(), ..Default::default() };
    Tx { branch: 1, auth: w.users[0].dev.sign_transparent(1, &x, &c.iter().map(|c| c.1).collect::<Vec<_>>(), 0), x, ..Default::default() } }
fn bare(w: &mut W, t: Tx) -> Res<()> { let mut b = w.block(); b.txs.push(t); w.apply(b) }
fn until(w: &mut W, t: u64) { while w.c.next() < t { w.idle(1); } }

#[test] fn blocks_k0() {
    header(&["K0.link"], |b| b.header.prev = [1; 4]); header(&["K0.anchor"], |b| b.header.anchor = [1; 4]); header(&["K0.wtx"], |b| b.header.wtx[0] ^= 1);
    header(&["K0.stamp.digest"], |b| b.header.stamps[0] ^= 1); header(&["K0.stream"], |b| b.header.stream[0] ^= 1); header(&["K5.header"], |b| b.header.epoch = Some((Z, Z)));
    attack(&["K0.bytes"], || { let mut w = start(1); w.c.rules.block_bytes = 2000; let p = plan(&mut w, 0); let t = ver(&w, &p, now(&w).1, 0); mine(&mut w, &[t], |_| ()) });
    attack(&["K0.stamps"], || { let mut w = start(1); w.c.rules.stamp_bytes = 100; let p = plan(&mut w, 0); let t = ver(&w, &p, now(&w).1, 0); mine(&mut w, &[t], |_| ()) });
    attack(&["K0.values"], || { let mut w = granted(Rules::short(Params { dg: 12, ..Params::SMALL }, Toy::CT), 1); w.filler = 10; let b = w.block(); w.apply(b) });
    attack(&["K6.twice"], || { let mut w = start(1); let t = plain(&w, &[1, 1], &[1800]); bare(&mut w, t) });
    // two versions of one transaction in a block
    attack(&["K4.tg1", "K4.tg0", "K0.distinct"], || { let mut w = start(1); let p = plan(&mut w, 0); let x = now(&w).1; let t = [ver(&w, &p, x, 0), ver(&w, &p, x, 400)]; mine(&mut w, &t, |_| ()) });
    attack(&["K0.distinct"], || without(&["K4.tg1", "K4.tg0"].iter().chain(if on("K0.distinct") { &[][..] } else { &["K0.distinct"] }).copied().collect::<Vec<_>>(), || { let mut w = start(1); let p = plan(&mut w, 0); let x = now(&w).1; let t = [ver(&w, &p, x, 0), ver(&w, &p, x, 400)]; mine(&mut w, &t, |_| ()) })); }
#[test] fn form_and_proof_k1_k2() {
    body(&["K1.repeat"], |_, t| t.l[1] = t.l[0]); body(&["K1.zero"], |_, t| t.mt.pairs[1][0] = Z); body(&["K1.max"], |_, t| t.mt.cm_f = MAX_DIGEST);
    body(&["K1.vbal", "K6.phi", "K6.spend"], |_, t| t.vbal = -(1 << 52)); body(&["K1.fee", "K6.pool"], |_, t| t.mt.fee = 1 << 52);
    body(&["K1.x", "K3.early"], |_, t| t.mt.x = u32::MAX);
    body(&["K1.cells"], |w, t| for _ in 0..60 { t.slots.push(t.slots[0].clone()); for _ in 0..4 { t.l.push(w.rng.dg()); t.mt.pairs.push([w.rng.dg(), w.rng.dg()]); } });
    attack(&["K1.canonical"], || { let mut w = start(1); let p = plan(&mut w, 0); let mut b = ver(&w, &p, now(&w).1, 0).encode(); b[14] = 2; Tx::parse(&b, Toy::CT).map(|_| ()) });
    attack(&["K1.canonical"], || { let mut w = start(1); let p = plan(&mut w, 0); let mut b = ver(&w, &p, now(&w).1, 0).encode(); b.push(0); Tx::parse(&b, Toy::CT).map(|_| ()) });
    let one = |names: &[&'static str], edit: &dyn Fn(&mut W, &mut Block)| attack(names, || { let mut w = start(1); let p = plan(&mut w, 0); let (h, x) = now(&w); let v = w.grant(ver(&w, &p, x, 0), h); let mut b = w.force(&[v], h)?; edit(&mut w, &mut b); w.apply(b) });
    one(&["K1.covered"], &|_, b| b.stamps.clear()); one(&["K1.check"], &|_, b| b.txs[0].mt.fee = 1); one(&["K1.check"], &|_, b| b.txs[0].slots[0].pay.mem[0] ^= 1);
    one(&["K1.seal"], &|w, b| b.stamps[0].object = w.grant(b.txs[0].clone(), b.stamps[0].h).object);
    attack(&["K1.order"], || { let mut w = start(1); let (p, q) = (plan(&mut w, 0), plan(&mut w, 1)); let (h, x) = now(&w); let ids = [&p, &q].map(|p| { let v = w.grant(ver(&w, p, x, 0), h); w.pool.admit(w.reg, &w.c, v, false).unwrap() });
        let b = w.block(); let mut b = w.pool.fill(&w.tower(), &w.c, &[vec![ids[0]], vec![ids[1]]], b).unwrap(); b.stamps.swap(0, 1); b.assign.swap(0, 1); w.apply(b) });
    attack(&["K2.anchor"], || { let mut w = start(1); w.idle(3); let p = plan(&mut w, 0); let (h, x) = now(&w); let v = w.grant(ver(&w, &p, x, 0), h - 2); let b = w.force(&[v], h - 2)?; w.apply(b) }); }
#[test] fn expiry_k3() {
    body(&["K3.branch"], |_, t| t.branch = 2); body(&["K3.step"], |_, t| t.mt.x -= 1); body(&["K3.early"], |_, t| t.mt.x += 4);
    attack(&["K3.late"], || { let mut w = start(1); let p = plan(&mut w, 0); let x = now(&w).1; until(&mut w, x + 1); let t = ver(&w, &p, x, 0); mine(&mut w, &[t], |_| ()) }); }
/// A note is spent at height t1 with expiry x1, and again at t2 with x2.
fn twice(names: &[&'static str], t1: u64, x1: u64, t2: u64, x2: u64) { attack(names, || { let mut w = start(1); let (p, q) = (plan(&mut w, 0), plan(&mut w, 0));
    until(&mut w, t1); let t = ver(&w, &p, x1, 0); mine(&mut w, &[t], |_| ()).unwrap(); until(&mut w, t2); let t = ver(&w, &q, x2, 0); mine(&mut w, &[t], |_| ()) }) }
#[test] fn recent_values_k4() { twice(&["K4.tg1"], 10, 15, 20, 27); twice(&["K4.tg0"], 10, 15, 63, 63); twice(&["K4.tg0"], 10, 15, 30, 35); twice(&["K4.bw"], 28, 35, 31, 31);
    // with a value kept for one epoch only, the second spend waits for the next
    let late = || { let mut w = start(1); let (p, q) = (plan(&mut w, 0), plan(&mut w, 0)); until(&mut w, 10); let t = ver(&w, &p, 15, 0); mine(&mut w, &[t], |_| ()).unwrap(); until(&mut w, 33); let t = ver(&w, &q, 39, 0); mine(&mut w, &[t], |_| ()) };
    assert!(late() == Err("K4.tg0") && without(&["K4.fwd.life"], late).is_ok());
    attack(&["K4.cmF"], || { let mut w = start(1); let (p, q) = (plan(&mut w, 0), plan(&mut w, 1)); let x = now(&w).1; let (a, mut b) = (ver(&w, &p, x, 0), ver(&w, &q, x, 0)); b.mt.cm_f = a.mt.cm_f; mine(&mut w, &[a, b], |_| ()) });
    attack(&["K4.mint"], || { let mut w = start(1); let p = plan(&mut w, 0); let (mut t, a) = (ver(&w, &p, now(&w).1, 0), w.address(1, 0)); t.mt.cm_f = Note::mint(w.c.next(), 0, 5, &a.pk).cm(); mine(&mut w, &[t], |b| b.mints.push(Mint { pk: a.pk, dv: a.dv, v: 5 })) }); }
#[test] fn balance_and_mints_k6_k7() {
    body(&["K6.phi"], |w, t| t.x.outs.push((w.script(0, 0), 401))); body(&["K6.spend"], |_, t| t.vbal = 0); body(&["K6.zero"], |_, t| t.x.expiry = 1000); body(&["K6.pool"], |_, t| t.vbal = 14501);
    let t = |names: &[&'static str], f: &dyn Fn(&W) -> Tx| attack(names, || { let mut w = start(1); let t = f(&w); bare(&mut w, t) });
    t(&["K6.sig"], &|w| { let mut t = plain(w, &[0], &[6000]); t.x.outs[0].1 = 6001; t }); t(&["K6.some"], &|w| plain(w, &[0], &[])); t(&["K6.phi"], &|w| plain(w, &[0], &[7001]));
    t(&["K6.value", "K6.phi"], &|w| plain(w, &[0], &[MAX + 1]));
    t(&["K6.time"], &|w| { let c = coin(w, 0); let x = X { ins: vec![c.0], outs: vec![(Z, 1)], lock: 100, expiry: 0 }; Tx { branch: 1, auth: w.users[0].dev.sign_transparent(1, &x, &[c.1], 0), x, ..Default::default() } });
    // the host lies to the signer about the amount of the coin
    let lie = || { let mut w = start(1); let c = coin(&w, 0); let x = X { ins: vec![c.0], outs: vec![(Z, 90)], ..Default::default() }; let t = Tx { branch: 1, auth: w.users[0].dev.sign_transparent(1, &x, &[(c.1 .0, 100, 0)], 0), x, ..Default::default() }; bare(&mut w, t) };
    assert!(lie() == Err("K6.sig") && without(&["m.amounts"], lie).is_ok());
    let m = |names: &[&'static str], v: &[u64]| attack(names, || { let mut w = start(1); let (a, mut b) = (w.address(0, 0), w.block()); b.mints = v.iter().map(|v| Mint { pk: a.pk, dv: a.dv, v: *v }).collect(); w.apply(b) });
    m(&["K7.count"], &[1; 17]); m(&["K7.value"], &[0]); m(&["K7.subsidy"], &[(1 << 40) + 1]); }
#[test] fn refusal_and_undo_restore_the_state() { let mut w = start(2); w.filler = 3; until(&mut w, 38); let (s, p) = (w.c.state(), plan(&mut w, 0)); let x = now(&w).1;
    let t = [ver(&w, &p, x, 0), plain(&w, &[0], &[6000])]; let h = now(&w).0; let v = w.grant(t[0].clone(), h); let mut b = w.force(&[v], h).unwrap(); b.txs.push(t[1].clone()); let mut bad = b.clone(); bad.stamps[0].h -= 1;
    assert!(w.apply(bad).is_err() && w.c.state() == s); w.apply(b).unwrap(); w.idle(5); assert!(w.c.closed.len() == 1 && w.balanced()); w.undo(6); assert!(w.c.state() == s && w.c.closed.is_empty() && w.balanced()); }

#[test] fn empty_blocks_are_undone() { let mut w = granted(short(), 2); w.idle(30); let s = w.c.state(); w.idle(45); w.undo(16); w.idle(3); w.undo(16); w.undo(16); assert!(w.c.state() == s); }
/// A server moves the boundary between two versions, so that a wallet that reads the stream misses the nullifiers.
#[test] fn the_stream_parses_in_one_way() { attack(&["K0.stream", "stream.cells"], || { let mut w = start(1); let (p, z) = (plan(&mut w, 0), w.rng.dg());
    let q = w.users[0].w.build(&w.c, &[0], Some(vec![w.users[0].w.notes[1].clone()]), &[], X::default(), vec![], 2, &z).unwrap(); let x = now(&w).1; let b = Block { txs: vec![ver(&w, &p, x, 0), ver(&w, &q, x, 0)], ..Default::default() };
    let cut = |m: &[u8]| { let (n, d) = (m.len() - 44, delivery::hash::dg); Mutable { pairs: m[..n].chunks(64).map(|p| [d(p), d(&p[32..])]).collect(), fee: u64::from_le_bytes(m[n..n + 8].try_into().unwrap()), cm_f: d(&m[n + 8..]), x: u32::from_le_bytes(m[n + 40..].try_into().unwrap()) } };
    let m = [b.txs[0].mt.encode(), b.txs[1].mt.encode()].concat(); let mut o = Block { txs: vec![b.txs[1].clone(), b.txs[0].clone()], ..Default::default() }; (o.txs[0].mt, o.txs[1].mt) = (cut(&m[..492]), cut(&m[492..]));
    // the words after the ciphertexts: a_F, a_{4c-4} and the headers of each version
    let h = |t: &Tx| [&t.l[t.l.len() - 1][..], &t.l[t.l.len() - 4], &t.slots.iter().flat_map(|s| [s.ho, s.pay.hp]).collect::<Vec<_>>()].concat(); let s = [h(&b.txs[0]), h(&b.txs[1])].concat();
    for (t, s) in o.txs.iter_mut().zip([&s[..12], &s[12..]]) { let n = t.l.len(); (t.l[n - 1], t.l[n - 4]) = (s[..4].try_into().unwrap(), s[4..8].try_into().unwrap()); for (y, v) in t.slots.iter_mut().zip(s[8..].chunks(2)) { (y.ho, y.pay.hp) = (v[0], v[1]); } }
    let ct: Vec<Dg> = b.txs.iter().flat_map(|t| t.ct_digests()).collect(); if o.stream(&ct) == b.stream(&ct) { Ok(()) } else { Err("K0.stream") } }) }
#[test] fn counts_fit_in_a_byte() { let mut w = start(1); let t = plain(&w, &[0], &[1; 256]); assert_eq!(bare(&mut w, t), Err("K1.form")); }
/// An output shown twice in one epoch is one note. Rule K4 refuses its pad, and a wallet would credit it once.
#[test] fn an_output_is_credited_once() { let run = || { let mut w = start(1); let (p, q) = (plan(&mut w, 0), plan(&mut w, 1)); let x = now(&w).1; let (a, mut b) = (ver(&w, &p, x, 0), ver(&w, &q, x, 0));
        (b.l[2], b.mt.pairs[2], b.slots[0].pay) = (a.l[2], a.mt.pairs[2], a.slots[0].pay.clone()); mine(&mut w, &[a, b], |_| ())?; Ok(w.users[1].w.balance()) };
    assert!(run() == Err("K4.tg1") && without(&["K4.tg1"], run) == Ok(1000) && without(&["K4.tg1", "scan.once"], run) == Ok(2000)); }

fn admit(w: &mut W, t: Tx, h: i64) -> Res<Dg> { let v = w.grant(t, h); w.pool.admit(w.reg, &w.c, v, false) }
#[test] fn relay_of_versions() {
    let one = |names: &[&'static str], f: &dyn Fn(&mut W, &Plan) -> Version| attack(names, || { let mut w = start(1); w.idle(6); let p = plan(&mut w, 0); let v = f(&mut w, &p); w.pool.admit(w.reg, &w.c, v, false).map(|_| ()) });
    let at = |w: &W, t: &Tx, h: i64, id: usize, rank: u64, kid: &step::Object| { let m = sighash_of(&t.effecting(), &[]); w.reg.step(id, rank, &[kid], &(t.vd(&m), w.c.anchor(h).digest()), &Default::default()).unwrap() };
    one(&["relay.rank"], &|w, p| { let (h, x) = now(w); let t = ver(w, p, x, 0); Version { object: at(w, &t, h, PAY, 103, &w.null).encode(), tx: t, h } });
    one(&["relay.id", "relay.rank"], &|w, p| { let (h, x) = now(w); let v = w.grant(ver(w, p, x, 0), h); Version { object: w.force(&[v.clone()], h).unwrap().stamps[0].object.clone(), ..v } });
    one(&["relay.default"], &|w, p| { let (h, x) = now(w); w.grant(ver(w, p, x - 4, 0), h) });
    one(&["relay.fee"], &|w, p| { let (h, x) = now(w); let mut t = ver(w, p, x, 0); t.vbal -= 1; w.grant(t, h) });
    one(&["relay.K4.self"], &|w, p| { let (h, x) = now(w); let mut t = ver(w, p, x, 0); t.mt.cm_f = t.mt.pairs[0][1]; w.grant(t, h) });
    one(&["relay.check"], &|w, p| { let (h, x) = now(w); let mut v = w.grant(ver(w, p, x, 0), h); v.tx.mt.cm_f[0] ^= 1; v });
    one(&["relay.K4"], &|w, p| { let q = plan(w, 0); let t = ver(w, &q, now(w).1, 0); mine(w, &[t], |_| ()).unwrap(); let (h, x) = now(w); w.grant(ver(w, p, x, 0), h) });
    one(&["relay.grid"], &|w, p| { w.c.rules.grid = 2; let h = w.c.tip() - 1 | 1; w.grant(ver(w, p, w.c.rules.default_x(h), 0), h) });
    one(&["relay.deep"], &|w, p| { let (h, x) = now(w); w.c.rules.lag = 3; w.grant(ver(w, p, x, 0), h) });
    one(&["relay.remain"], &|w, p| { let (h, x) = now(w); w.c.rules.remain[0] = 3; until(w, x - 1); w.grant(ver(w, p, x, 0), h) });
    // records: another spend of the note, a plain copy on a lower rung, an early renewal, a renewal on a lower rung
    let two = |names: &[&'static str], wait: u64, fee: [u64; 2], other: bool| attack(names, || { let mut w = start(1); until(&mut w, 8); let (p, q) = (plan(&mut w, 0), plan(&mut w, 0)); let (h, x) = now(&w); let t = ver(&w, &p, x, fee[0]); admit(&mut w, t, h).unwrap();
        w.idle(wait); let (h, x) = now(&w); let t = ver(&w, if other { &q } else { &p }, x, fee[1]); admit(&mut w, t, h).map(|_| ()) });
    two(&["relay.yield"], 0, [0, 1200], true); two(&["relay.yield"], 0, [400, 0], false); two(&["relay.yield"], 4, [0, 0], false);
    let low = || { let mut w = start(1); until(&mut w, 8); let p = plan(&mut w, 0); let (h, x) = now(&w); let t = ver(&w, &p, x, 400); admit(&mut w, t, h).unwrap(); w.idle(7); let (h, x) = now(&w); let t = ver(&w, &p, x, 0); admit(&mut w, t, h) };
    assert!(low() == Err("relay.yield") && without(&["relay.rung"], low).is_ok());
    // a bump and a timely renewal displace; an evicted version returns only if there is room, and its record still bars a conflict
    let mut w = start(1); until(&mut w, 8); let (p, q, r) = (plan(&mut w, 0), plan(&mut w, 0), plan(&mut w, 1)); let (h, x) = now(&w); let t = ver(&w, &p, x, 0); admit(&mut w, t, h).unwrap(); let t = ver(&w, &p, x, 400); admit(&mut w, t.clone(), h).unwrap();
    let u = ver(&w, &r, x, 0); admit(&mut w, u.clone(), h).unwrap(); assert_eq!(w.pool.versions.len(), 2); w.pool.room = 1; w.pool.evict(&mut w.rng); assert!(w.pool.versions.is_empty());
    assert_eq!(admit(&mut w, u.clone(), h), Err("relay.evicted")); let kept = w.pool.clone(); assert!(without(&["relay.evicted"], || admit(&mut w, u.clone(), h)).is_ok()); w.pool = kept; let c = ver(&w, &q, x, 1200); assert_eq!(admit(&mut w, c, h), Err("relay.yield")); w.pool.room = 0; admit(&mut w, u, h).unwrap();
    w.idle(7); let (h, x) = now(&w); let t = ver(&w, &r, x, 0); admit(&mut w, t, h).unwrap(); assert_eq!(w.pool.versions.len(), 1); w.mine_all().unwrap(); assert!(w.balanced() && w.pool.versions.is_empty()); }
/// An evicted version spends two notes, and a block spends one of them. Its record goes, and the other note can be spent.
#[test] fn a_block_clears_the_records_that_it_kills() { let run = || { let mut w = start(1); until(&mut w, 8); let (i, z) = (w.users[0].w.notes[..2].to_vec(), w.rng.dg());
        let both = w.users[0].w.build(&w.c, &[0], Some(i), &[], X::default(), vec![], 1, &z).unwrap(); let (p, q) = (plan(&mut w, 0), plan(&mut w, 1)); let (h, x) = now(&w); let t = ver(&w, &both, x, 0); admit(&mut w, t, h).unwrap();
        w.pool.room = 1; w.pool.evict(&mut w.rng); w.pool.room = 0; let t = ver(&w, &p, x, 0); mine(&mut w, &[t], |_| ()).unwrap(); let (h, x) = now(&w); let t = ver(&w, &q, x, 0); admit(&mut w, t, h).map(|_| ()) };
    assert!(run().is_ok() && without(&["relay.killed"], run) == Err("relay.yield")); }
fn pooled(n: usize) -> (W, Vec<Dg>) { let mut w = granted(short(), 3); let (a, _) = (w.user(1), w.user(1)); w.mint(&vec![(a, 0, 3000); n]); w.settle();
    let ids = (0..n).map(|i| { let p = plan(&mut w, i); let (h, x) = now(&w); let t = ver(&w, &p, x, 0); admit(&mut w, t, h).unwrap() }).collect(); (w, ids) }
#[test] fn relay_of_aggregates() {
    let one = |names: &[&'static str], f: &dyn Fn(&mut W, &[Dg], &Held) -> Aggregate| attack(names, || { let (mut w, ids) = pooled(8); let a = w.pool.aggregate(&w.tower(), &w.c, &ids[..6]).unwrap(); let m = f(&mut w, &ids, &a); w.pool.pull(w.reg, &w.c, &m).map(|_| ()) });
    one(&["agg.sorted"], &|_, _, a| { let mut m = Pool::message(a, |_| true); m.vids.swap(0, 1); m });
    one(&["agg.check"], &|_, ids, a| { let mut m = Pool::message(a, |_| true); m.vids[0] = ids[7]; m.vids.sort(); m });
    one(&["agg.rank"], &|w, ids, _| { let h = now(w).0; let (d, v) = w.pool.descend(&w.tower(), &w.c, &ids[..6], h, 253).unwrap(); let mut v = v; v.sort(); Aggregate { vids: v, cuts: vec![], h, object: w.tower().wrap(REL, Some(203), &d).unwrap().obj.encode() } });
    one(&["agg.id", "agg.rank"], &|w, ids, _| { let h = now(w).0; let (d, mut v) = w.pool.descend(&w.tower(), &w.c, &ids[..6], h, 253).unwrap(); v.sort(); Aggregate { vids: v, cuts: vec![], h, object: w.tower().seal(&d).unwrap().obj.encode() } });
    one(&["agg.half"], &|w, ids, a| { for id in &ids[..4] { w.pool.versions.remove(id); } Pool::message(a, |id| !ids[..4].contains(id)) });
    one(&["agg.new"], &|w, ids, a| { w.pool.pull(w.reg, &w.c, &Pool::message(a, |_| true)).unwrap(); Pool::message(&w.pool.aggregate(&w.tower(), &w.c, &ids[..7]).unwrap(), |_| true) });
    // one version four times, and versions out of order, sent as cuts that the receiver restores
    let made = |w: &W, v: [&Dg; 4], live: usize| { let (h, t) = (now(w).0, w.tower()); let k = v.map(|id| &w.pool.versions[id].piece); let to = circuits::tower::Target { anc: *w.c.anchor(h), ring: &|_| None };
        Aggregate { vids: vec![*v[live]], cuts: (0..4).filter(|i| *i != live).map(|i| (i as u32, k[i].tree.root)).collect(), h, object: t.release(&t.merge(DR, &k, vec![], &to, &[]).unwrap()).unwrap().obj.encode() } };
    one(&["agg.order"], &|w, _, a| made(w, [0, 1, 3, 2].map(|i| a.list[i].1.as_ref().unwrap()), 0));
    one(&["agg.order"], &|w, ids, _| made(w, [&ids[0]; 4], 0));
    // one proof sent under many lists costs one Check, and the fullest list is kept; a failure is remembered
    let checks = || { let (mut w, ids) = pooled(8); let a = w.pool.aggregate(&w.tower(), &w.c, &ids).unwrap(); let n = w.pool.checks; for id in &ids[..4] { let _ = w.pool.pull(w.reg, &w.c, &Pool::message(&a, |x| x != id)); }
        (w.pool.checks - n, w.pool.aggregates.values().next().unwrap().list.iter().filter(|x| x.1.is_some()).count()) };
    assert!(checks() == (1, 8) && without(&["agg.restore"], checks) == (1, 7) && without(&["agg.name", "agg.new"], checks).0 == 4);
    let (mut w, ids) = pooled(8); let mut m = Pool::message(&w.pool.aggregate(&w.tower(), &w.c, &ids[..6]).unwrap(), |_| true); m.vids[0] = ids[7]; m.vids.sort();
    assert!(w.pool.pull(w.reg, &w.c, &m) == Err("agg.check") && w.pool.pull(w.reg, &w.c, &m) == Err("agg.failed") && without(&["agg.failed"], || w.pool.pull(w.reg, &w.c, &m)) == Err("agg.check"));
    // the last version of five is sent as two cuts, its halves; the fuller list then replaces list and tree
    let (mut w, ids) = pooled(5); let a = w.pool.aggregate(&w.tower(), &w.c, &ids).unwrap(); let last = a.list[4].1.unwrap(); let t = w.pool.versions[&last].v.tx.clone(); let mut m = Pool::message(&a, |id| *id != last);
    m.cuts = vec![(4, facts::values::sn(&Z, &facts::values::quad(&t.facts()))), (5, t.bundle(&sighash_of(&t.effecting(), &[])))]; let name = w.pool.pull(w.reg, &w.c, &m).unwrap();
    assert!(w.pool.pull(w.reg, &w.c, &Pool::message(&a, |_| true)) == Ok(name) && w.pool.aggregates[&name].piece.tree == a.piece.tree);
    // two overlapping aggregates with a dead version are merged, lifted, sorted and mined in two stamps
    let (mut w, ids) = pooled(12); let a = w.pool.aggregate(&w.tower(), &w.c, &ids[..5]).unwrap(); w.idle(1); let b = w.pool.aggregate(&w.tower(), &w.c, &ids[4..10]).unwrap(); w.mine(&[vec![ids[0]]]).unwrap();
    for x in [&a, &b] { let m = Pool::message(x, |id| *id != ids[0]); w.pool.pull(w.reg, &w.c, &m).unwrap(); } assert_eq!(w.pool.plan(&w.c, &ids[1..10], now(&w).0, 253).len(), 2); assert_eq!(Pool::message(&a, |id| *id != ids[0]).cut_bytes(), 40);
    w.mine(&[ids[1..10].to_vec(), ids[10..].to_vec()]).unwrap(); assert!(w.balanced() && w.pool.versions.is_empty() && w.pool.aggregates.is_empty() && w.c.blocks.last().unwrap().assign.len() == 11); }
#[test] fn old_anchors_and_the_planner() {
    // the versions are proved again under an anchor that will leave the ring before they expire
    attack(&["agg.anchor"], || { let mut w = start(1); w.idle(300); let (h, x) = now(&w); let t = [0, 1].map(|i| { let p = plan(&mut w, i); ver(&w, &p, x, 0) }); let mut old = Pool::default();
        let ids = t.clone().map(|t| admit(&mut w, t, h).unwrap()); for t in t { let v = w.grant(t, h - 260); without(&["relay.default"], || old.admit(w.reg, &w.c, v, false)).unwrap(); }
        let (d, mut vids) = old.descend(&w.tower(), &w.c, &ids, h - 260, 192).unwrap(); vids.sort(); let m = Aggregate { vids, cuts: vec![], h: h - 260, object: w.tower().release(&d).unwrap().obj.encode() }; w.pool.pull(w.reg, &w.c, &m).map(|_| ()) });
    let (mut w, ids) = pooled(8); let a = w.pool.aggregate(&w.tower(), &w.c, &ids[..6]).unwrap(); w.pool.pull(w.reg, &w.c, &Pool::message(&a, |_| true)).unwrap(); let n = |want: &[Dg], cap| w.pool.plan(&w.c, want, now(&w).0, cap).len();
    assert!(n(&ids, 253) == 1 && n(&ids, 197) == 0 && n(&ids[..2], 253) == 0 && n(&ids[..1], 253) == 0);
    assert!(without(&["plan.rank"], || n(&ids, 197)) == 1 && without(&["plan.half"], || (n(&ids[..2], 253), n(&ids[..1], 253))) == (1, 0) && without(&["plan.half", "plan.new"], || n(&ids[..1], 253)) == 1);
    let undo = || { let mut w = start(1); let (s, t) = (w.c.state(), plain(&w, &[0], &[6000])); bare(&mut w, t).unwrap(); w.undo(1); w.c.state() == s }; assert!(undo() && !without(&["undo.coins"], undo));
    let undo = || { let mut w = start(1); w.idle(2); let s = w.c.state(); w.undo(1); w.mint(&[(0, 0, 5)]); w.undo(1); w.idle(1); w.c.state() == s }; assert!(undo() && ["undo.sets", "undo.trees", "undo.pool"].iter().all(|n| !without(&[n], undo)));
    let undo = || { let mut w = start(1); w.idle(2); let s = w.c.state(); w.idle(2); w.undo(2); w.c.state() == s }; assert!(undo() && !without(&["undo.ring"], undo));
    // a payment whose pad does not come from the outgoing key is not listed as sent
    let sent = || { let mut w = start(1); let p = plan(&mut w, 0); let mut t = ver(&w, &p, now(&w).1, 0); t.l[0][0] ^= 1; t.l[1][0] ^= 1; mine(&mut w, &[t], |_| ()).unwrap(); w.users[0].w.sent.len() }; assert!(sent() == 0 && without(&["scan.sent.pad"], sent) == 1); }
