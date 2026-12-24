//! Honest histories. Each returns a line of what it saw, and panics if a rule or a balance is off.
use crate::{block::columns, chain::Chain, device::*, host::*, notes::*, proofs::*, request::{self, Ref}, rules::*, tx::*, world::*, xsig};
use base::Z;
use kem::Kem;

const K1: u64 = 1_000_000;
fn fee(w: u64) -> u64 { w * FEE_UNIT }
fn request(accounts: &[usize], pays: Vec<Payment>) -> Request { Request { accounts: accounts.to_vec(), pays, ..Default::default() } }
/// The stamp that this setup gives to sealed transactions.
fn stamp(s: &Setup) -> u8 { (s.form != Form::Bare) as u8 }

/// The reference payment, bare, then the payee spends the note under a seal.
pub fn payment<K: Kem>(s: &Setup) -> String {
    let mut w = World::<K>::new(s, 1);
    let (a, b) = (w.person(), w.person());
    w.fund(a, 0, &[K1, K1]);
    w.ripen();
    let p = w.payment(b, 0, 3 * K1 / 2);
    let x = w.pay(a, &request(&[0], vec![p]), &[a]).unwrap();
    let bare = w.template(&[(&x, 0)]).unwrap();
    w.chain.apply(&bare).unwrap();
    assert_eq!((w.balance(a, 0), w.balance(b, 0)), (K1 / 2 - fee(2 + s.wa), 3 * K1 / 2));
    assert_eq!(w.people[b].host.view.notes[0].memo.as_deref(), Some(&b"memo"[..]));
    assert!(matches!(&w.people[a].host.view.sent[..], [r] if r.confirmed && r.value == 3 * K1 / 2));
    w.sync(MINER);
    assert!(matches!(&w.people[MINER].host.view.sent[..], [r, q] if !r.confirmed && !q.confirmed && r.value == K1));
    w.ripen();
    let p = w.payment(a, 0, K1);
    let y = w.pay(b, &request(&[0], vec![p]), &[b]).unwrap();
    let sealed = w.template(&[(&y, stamp(s))]).unwrap();
    w.chain.apply(&sealed).unwrap();
    assert_eq!(w.balance(a, 0) + w.balance(b, 0), w.chain.pool);
    let stream = columns(&[x.tx.clone()]).concat().len() - 32 + K::CT - 16 + 32;
    format!("address {} B, stream {stream} B, body {} B, on the wire {} B, objects {:?} B, evidence bare {} B, then {} B", w.address(a, 0).encode().len(),
        x.tx.body_len(), x.tx.encode().len(), x.objects.iter().map(|o| o.len()).collect::<Vec<_>>(), bare.evidence_len(), sealed.evidence_len())
}

/// A t-of-n account pays in the given class; the last t members sign.
pub fn quorum<K: Kem>(s: &Setup, t: usize, n: usize, class: u8) -> String {
    let mut w = World::<K>::new(s, 2);
    let m: Vec<usize> = (0..n).map(|_| w.person()).collect();
    let za = w.enrol(&m, t as u64, class).unwrap();
    let acc = w.account(m[0], &za);
    w.fund(m[0], acc, &[K1]);
    w.ripen();
    let mut r = request(&[acc], vec![w.payment(MINER, 0, K1 / 2)]);
    if class > 0 { r.height = Some(default_height(w.chain.tip()) + [0, 40, 1224][class as usize]); }
    let mut x = w.approve(m[0], &r, &m[n - t..]).unwrap();
    if s.design.flat() { for seat in 0..n { let mut junk = x.signed[0].last().unwrap().1.clone(); junk[0] ^= 2; x.signed[0].insert(0, (seat, junk)); } }
    assert_eq!(x.plan.approve.class, class);
    let sent = x.plan.approve.encode(s.design);
    assert!(x.gate_seeds.iter().all(|g| sent.windows(32).all(|w| w != base::bytes(g))), "a gate seed left the builder");
    let x = w.release(m[0], &x).unwrap();
    w.mine(&[(&x, stamp(s))]).unwrap();
    for p in m { assert_eq!(w.balance(p, acc), K1 / 2 - fee(2 + s.wa)); }
    format!("{t} of {n}, class {class}: mined")
}

/// Several single accounts of one seed pay in one transaction of c cells.
pub fn wide<K: Kem>(s: &Setup, accounts: usize, c: usize) -> String {
    let mut w = World::<K>::new(s, 3);
    let a = w.person();
    for i in 1..accounts { w.single(a, 1, i as u64); }
    for i in 0..2 * c { w.fund(a, i % accounts, &[K1]); }
    w.ripen();
    let pays = (0..c).map(|_| w.payment(MINER, 0, 2 * K1 - K1 / 50)).collect();
    let session = w.approve(a, &request(&(0..accounts).collect::<Vec<_>>(), pays), &[a]).unwrap();
    let x = w.release(a, &session).unwrap();
    assert_eq!(x.tx.c(), c);
    w.mine(&[(&x, 0)]).unwrap();
    assert_eq!((0..accounts).map(|i| w.balance(a, i)).sum::<u64>(), c as u64 * K1 / 50 - fee(2 * c as u64 + s.wa));
    format!("{accounts} accounts, {c} cells: request to the device {} B, body {} B, upload {} B", session.plan.approve.encode(s.design).len(), x.tx.body_len(), x.tx.encode().len() + x.objects.concat().len())
}

/// Under a flat proof, the fewest notes whose accounts need at most r signatures.
pub fn fitting<K: Kem>(s: &Setup) -> String {
    let mut w = World::<K>::new(s, 12);
    let a = w.person();
    for i in 1..=s.r { w.single(a, 1, i as u64); w.fund(a, i, &[2 * K1]); }
    w.fund(a, 0, &[2 * K1]);
    w.fund(a, 0, &[K1, K1]);
    w.ripen();
    let r = request(&(0..=s.r).collect::<Vec<_>>(), vec![w.payment(MINER, 0, (2 * s.r as u64 + 1) * K1 + K1 / 2)]);
    let x = w.approve(a, &r, &[a]).unwrap();
    assert_eq!((x.accounts.len(), x.plan.inputs().len()), (s.r, s.r + 2));
    format!("{} notes of {} accounts: approved", s.r + 2, s.r)
}

/// Each rung of a fee bump, with the same proofs; the change is spent afterwards.
pub fn bump<K: Kem>(s: &Setup) -> String {
    let mut len = 0;
    for j in 1..=2 {
        let mut w = World::<K>::new(s, 4);
        let a = w.person();
        w.fund(a, 0, &[K1]);
        w.ripen();
        let r = request(&[0], vec![w.payment(MINER, 0, K1 / 2)]);
        let session = w.approve(a, &r, &[a]).unwrap();
        let mut x = w.release(a, &session).unwrap();
        x.tx.token = session.token(s.design.suite(), j);
        len = x.tx.body_len();
        w.mine(&[(&x, 0)]).unwrap();
        let left = K1 / 2 - (fee(2 + s.wa) << j);
        assert_eq!(w.balance(a, 0), left);
        w.ripen();
        let r = Request { waive_reserve: true, ..request(&[0], vec![w.payment(MINER, 0, left - fee(2 + s.wa))]) };
        let y = w.pay(a, &r, &[a]).unwrap();
        w.mine(&[(&y, 0)]).unwrap();
        assert_eq!(w.balance(a, 0), 0);
    }
    format!("both rungs: body {len} B")
}

/// Shielding, unshielding and a transparent-only transaction.
pub fn transparent<K: Kem>(s: &Setup) -> String {
    let mut w = World::<K>::new(s, 5);
    let a = w.person();
    let (c0, c1) = (w.fund_coin(a, 0, K1), w.fund_coin(a, 1, K1));
    w.ripen();
    let x = w.pay(a, &Request { coins: vec![c0], ..request(&[0], vec![]) }, &[a]).unwrap();
    let out = XOut { kind: SINGLE_KEY, script: xsig::script(&[9; 4]), amount: K1 / 2 };
    let mut t = Tx { version: VERSION, branch: BRANCH, x: X { ins: vec![XIn { kind: SINGLE_KEY, outpoint: c1.outpoint }], outs: vec![out], ..Default::default() }, ..Default::default() };
    t.xauth = w.people[a].device.sign_transparent(VERSION, BRANCH, &t.x, &[c1.prev], 0, &[c1.path]).iter().map(|s| (ALL, *s)).collect();
    w.mine(&[(&x, 0), (&Bundle { tx: t, objects: vec![] }, 0)]).unwrap();
    assert_eq!(w.balance(a, 0), K1 - fee(3 + s.wa));
    w.ripen();
    let y = w.pay(a, &Request { outs: vec![out], e: 1, ..request(&[0], vec![]) }, &[a]).unwrap();
    w.mine(&[(&y, stamp(s))]).unwrap();
    assert_eq!(w.balance(a, 0), K1 / 2 - 3 * fee(3 + s.wa));
    assert_eq!(w.balance(a, 0), w.chain.pool);
    "in, out and transparent only: mined".into()
}

/// A joint transaction of np parties; the second has two cells.
pub fn joint<K: Kem>(s: &Setup, np: usize) -> String {
    let mut w = World::<K>::new(s, 6);
    let m: Vec<usize> = (0..np).map(|_| w.person()).collect();
    for p in &m { w.fund(*p, 0, &[K1]); }
    w.ripen();
    let parties: Vec<_> = m.iter().enumerate().map(|(i, p)| (*p, request(&[0], vec![w.payment(MINER, 0, K1 / 2)]), 1 + (i == 1) as usize, vec![*p])).collect();
    let (mut x, sessions) = w.joint(&parties, 0).unwrap();
    x.tx.token = sessions[0].token(s.design.suite(), 1);
    w.mine(&[(&x, 1)]).unwrap();
    assert_eq!(w.balance(m[0], 0), K1 / 2 - fee(5) - fee(2 * np as u64 + 5));
    assert_eq!(w.balance(m[1], 0), K1 / 2 - fee(4));
    format!("{np} parties: mined")
}

/// A reorganization replaces the anchor and not the pinned block: a new P, and no new approval.
pub fn reorganization<K: Kem>(s: &Setup) -> String {
    let mut w = World::<K>::new(s, 7);
    let a = w.person();
    w.fund(a, 0, &[K1]);
    w.empty(40);
    let r = request(&[0], vec![w.payment(MINER, 0, K1 / 2)]);
    let session = w.approve(a, &r, &[a]).unwrap();
    let x = w.release(a, &session).unwrap();
    w.mine(&[(&x, 0)]).unwrap();
    let (tip, h) = (w.chain.tip(), session.plan.height());
    while w.chain.tip() >= h { w.chain.undo().unwrap(); }
    assert_eq!(w.balance(a, 0), K1);
    w.fund(MINER, 0, &[5]);
    w.wait_until(tip);
    assert_eq!(w.mine(&[(&x, 0)]), Err(vec!["C3.bare.value"]));
    let mut y = x.clone();
    y.objects[0] = Host::<K>::values(&w.chain, &*w.prover(), &session).unwrap().remove(0);
    w.mine(&[(&y, 0)]).unwrap();
    assert_eq!(w.balance(a, 0), K1 / 2 - fee(2 + s.wa));
    "new anchor, same approval: mined".into()
}

/// Two seals and bare proofs in one block, and a range seal over the bare ones later.
pub fn mixed<K: Kem>(s: &Setup) -> String {
    let mut w = World::<K>::new(s, 8);
    let m: Vec<usize> = (0..5).map(|_| w.person()).collect();
    for p in &m { w.fund(*p, 0, &[K1]); }
    w.ripen();
    let x: Vec<Bundle> = m.iter().map(|p| { let r = request(&[0], vec![w.payment(MINER, 0, K1 / 2)]); w.pay(*p, &r, &[*p]).unwrap() }).collect();
    let facts: Vec<_> = x.iter().map(|b| (w.facts(&b.tx), b.objects.clone())).collect();
    w.mine(&[(&x[0], 1), (&x[1], 0), (&x[2], 2), (&x[3], 1)]).unwrap();
    w.mine(&[(&x[4], 0)]).unwrap();
    let last = w.chain.tip() | 63;
    w.wait_until(last + FINAL);
    let seal = w.prover().seal(&[facts[1].clone(), facts[4].clone()]).unwrap();
    w.chain.check_range_seal(last, &w.chain.hash(last).unwrap(), &seal).unwrap();
    pruned(&w.chain);
    "two seals, bare proofs and a range seal: accepted, also by a pruned node".into()
}

/// A payer proof and an address proof, and a proof of delivery.
pub fn disclosure<K: Kem>(s: &Setup) -> String {
    let mut w = World::<K>::new(s, 9);
    let a = w.person();
    w.fund(a, 0, &[K1, K1]);
    w.ripen();
    let p = w.payment(MINER, 0, 3 * K1 / 2);
    let x = w.pay(a, &request(&[0], vec![p.clone()]), &[a]).unwrap();
    w.mine(&[(&x, 0)]).unwrap();
    w.sync(a);
    let (cell, su) = (&x.tx.cells[0], s.design.suite());
    let place = Place { ad: action_label(&cell.nf[1], &cell.rk, 1), rho: cell.nf[1], cm: cell.cm[1], hdr: Some(cell.hdr[1]), meta: Default::default() };
    let seed = trial_out::<K>(su, &w.people[a].host.accounts[0].account.fvk.ovk, &cell.ct, &cell.out, &place).unwrap().seed;
    assert_eq!(delivered::<K>(su, |v| w.rules.payable(w.chain.next(), v), &p.to.fingerprint::<K>(su, &w.rules.tv(1).unwrap()), &p.to, &seed, &cell.ct, &place).unwrap().v, p.v);
    let n = w.people[a].host.view.notes.iter().find(|n| n.nf == cell.nf[1]).unwrap().clone();
    let subject = request::Subject::Payer { txid: x.tx.txid(), a: 1, nf: n.nf, cm: cell.cm[1], cell: cell.digests() };
    let spend = request::Spend { r: 0, v: n.note.v, rho: n.note.rho, rcm: n.note.rcm, bl: n.bl, meta: n.meta };
    let d = disclose(&mut w, a, &subject, Shadowed::Note(n), AttestOpening::Payer(spend, cell.clone())).unwrap();
    check_disclosure::<K>(&w.chain, &subject, &[7; 4], b"for Carol", None, &d).unwrap();
    w.ripen();
    let r = request(&[0], vec![w.payment(MINER, 0, 5)]);
    let y = w.approve(a, &r, &[a]).unwrap();
    let (cell, spend) = y.plan.own().map(|o| (o.1.clone(), o.2.clone())).next().unwrap();
    let y = w.release(a, &y).unwrap();
    w.mine(&[(&y, 0)]).unwrap();
    let j = (spend[1].v == 0) as usize;
    let subject = request::Subject::Payer { txid: y.tx.txid(), a: j as u64, nf: cell.nf[j], cm: cell.cm[j], cell: cell.digests() };
    let d = disclose(&mut w, a, &subject, Shadowed::Dummy(cell.rk, j), AttestOpening::Payer(spend[j].clone(), cell)).unwrap();
    check_disclosure::<K>(&w.chain, &subject, &[7; 4], b"for Carol", None, &d).unwrap();
    let to = w.address(a, 0);
    let subject = request::Subject::Addr(to.fingerprint::<K>(su, &w.rules.tv(1).unwrap()));
    let d = disclose(&mut w, a, &subject, Shadowed::Address(to.d), AttestOpening::Addr(to.d)).unwrap();
    check_disclosure::<K>(&w.chain, &subject, &[7; 4], b"for Carol", Some(&to), &d).unwrap();
    assert!(check_disclosure::<K>(&w.chain, &subject, &[8; 4], b"for Carol", Some(&to), &d).is_err());
    "delivery, payer and address proofs: accepted".into()
}
/// A disclosure from the shadow cell of account 0 of p, for the nonce [7; 4]: its fact, a value proof and an authority proof.
pub fn disclose<K: Kem>(w: &mut World<K>, p: usize, subject: &request::Subject, what: Shadowed, opening: AttestOpening) -> R<Disclosure> {
    let (nu, text, branch) = ([7; 4], b"for Carol".to_vec(), w.chain.rules.at(w.chain.tip()).id);
    let cell = w.people[p].host.shadow(&w.chain, 0, subject, &nu, &text, what);
    let account = w.people[p].host.accounts[0].account.clone();
    let m = subject.digest(branch, &nu, &cell.fact.rk, &text);
    let a = Attest { r: Ref::of(&account.za), branch, subject: subject.clone(), nu, rk: cell.fact.rk, text, opening };
    let signed = vec![(0, one(w.people[p].device.attest(&a, &mut |_| true))?)];
    let pol = account.policy.pol;
    let masked = Masked { class: 0, quorums: vec![Quorum { policy: account.policy, signed }], cells: vec![CellOpening { cell: 0, pol: [pol; 2], mask: cell.rk_mask, pad: [0; 15] }] };
    let authority = w.prover().authority(&Subject { m: [m; 3], rk: vec![cell.fact.rk], ..Default::default() }, &[masked], Kind::Authority, &Z)?;
    Ok(Disclosure { fact: cell.fact, value: w.prover().value(&cell, &Z)?, authority })
}

/// A host restored from the seed finds the same notes, in every version and index that it scans.
pub fn restore<K: Kem>(s: &Setup) -> String {
    let mut w = World::<K>::new(s, 10);
    let a = w.person();
    let second = w.single(a, 1, 3);
    w.fund(a, 0, &[K1]);
    w.fund(a, second, &[K1]);
    w.ripen();
    let p = w.payment(a, second, K1 / 2);
    let x = w.pay(a, &request(&[0], vec![p]), &[a]).unwrap();
    w.mine(&[(&x, 0)]).unwrap();
    let before = [w.balance(a, 0), w.balance(a, second)];
    w.people[a].host = Host::new(&w.rules, 0, [3; 4]);
    for ver in [1, 2] { for i in 0..8 { w.single(a, ver, i); } }
    assert_eq!([w.balance(a, 0), w.balance(a, 3)], before);
    assert_eq!((0..16).map(|i| w.balance(a, i)).sum::<u64>(), w.chain.pool);
    "16 accounts scanned: same balances".into()
}

/// A new branch with a deeper tree, another fee unit and another payable version; old notes stay spendable.
pub fn upgrade<K: Kem>(s: &Setup, later: &Setup) -> String {
    let start = GENESIS + 128;
    let second = Branch { id: BRANCH + 1, start, be: 2 * FEE_UNIT, payable: vec![2], ..later.branch::<K>() };
    let mut w = World::<K>::with(s, s.rules(vec![s.branch::<K>(), second]), 11);
    let a = w.person();
    let new = w.single(a, 2, 0);
    w.fund(a, 0, &[2 * K1]);
    w.ripen();
    let r = request(&[0], vec![w.payment(MINER, 0, K1 - fee(2 + s.wa))]);
    let x = w.pay(a, &r, &[a]).unwrap();
    w.mine(&[(&x, stamp(s))]).unwrap();
    w.wait_until(start - 14);
    let r = request(&[0], vec![w.payment(a, new, K1 / 2)]);
    assert_eq!(w.approve(a, &r, &[a]).err(), Some("build.branch"));
    w.wait_until(start + 10);
    w.setup = later.clone();
    let old = request(&[0], vec![w.payment(MINER, 0, 1)]);
    assert_eq!(w.approve(a, &old, &[a]).err(), Some("address.version"));
    let x = w.pay(a, &r, &[a]).unwrap();
    w.mine(&[(&x, stamp(later))]).unwrap();
    assert_eq!((w.balance(a, 0), w.balance(a, new)), (K1 / 2 - 2 * fee(2 + later.wa), K1 / 2));
    format!("depth {} to {}, form {:?} to {:?}: mined", s.d, later.d, s.form, later.form)
}

/// A pruned node that has followed this chain from its start, with a holder's witnesses.
pub fn pruned(c: &Chain) -> Chain {
    let (mut holder, mut node) = (Chain::new(c.rules.clone()), Chain::new(c.rules.clone()));
    holder.cache_passes();
    for h in GENESIS..=c.tip() {
        let b = &c.stored(h).unwrap().block;
        node.apply_with(b, Some(&holder.witness(b))).unwrap();
        holder.apply(b).unwrap();
    }
    assert!(node.filed.is_empty() && node.hash(c.tip()) == c.hash(c.tip()));
    node
}

/// Every flow that the design has.
pub fn all<K: Kem>(s: &Setup, say: &mut dyn FnMut(&str, String)) {
    say("payment", payment::<K>(s));
    let top = if s.design.flat() { s.r.min(15) } else { 15 };
    for (t, n, k) in [(2, 3, 0), (top, 15, 0), (2, 3, 1), (2, 2, 2)] { say("quorum", quorum::<K>(s, t, n, k)); }
    say("wide", wide::<K>(s, if s.design.flat() { s.r.min(4) } else { 4 }, 2));
    say("wide", wide::<K>(s, 1, 32));
    if s.design.flat() && s.r <= 4 { say("fitting", fitting::<K>(s)); }
    say("bump", bump::<K>(s));
    say("transparent", transparent::<K>(s));
    if !s.design.flat() { for np in [2, 3, 16] { say("joint", joint::<K>(s, np)); } }
    say("reorganization", reorganization::<K>(s));
    if s.form != Form::Bare { say("mixed", mixed::<K>(s)); }
    say("disclosure", disclosure::<K>(s));
    say("restore", restore::<K>(s));
}
