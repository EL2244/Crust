//! A malicious host against the device. An attack wins if the device signs or releases.
use super::*;
use crate::{device::*, notes::*, request::{self, *}};

/// Recomputes every field of the own cells from the openings, as the device will.
fn refit<K: Kem>(x: &Fx<K>, s: &mut Session) {
    let (su, host) = (x.su(), &x.w.people[x.v].host);
    let fvk = |r: u8| host.accounts.iter().find(|a| Ref::of(&a.account.za) == s.plan.approve.refs[r as usize]).map(|a| a.account.fvk.clone());
    let keys: Vec<_> = (0..s.plan.approve.refs.len() as u8).map(fvk).collect();
    let (home, g) = (keys[s.plan.approve.home as usize].clone().unwrap(), s.plan.approve.gates.map(|g| cv(su, g.0, &g.1)));
    for (i, p) in s.plan.approve.cells.iter_mut().enumerate() {
        let Part::Whole { cell, spend, create } = p else { continue };
        if i == 0 { cell.lk = gates(&g[0], &g[1]); }
        for j in 0..2 {
            let (o, f) = (&spend[j], keys[spend[j].r as usize].as_ref().unwrap());
            let note = Note { v: o.v, rho: o.rho, rcm: o.rcm, pk: address_key(su, &f.ow, &o.bl) };
            cell.nf[j] = nullifier(su, &f.nk, &o.rcm, &o.bl, &leaf(&note.cm(su), &o.meta));
            let ad = action_label(&cell.nf[j], &cell.rk, j);
            match &create[j] {
                Create::Own { v } => { let k = own_keys(su, &home, &ad); let y = make(su, &k.0, &k.2, *v, &cell.nf[j]); (cell.cm[j], cell.hdr[j]) = (y.1, y.2) }
                Create::Pay { to, v, fs, text } => {
                    let y = pay::<K>(su, &f.ovk, to, *v, &ad, &cell.nf[j], fs, text);
                    (cell.cm[j], cell.hdr[j], cell.ct, cell.out, cell.mem) = (y.cm, y.hdr, y.ct, y.out, y.mem);
                }
            }
        }
    }
}
fn change(s: &mut Session) -> &mut u64 { match &mut whole(s, 0).2[0] { Create::Own { v } | Create::Pay { v, .. } => v } }
fn payee(s: &mut Session) -> &mut Address { match &mut whole(s, 0).2[1] { Create::Pay { to, .. } => to, _ => panic!() } }
/// The action of cell 0 that spends a note.
fn real(s: &mut Session) -> usize { (whole(s, 0).1[0].meta.amt == 0) as usize }
type Edit<K> = fn(&mut Fx<K>, &mut Session);
/// The victim's payment of K1 / 2: openings edited, fields refitted, then fields edited.
fn asked<K: Kem + 'static>(name: E, checks: &[E], before: Edit<K>, after: Edit<K>) -> Attack<K> {
    attack(name, checks, move |x| {
        let r = x.request(0, &[K1 / 2]);
        let mut s = x.build(x.v, &r);
        before(x, &mut s);
        refit(x, &mut s);
        after(x, &mut s);
        x.press(x.v, &mut s)
    })
}
fn opened<K: Kem + 'static>(name: E, checks: &[E], e: Edit<K>) -> Attack<K> { asked(name, checks, e, |_, _| ()) }
fn field<K: Kem + 'static>(name: E, checks: &[E], e: Edit<K>) -> Attack<K> { asked(name, checks, |_, _| (), e) }
/// The victim shields its coin; the request is edited.
fn shielding<K: Kem + 'static>(name: E, checks: &[E], e: Edit<K>) -> Attack<K> {
    attack(name, checks, move |x| {
        let r = Request { accounts: vec![0], coins: vec![x.coin_v], ..Default::default() };
        let mut s = x.build(x.v, &r);
        e(x, &mut s);
        refit(x, &mut s);
        x.press(x.v, &mut s)
    })
}
/// A payment from n single accounts of the victim, one note each; the last has the given index and version.
fn several<K: Kem>(x: &mut Fx<K>, n: usize, ver: u8, idx: u64) -> Session {
    let mut accounts = vec![];
    for i in 1..=n {
        let a = without(&[], || if i == n { x.w.single(x.v, ver, idx) } else { x.w.single(x.v, 1, i as u64) });
        x.w.fund(x.v, a, &[K1]);
        accounts.push(a);
    }
    x.w.ripen();
    let r = Request { accounts, ..x.request(0, &[n as u64 * K1 - K1 / 2]) };
    base::without(&["build.signatures"], || { x.w.sync(x.v); x.w.people[x.v].host.build(&x.w.chain, &r, None).unwrap() })
}
/// SHOW on an edited description of the shared account.
fn described<K: Kem + 'static>(name: E, checks: &[E], e: fn(&mut Fx<K>, &mut Za)) -> Attack<K> {
    attack(name, checks, move |x| { let mut z = x.q.clone(); e(x, &mut z); one(x.w.people[x.v].device.show(&Ref::of(&z), &mut |_| true)) })
}
fn enrolling<K: Kem + 'static>(name: E, checks: &[E], pe: (u8, u64, usize), nonces: fn(Dg) -> Vec<Dg>, keys: fn((Dg, Dg)) -> Vec<(Dg, Dg)>) -> Attack<K> {
    attack(name, checks, move |x| {
        let d = &mut x.w.people[x.v].device;
        let s = one(d.enrol(&Enrolment { ver: 1, kmax: pe.0, t: pe.1, n: pe.2, text: "".into() }, &Z, &mut |_| true))?;
        let n = nonces(s.nonce);
        let (s, own) = one(d.enrol_keys(s, &n))?;
        one(d.enrol_view(s, &keys(own), &mut |_| true)).map(|_| ())
    })
}
fn others(n: u64) -> Vec<(Dg, Dg)> { (1..=n).map(|i| ([0, 0, 0, i << 56], [i; 4])).collect() }
fn with(own: (Dg, Dg), n: u64) -> Vec<(Dg, Dg)> { [others(n), vec![own]].concat() }
fn attesting<K: Kem + 'static>(name: E, checks: &[E], e: fn(&mut Fx<K>, &mut Attest)) -> Attack<K> {
    attack(name, checks, move |x| {
        let t = x.honest(x.v, K1 / 2);
        let host = &x.w.people[x.v].host;
        let (cell, n) = (&t.tx.cells[0], &host.view.notes[0]);
        let a = (cell.nf[1] == n.nf) as usize;
        let subject = request::Subject::Payer { txid: t.tx.txid(), a: a as u64, nf: n.nf, cm: cell.cm[a], cell: cell.digests() };
        let spend = Spend { r: 0, v: n.note.v, rho: n.note.rho, rcm: n.note.rcm, bl: n.bl, meta: n.meta };
        let mut q = Attest { r: Ref::of(&host.accounts[0].account.za), branch: BRANCH, subject, nu: Z, rk: Z, text: vec![], opening: AttestOpening::Payer(spend, cell.clone()) };
        e(x, &mut q);
        one(x.w.people[x.v].device.attest(&q, &mut |_| true)).map(|_| ())
    })
}

pub fn list<K: Kem + 'static>(s: &Setup) -> Vec<Attack<K>> { [approve(s), accounts(s)].into_iter().flatten().collect() }

fn accounts<K: Kem + 'static>(s: &Setup) -> Vec<Attack<K>> {
    let two = |n| vec![n, [1; 4]];
    let mut v = vec![
        described("a description without the device's keys", &["ref.member"], |x, z| { let i = x.seat(x.v); z.members[i].uw = [1; 4] }),
        described("a description with another view share", &["ref.view"], |x, z| { let i = x.seat(x.v); z.members[i].vb = [1; 4] }),
        described("a repeated view share", &["za.distinct.vb"], |x, z| { let (i, j) = (x.seat(x.a), x.seat(x.m)); z.members[i].vb = z.members[j].vb }),
        described("another network", &["za.net", "ref.member"], |_, z| z.path.net ^= 1),
        described("an unknown key version", &["za.version", "ref.member"], |_, z| z.path.ver = 9),
        described("a shared account at a small index", &["za.index", "ref.member"], |_, z| z.path.idx = [3, 0, 0, 0]),
        attack("a single account at a large index", &["za.index"], |x| one(x.w.people[x.v].device.show(&Ref::Single(KeyPath::single(1, 64)), &mut |_| true)).map(|_| ())),
        attack("a single account with two members", &["za.single", "ref.view"][..1 + s.design.flat() as usize], |x| {
            let mut z = x.w.people[x.v].host.accounts[0].account.za.clone();
            z.members.insert(0, Member { kd: Z, uw: [1; 4], vb: [2; 4] });
            one(x.w.people[x.v].device.show(&Ref::Shared(z), &mut |_| true)).map(|_| ())
        }),
        enrolling("threshold zero", &["za.t.least"], (0, 0, 2), two, |k| with(k, 1)),
        enrolling("a threshold above the members", &["za.t.most"], (0, 3, 2), two, |k| with(k, 1)),
        enrolling("sixteen members", &["za.n"], (0, 1, 16), |n| [vec![n], (1..16).map(|i| [i; 4]).collect()].concat(), |k| with(k, 15)),
        enrolling("a shared account of one", &["za.shared.n"], (0, 1, 1), |n| vec![n], |k| vec![k]),
        enrolling("class 3", &["za.kmax"], (3, 2, 2), two, |k| with(k, 1)),
        enrolling("class 255", &["za.kmax"], (255, 2, 2), two, |k| with(k, 1)),
        enrolling("a slow account without a majority", &["za.majority"], (1, 1, 2), two, |k| with(k, 1)),
        enrolling("too few nonces", &["enrol.count"], (0, 1, 2), |n| vec![n], |k| with(k, 1)),
        enrolling("a repeated nonce", &["enrol.distinct"], (0, 1, 2), |n| vec![n, n], |k| with(k, 1)),
        enrolling("an index without the device's nonce", &["enrol.own"], (0, 1, 2), |_| vec![[1; 4], [2; 4]], |k| with(k, 1)),
        enrolling("members out of order", &["za.order"], (0, 1, 2), two, |k| vec![k, others(1)[0]]),
        enrolling("one key in two seats", &["za.distinct"], (0, 2, 2), two, |k| vec![k, k]),
        enrolling("a longer list than shown", &["list.length"], (0, 1, 2), two, |k| with(k, 2)),
        enrolling("a list without the device", &["list.member"], (0, 1, 2), two, |_| others(2)),
        attack("a rebuild at a single account's index", &["rebuild.index"], |x| {
            let pe = Enrolment { ver: 1, kmax: 0, t: 1, n: 2, text: "".into() };
            one(x.w.people[x.v].device.rebuild(&pe, Z, None, &mut |_| true)).map(|_| ())
        }),
        attack("an address under another KEM's branch", &["show.kem"], |x| {
            let d = &mut x.w.people[x.v].device;
            let mut b = d.table.rules.branches.clone();
            b[0].dk[0] ^= 1;
            d.table.rules = x.w.setup.rules(b).into();
            one(d.show_address(&Ref::Single(KeyPath::single(1, 0)), BRANCH, None, &mut |_| true)).map(|_| ())
        }),
        attesting("an attestation for another's nullifier", &["attest.nullifier"], |_, q| if let AttestOpening::Payer(s, _) = &mut q.opening { s.v = 1 }),
        attesting("an attestation shown with another cell", &["attest.cell"], |_, q| if let AttestOpening::Payer(_, c) = &mut q.opening { c.out[0] ^= 1 }),
        attesting("an attestation for another's address", &["attest.address"], |_, q| (q.subject, q.opening) = (request::Subject::Addr([1; 4]), AttestOpening::Addr([0; 16]))),
        attesting("an attestation on an unknown branch", &["attest.branch", "A1.entry"], |_, q| q.branch = 1),
        attack("a test of a fingerprint with no press", &["A6.failed"], |x| {
            let q = Attest { r: Ref::Single(KeyPath::single(1, 0)), branch: BRANCH, subject: request::Subject::Addr(Z), nu: Z, rk: Z, text: vec![],
                opening: AttestOpening::Addr([0; 16]) };
            let mut pressed = false;
            let r = x.w.people[x.v].device.attest(&q, &mut |_| { pressed = true; true });
            wins(r.is_err() && !pressed)
        }),
        attack("an address of a version with no entry", &["show.struck"], |x| {
            let d = &mut x.w.people[x.v].device;
            d.table.entries.clear();
            one(d.show_address(&Ref::Single(KeyPath::single(1, 0)), BRANCH, None, &mut |_| true)).map(|_| ())
        }),
    ];
    if s.design.flat() { v.push(enrolling("a threshold above the version's", &["za.rv"], (0, 15, 15), |n| [vec![n], (1..15).map(|i| [i; 4]).collect()].concat(), |k| with(k, 14))); }
    if s.design != Design::Standard {
        v.push(attack("an address of a struck version", &["show.struck"], |x| {
            let d = &mut x.w.people[x.v].device;
            d.table.struck.push(1);
            one(d.show_address(&Ref::Single(KeyPath::single(1, 0)), BRANCH, None, &mut |_| true)).map(|_| ())
        }));
    }
    v
}
include!("approve.rs");
