//! Histories in which a host's rule is all that stops a loss, a second payment or a link.
use super::*;
use crate::{link, request::Create};

fn w2<K: Kem>(x: &mut Fx<K>, p: usize, s: &Session) -> R<Dg> {
    x.w.sync(p);
    one(x.w.people[p].host.before_signing(&x.w.chain, &s.plan, s.redo, s.unattended, &mut |_| true))
}
/// The attacker builds a plan on the shared account and edits it; the victim's host is asked to pass it.
fn plan<K: Kem + 'static>(name: E, checks: &[E], c: usize, e: fn(&mut Fx<K>, &mut Session)) -> Attack<K> {
    attack(name, checks, move |x| {
        let r = x.request(Q, &vec![5; c]);
        let mut s = x.build(x.a, &r);
        e(x, &mut s);
        w2(x, x.v, &s).map(|_| ())
    })
}
/// The victim approves a payment; sent says whether it was released.
fn first<K: Kem>(x: &mut Fx<K>, sent: bool) -> (Session, Request) {
    let r = x.request(0, &[K1 / 2]);
    let s = without(&[], || x.w.approve(x.v, &r, &[x.v]).unwrap());
    if sent { without(&[], || x.w.release(x.v, &s).unwrap()); }
    let again = Request { redo: Some(s.id), ..r };
    (s, again)
}
/// The bundle that whoever holds the session can make.
fn held<K: Kem>(x: &mut Fx<K>, s: &Session) -> R<Bundle> {
    let p = x.w.prover();
    let mut objects = Host::<K>::values(&x.w.chain, &*p, s)?;
    objects.push(x.w.people[x.v].host.authorize(&x.w.chain, &*p, s, Kind::Authority)?);
    Ok(Bundle { tx: s.transaction(), objects })
}
fn releasing<K: Kem + 'static>(name: E, checks: &[E], e: fn(&mut Fx<K>, &mut Session)) -> Attack<K> {
    attack(name, checks, move |x| {
        let mut s = first(x, false).0;
        e(x, &mut s);
        one(x.w.people[x.v].host.may_send(&x.w.chain, &s))
    })
}
/// The victim is the second party of a joint transaction, and the drafts are edited.
fn drafts<K: Kem + 'static>(name: E, checks: &[E], e: fn(&mut Vec<Draft>)) -> Attack<K> {
    attack(name, checks, move |x| {
        let expiry = (default_height(x.w.chain.tip()) + 16 + WINDOW as u64) as u32;
        let a = Agreed { x: X { expiry, ..Default::default() }, prev: vec![], e: 0, cells: vec![1, 1, 1], nonces: vec![Z; 3] };
        let r = [x.request(0, &[5]), x.request(0, &[5]), x.request(Q, &[5])];
        let mut s: Vec<Session> = [x.a, x.v, x.a].iter().enumerate().map(|(i, p)| x.w.people[*p].host.build(&x.w.chain, &r[i], Some((&a, i))).unwrap()).collect();
        let mut d = s.iter().map(|s| s.draft()).collect();
        e(&mut d);
        one(s[1].complete(&x.w.rules, &a, 1, &d))
    })
}

fn agreeing<K: Kem + 'static>(name: E, checks: &[E], e: fn(&mut Agreed)) -> Attack<K> {
    attack(name, checks, move |x| {
        let expiry = (default_height(x.w.chain.tip()) + 16 + WINDOW as u64) as u32;
        let mut a = Agreed { x: X { expiry, ..Default::default() }, prev: vec![], e: 0, cells: vec![1, 1], nonces: vec![] };
        e(&mut a);
        one(x.w.people[x.v].host.agree(&x.w.chain, &[0], &a, 1)).map(|_| ())
    })
}
/// A plan whose cells give up one unit of weight less than its fee.
fn unbalance<K: Kem>(x: &mut Fx<K>, s: &mut Session) {
    let a = &mut s.plan.approve;
    a.x.outs.push(XOut { amount: 0, ..Default::default() });
    a.named += 1;
    a.gates = Default::default();
    let g = cv(x.su(), 0, &[0; 12]);
    whole(s, 0).0.lk = gates(&g, &g);
}
/// The attacker proposes a joint transaction, and its handover is edited.
fn handover<K: Kem + 'static>(name: E, checks: &[E], e: fn(&mut Fx<K>, &mut Bundle, &mut Session)) -> Attack<K> {
    attack(name, checks, move |x| {
        let mut parties = [x.a, x.v].map(|p| (p, x.request(0, &[5]), 1, vec![p]));
        parties[0].1.coins.push(x.coin_a);
        let (mut b, mut s) = without(&[], || x.w.joint(&parties, 0).unwrap());
        e(x, &mut b, &mut s[1]);
        one(accept_proposer(&x.w.chain, &s[1], &b.tx.cells[..b.tx.c() - 1], &b.tx.xauth, &b.objects))
    })
}

pub fn list<K: Kem + 'static>(s: &Setup) -> Vec<Attack<K>> {
    let mut v = vec![
        plan("a policy commitment that does not open", &["W2.rk"], 1, |_, s| s.plan.rk_seeds[0] = Z),
        plan("a link that does not open", &["W2.link"], 2, |_, s| s.plan.lk_seeds[1] = Z),
        plan("cells that do not balance", &["W2.link.end"], 1, unbalance),
        plan("cells that do not balance, with a link after the last", &["W2.link.end"], 1, |x, s| {
            unbalance(x, s);
            s.plan.next = Some((cv(x.su(), value::OFFSET - FEE_UNIT, &x.su().ex("lk", &Z).s), Z));
        }),
        attack("a retry while a shielding is in the mempool", &["W3.coins"], |x| {
            let r = Request { accounts: vec![0], coins: vec![x.coin_v], ..Default::default() };
            let s = without(&[], || x.w.approve(x.v, &r, &[x.v]).unwrap());
            x.w.people[x.v].host.saw(&x.w.chain, &s.transaction());
            one(x.w.approve(x.v, &Request { redo: Some(s.id), ..r }, &[x.v])).map(|_| ())
        }),
        attack("a reply to another request is filed", &["session.msg"], |x| {
            let r = x.request(Q, &[5]);
            let (mut s, other) = (x.build(x.v, &r), x.build(x.a, &r));
            s.file(x.seat(x.a), one(x.w.people[x.a].device.approve(&other.plan.approve.encode(x.w.rules.design), &mut |_| true))?);
            wins(!s.signed[0].is_empty())
        }),
        plan("an expired plan", &["W2.expired"], 1, |x, s| x.w.wait_until(s.plan.approve.x.expiry as u64)),
        plan("a pinned block of another chain", &["W2.pinned"], 1, |_, s| s.plan.approve.block = Z),
        plan("a plan on a spent note", &["W2.free"], 1, |x, _| {
            let r = x.request(Q, &[6]);
            let t = without(&[], || x.w.pay(x.m, &r, &[x.m, x.a]).unwrap());
            x.w.mine(&[(&t, 0)]).unwrap();
        }),
        plan("a redo of nothing", &["W2.redo"], 1, |_, s| s.redo = Some([1; 4])),
        attack("a plan with no input of value", &["W2.nonempty"], |x| {
            let r = x.request(0, &[]);
            let mut s = x.build(x.v, &r);
            let (su, f) = (x.su(), x.w.people[x.v].host.accounts[0].account.fvk.clone());
            s.plan.approve.gates = Default::default();
            let (cell, spend, create) = whole(&mut s, 0);
            cell.lk = gates(&cv(su, 0, &[0; 12]), &cv(su, 0, &[0; 12]));
            for j in 0..2 {
                let (n, bl) = crate::notes::dummy(su, &f, &cell.rk, j);
                spend[j] = crate::request::Spend { rho: n.rho, rcm: n.rcm, bl, ..Default::default() };
                cell.nf[j] = nullifier(su, &f.nk, &n.rcm, &bl, &leaf(&n.cm(su), &Meta::output(0)));
                let k = crate::notes::own_keys(su, &f, &crate::notes::action_label(&cell.nf[j], &cell.rk, j));
                let y = crate::notes::make(su, &k.0, &k.2, 0, &cell.nf[j]);
                (cell.cm[j], cell.hdr[j], create[j]) = (y.1, y.2, Create::Own { v: 0 });
            }
            let off: Vec<E> = base::seen().into_iter().filter(|n| !base::on(n)).chain(["W2.link.end"]).collect();
            without(&off, || w2(x, x.v, &s)).map(|_| ())
        }),
        attack("two requests on one note", &["W.lock"], |x| {
            let (s, r) = first(x, false);
            let t = one(x.w.approve(x.v, &Request { redo: None, ..r }, &[x.v]))?;
            wins(t.plan.inputs() == s.plan.inputs())
        }),
        attack("a retry on other notes pays twice", &["W1.named", "W2.live"], |x| {
            x.w.fund(x.v, 0, &[2 * K1]);
            x.w.ripen();
            let r = x.request(0, &[K1 + K1 / 2]);
            let s = without(&[], || x.w.approve(x.v, &r, &[x.v]).unwrap());
            let r = Request { redo: Some(s.id), ..x.request(0, &[K1 / 2]) };
            let t = x.w.pay(x.v, &r, &[x.v])?;
            let u = held(x, &s)?;
            x.w.mine(&[(&t, 0), (&u, 0)])
        }),
        attack("a retry of a mined payment", &["W2.mined"], |x| {
            let (s, r) = first(x, true);
            let t = held(x, &s)?;
            x.w.mine(&[(&t, 0)])?;
            x.w.empty(50);
            let t = x.w.pay(x.v, &r, &[x.v])?;
            x.w.mine(&[(&t, 0)])
        }),
        attack("a retry by a host that has not read far enough", &["W2.read"], |x| {
            let (s, r) = first(x, false);
            x.w.wait_until(s.plan.approve.x.expiry as u64 + 50);
            x.w.people[x.v].host.view = crate::scan::View::new(x.w.chain.tip());
            x.w.fund(x.v, 0, &[K1]);
            x.w.ripen();
            one(x.w.approve(x.v, &r, &[x.v])).map(|_| ())
        }),
        attack("a retry while the first try is out", &["W2.sent"], |x| { let r = first(x, true).1; one(x.w.approve(x.v, &r, &[x.v])).map(|_| ()) }),
        attack("a cancel that cancels nothing", &["W1.named", "W2.cancel"], |x| {
            x.w.fund(x.v, 0, &[2 * K1]);
            x.w.ripen();
            let r = x.request(0, &[K1 + K1 / 2]);
            let s = without(&[], || x.w.approve(x.v, &r, &[x.v]).unwrap());
            let r = Request { redo: Some(s.id), ..x.request(0, &[]) };
            let c = one(x.w.approve(x.v, &r, &[x.v]))?;
            wins(c.plan.inputs() != s.plan.inputs())
        }),
        attack("one txid under two ids", &["W2.same.id", "W2.free"], |x| {
            let mut s = first(x, false).0;
            let other = without(&[], || { let r = x.request(0, &[5]); x.w.approve(x.v, &r, &[x.v]).unwrap() });
            s.redo = Some(other.id);
            let off: Vec<E> = base::seen().into_iter().filter(|n| !base::on(n)).chain(["W2.live"]).collect();
            without(&off, || w2(x, x.v, &s)).map(|_| ())
        }),
        attack("an unattended retry beside an unknown spend of the notes", &["W2.show"], |x| {
            let r = first(x, false).1;
            let mut f = x.forge(x.v, &Request { redo: None, ..r.clone() });
            x.mine(&mut f)?;
            x.w.empty(50);
            one(x.w.approve(x.v, &Request { unattended: true, ..r }, &[x.v])).map(|_| ())
        }),
        releasing("a release with no entry", &["release.logged"], |x, _| x.w.people[x.v].host.log.0.clear()),
        releasing("a release of a session that a retry replaced", &["release.superseded"], |x, s| {
            let r = Request { redo: Some(s.id), ..x.request(0, &[7]) };
            without(&[], || x.w.approve(x.v, &r, &[x.v]).unwrap());
        }),
        releasing("a release in the last blocks", &["release.late"], |x, s| x.w.wait_until(s.plan.approve.x.expiry as u64 - 3)),
        releasing("a late unattended release", &["release.unattended"], |x, s| { s.unattended = true; x.w.wait_until(s.plan.height() + 19) }),
        releasing("a release beside a rival that was sent", &["release.rival"], |x, _| {
            let r = x.request(0, &[7]);
            let f = x.forge(x.v, &r);
            x.w.people[x.v].host.saw(&x.w.chain, &f.tx);
        }),
        attack("a post-dated payment sent early", &["release.early"], |x| {
            let r = Request { height: Some(default_height(x.w.chain.tip()) + 16), ..x.request(0, &[5]) };
            let s = one(x.w.approve(x.v, &r, &[x.v]))?;
            one(x.w.people[x.v].host.may_send(&x.w.chain, &s))
        }),
        attack("a payment built just before a new branch", &["build.branch"], |x| {
            let s = x.w.setup.clone();
            let b = vec![s.branch::<K>(), Branch { id: BRANCH + 1, start: GENESIS + 64, ..s.branch::<K>() }];
            *x = Fx::on(World::with(&s, s.rules(b), 6));
            x.w.wait_until(GENESIS + 60);
            let r = x.request(0, &[5]);
            one(x.w.approve(x.v, &r, &[x.v])).map(|_| ())
        }),
    ];
    if s.design.flat() {
        v.push(attack("an edited message on a link", &["link.tag"], |x| {
            let o = link::open(&mut x.w.people[x.v].host, Q);
            let (theirs, nonce, ct) = link::answer(&mut x.w.people[x.m].host, Q, &o.nonce, &o.ek, [1, 0]).unwrap();
            let ours = link::finish(&x.w.people[x.v].host, Q, o, &nonce, &ct, [0, 1]);
            let mut c = ours.send(b"a plan");
            assert_eq!(theirs.receive(&c).unwrap(), b"a plan");
            c[16] ^= 1;
            wins(theirs.receive(&c).is_some())
        }));
        v.push(attack("inputs that need more signatures than the proof checks", &["build.signatures"], |x| {
            let accounts: Vec<usize> = (1..=x.w.setup.r as u64 + 1).map(|i| x.w.single(x.v, 1, i)).collect();
            for a in &accounts { x.w.fund(x.v, *a, &[K1]); }
            x.w.ripen();
            x.w.sync(x.v);
            let r = Request { accounts: accounts.clone(), ..x.request(0, &[accounts.len() as u64 * K1 - K1 / 2]) };
            one(x.w.people[x.v].host.build(&x.w.chain, &r, None)).map(|_| ())
        }));
    } else {
        v.push(drafts("a draft with another layout", &["joint.layout"], |d| { let c = d[2].cells[0]; d[2].cells.push(c) }));
        v.push(drafts("a border link that hides another sum", &["joint.border"], |d| d[2].link.1 = Z));
        v.push(handover("other cells than the proposer drafted", &["joint.cells"], |_, b, _| b.tx.cells[0].mem[0] ^= 1));
        v.push(handover("a proposer that hands over nothing", &["joint.count"], |_, b, _| { b.tx.cells.remove(0); }));
        v.push(handover("a proposer that drafted another policy commitment", &["joint.rk"], |_, _, s| s.rk[0] = Z));
        v.push(handover("a proposer that keeps its transparent signature", &["joint.transparent"], |_, b, _| b.tx.xauth[0].1 = Z));
        v.push(agreeing("seventeen parties", &["agree.layout"], |a| a.cells = vec![1; 17]));
        v.push(agreeing("a joint transaction dated later", &["agree.height"], |a| a.x.expiry += 16));
        v.push(handover("a proposer whose note is spent", &["joint.unspent"], |x, b, _| x.w.mine(&[(b, 0)]).unwrap()));
        v.push(handover("a proposer's false value proof", &["joint.value"], |_, b, _| b.objects.swap(0, 1)));
        v.push(attack("a co-signer shown a false next link", &["W2.link.next"], |x| {
            let expiry = (default_height(x.w.chain.tip()) + 16 + WINDOW as u64) as u32;
            let a = Agreed { x: X { expiry, ..Default::default() }, prev: vec![], e: 0, cells: vec![1, 1], nonces: vec![Z; 2] };
            let r = x.request(Q, &[5]);
            let mut s = one(x.w.people[x.a].host.build(&x.w.chain, &r, Some((&a, 0))))?;
            s.plan.next = Some((Z, Z));
            w2(x, x.v, &s).map(|_| ())
        }));
        v.push(attack("a joiner hands out a false authority proof", &["joint.authority"], |x| {
            let t = x.honest(x.a, 5);
            one(x.w.accept_joined(&Subject { m: [Z; 3], rk: t.tx.rks(), ..Default::default() }, &t.objects[1]))
        }));
    }
    v
}
