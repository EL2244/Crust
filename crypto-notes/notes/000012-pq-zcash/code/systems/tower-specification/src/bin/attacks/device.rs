//! Traces against the device, quorums, the wallet's Accept and the transparent pool.
use crate::kit::*;
use crate::{tr, Attack, Trace};
use ledger::bundle::*;
use ledger::checks::*;
use ledger::device::*;
use ledger::history::Row;
use ledger::net::Net;
use ledger::pool::*;
use ledger::signer::{Key, Scheme};
use ledger::statement::check_quorum;
use ledger::wallet::{accept, Note};
use ledger::word::*;

fn o() -> Opt {
    Opt::default()
}

fn at(f: impl Fn(&Ch, &[Nt]) -> Outcome + 'static) -> Attack {
    Box::new(f)
}

/// The victim's device approves these ranges of a bundle in turn, and the bundle is filed.
fn pressed(groups: fn(&[Nt]) -> Vec<Ce>, q: Opt, ranges: &'static [(usize, usize)]) -> Attack {
    at(move |c, n| {
        let t = c.mk(3, &groups(n), &q);
        let mut c = c.clone();
        for r in ranges {
            c = c.press(&t, r.0, r.1)?;
        }
        c.fin(t)
    })
}

/// t of the keys 10, 20 and 600, where the thief signs only for 600 and above.
fn quorum(t: u64, rows: impl Fn(&Net, &Quorum) -> Vec<Row> + 'static) -> Attack {
    at(move |c, _| {
        let p = Quorum { t, members: vec![(num(10), num(1)), (num(20), num(2)), (num(600), num(3))], hv: num(5) };
        let r = rows(&c.net, &p);
        named(check_quorum(&c.net, p.avk(&c.net), &r))?;
        if r[1..].iter().all(|k| k.ws[0][0] >= 600) { Ok(()) } else { Err("sSig".into()) }
    })
}

/// The roster of these seeds under label 7. Seed 1 is the victim's device.
fn roster(net: &Net, t: u64, seeds: &[u64]) -> Roster {
    let mut l: Vec<(u64, (W, W))> = seeds.iter().map(|s| (*s, Device::new(net, &num(*s)).export_pair(num(7)))).collect();
    l.sort_by(|a, b| cmp(&a.1 .0, &b.1 .0));
    let mut r = Roster { label: num(7), lz: num(4), t, members: l.iter().map(|y| y.1).collect(), shares: vec![] };
    r.shares = l.iter().map(|y| Device::new(net, &num(y.0)).export_share(&r)).collect();
    r
}

fn seat(c: &Ch, r: &Roster) -> usize {
    r.members.iter().position(|k| *k == c.device(Victim).export_pair(num(7))).unwrap()
}

fn enroll(t: u64, seeds: &'static [u64], opens: bool, f: impl Fn(usize, &mut Roster) + 'static) -> Attack {
    at(move |c, _| {
        let mut r = roster(&c.net, t, seeds);
        f(seat(c, &r), &mut r);
        named(c.device(Victim).enroll_shared(&r, opens)).map(|_| ())
    })
}

/// The card of the shared account 2 of 3, edited by the host and shown with the true tag.
fn edited_card(f: impl Fn(&mut Card) + 'static) -> Attack {
    at(move |c, _| {
        let (mut card, tag) = named(c.device(Victim).enroll_shared(&roster(&c.net, 2, &[1, 2, 3]), true))?;
        f(&mut card);
        named(c.device(Victim).show_address(&card, tag, 0)).map(|_| ())
    })
}

/// A request with one action and a fee note, for tests in which the descriptors play no part.
fn bare(c: &Ch, spend: bool, head: Head, one_time: Option<W>) -> Request {
    let note = Note { pk: c.pk(Victim), psi: ZERO, rcm: ZERO, v: if spend { 100 } else { 9 } };
    let fee = spend.then_some(FeeNote { pk: num(5), rcm: ZERO, w: 10, feemax: 1 });
    let g = Group { actions: vec![Action { spend, note, theta: ZERO }], betas: vec![ZERO; c.net.p.c], zeta: ZERO, rho: ZERO, sigma: 0, e_max: 0, owed: false, fee };
    Request { head: Head { descriptors: vec![ZERO], branch: 1, ..head }, lo: 0, groups: vec![g], one_time }
}

fn review(c: &Ch, shared: bool, protocol: Protocol, transparent: Option<u64>, q: &Request, x: Option<&Section>) -> Outcome<Screen> {
    let net = c.net.without(&[D_CELL]);
    let device = Device::new(&net, &num(1));
    let (card, tag) = if shared { named(device.enroll_shared(&roster(&net, 2, &[1, 2, 3]), true))? } else { c.owner(Victim).cards[0] };
    named(device.review(protocol, &card, tag, transparent, q, x))
}

fn payout(v: u64) -> Section {
    Section { coins: vec![(num(77), v)], ..Section::default() }
}

/// A withdrawal of 90 under the digest of `signed`, where the device is shown `shown`.
fn withdrawal(signed: Section, id: u64, shown: Option<Section>, shared: bool, n: u64) -> Attack {
    at(move |c, _| {
        let head = Head { n, vbal: 90, id: num(id), transparent: signed.digest(&c.net), ..Head::default() };
        review(c, shared, &empty_protocol(&c.net), None, &bare(c, true, head, None), shown.as_ref()).map(|_| ())
    })
}

/// A deposit into the victim's account, with the transparent key of single account `key`. Is the note shown as kept?
fn kept(shared: bool, key: u64) -> Attack {
    at(move |c, _| {
        let x = Section { inputs: vec![(num(5), 9)], ..Section::default() };
        let head = Head { n: 0, vbal: -9i64 as u64, id: num(5), transparent: x.digest(&c.net), ..Head::default() };
        let keeps = |_: W, _: W, _: &Request| Some(vec![Line { fingerprint: ZERO, text: ZERO, first: false, kept: true }]);
        let mut c = c.clone();
        c.net = c.net.without(&[slot(75)]);
        yes(review(&c, shared, &keeps, Some(key), &bare(&c, false, head, Some(num(600))), Some(&x))?.lines[0].kept)
    })
}

/// The pool holds coin 7 of the victim, who has signed only txid-of-memo-40, coin 8 of the thief, and a counter of 100.
struct Lane {
    net: Net,
    pool: Pool,
    keys: [Key; 2],
}

fn body(memo: u64, x: Option<&Section>, net: &Net, id: u64, vbal: i64) -> Body {
    let transparent = x.map_or(ZERO, |x| x.digest(net));
    Body { head: Head { n: 1, vbal: vbal as u64, id: num(id), transparent, memo: vec![num(memo)], ..Head::default() }, ..Body::default() }
}

impl Lane {
    fn new(net: &Net) -> Lane {
        let keys = [1, 2].map(|s| Scheme::new(&net.chain_id).keygen(&num(s)));
        let mut pool = Pool::new(60);
        pool.coins.extend([(num(7), (keys[0].vk, 50)), (num(8), (keys[1].vk, 50))]);
        pool.counter = 100;
        Lane { net: net.clone(), pool, keys }
    }
    /// Inputs sign `message`, each with its owner's key.
    fn signed(&self, x: &Section, message: W) -> Signed {
        let sign = |y: &(W, u64)| self.keys[(y.0 != num(7)) as usize].sign(&message).unwrap();
        Signed { section: x.clone(), signatures: x.inputs.iter().map(sign).collect() }
    }
    fn run(&self, bodies: Vec<Body>, tied: Vec<Option<Signed>>, free: Vec<Signed>, mints: impl Fn(&mut Vec<Mint>), seal: bool) -> Outcome {
        let anchors = vec![0; bodies.len()];
        let mut b = Block { stamps: vec![Stamp { bodies, anchors, evidence: vec![] }], mints: vec![] };
        let mut x = PoolBlock { tied, free, state_digest: ZERO };
        b.mints = x.mints(&self.net, &b);
        mints(&mut b.mints);
        if seal {
            x.state_digest = named(self.pool.next(&self.net, 3, &x, &b))?.digest(&self.net);
        }
        named(self.pool.apply(&self.net, 3, &x, &b)).map(|_| ())
    }
}

fn s7() -> Section {
    Section { inputs: vec![(num(7), 50)], mints: vec![(num(11), 50)], ..Section::default() }
}

fn lane(f: impl Fn(&Lane, &Net) -> Outcome + 'static) -> Attack {
    at(move |c, _| f(&Lane::new(&c.net), &c.net))
}

/// A bundle with memo word `memo`, digest of `named`, and the section x signed on the txid with memo word 40.
fn tied(memo: u64, named: Option<Section>, id: u64, vbal: i64, x: Option<Section>, mints: fn(&mut Vec<Mint>)) -> Attack {
    lane(move |l, net| {
        let signed_on = body(40, named.as_ref(), net, id, vbal).head.txid(net);
        l.run(vec![body(memo, named.as_ref(), net, id, vbal)], vec![x.as_ref().map(|x| l.signed(x, signed_on))], vec![], mints, true)
    })
}

fn free(x: Section) -> Attack {
    lane(move |l, net| l.run(vec![], vec![], vec![l.signed(&x, x.digest(net))], |_| (), true))
}

pub fn traces() -> Vec<Trace> {
    let theft = Opt { change: Some(Thief), ..o() };
    let deposit = Opt { id: 9, vbal: -100, ..o() };
    let credit = |c: &Ch, x: Nt| named(accept(&c.net, &c.ar, &c.address(Victim), &c.note(&x)));
    vec![
        tr("authority", "above the range", &[S_HI], pressed(|n| vec![Ce(Victim, vec![Sp(n[0], 0), Out(Victim, 100, 11)], 0, 1), Ce(Victim, vec![Sp(n[1], 0)], 0, 1)], theft.clone(), &[(0, 1)])),
        tr("authority", "below the range", &[S_LO], pressed(|n| vec![Ce(Victim, vec![Sp(n[0], 0), Out(Thief, 100, 11)], 1, 2), Ce(Victim, vec![Sp(n[1], 0)], 1, 2)], Opt { w: Some(100), ..o() }, &[(1, 2)])),
        tr("authority", "range not signed", &[I_MSG_RNG], pressed(|n| vec![Ce(Victim, vec![Sp(n[0], 0), Out(Victim, 100, 11)], 0, 1), Ce(Victim, vec![Sp(n[1], 0)], 1, 2)], theft.clone(), &[(0, 1)])),
        tr("authority", "overlapping ranges", &[I_AL_RNG, COUNT], pressed(|n| vec![
            Ce(Victim, vec![Sp(n[0], 0), Out(Victim, 0, 11)], 0, 2), Ce(Victim, vec![Out(Victim, 100, 12), Out(Victim, 0, 13)], 0, 2),
            Ce(Victim, vec![Sp(n[1], 0), Out(Victim, 0, 14)], 1, 3), Ce(Thief, vec![Out(Thief, 90, 15)], 3, 4),
        ], o(), &[(0, 2), (1, 3)])),
        tr("device", "two ranges pay into a hidden one", &[D_NET, COUNT], pressed(|n| vec![
            Ce(Victim, vec![Sp(n[0], 0), Out(Victim, 0, 11)], 0, 1), Ce(Victim, vec![Sp(n[1], 0), Out(Victim, 0, 12)], 1, 2), Ce(Thief, vec![Out(Thief, 100, 13)], 2, 3),
        ], o(), &[(0, 1), (1, 2)])),
        tr("device", "the last range pays into a hidden one", &[D_NET], pressed(|n| vec![Ce(Thief, vec![Out(Thief, 90, 11), Out(Thief, 0, 12)], 0, 1), Ce(Victim, vec![Sp(n[0], 0)], 1, 2)], o(), &[(1, 2)])),
        tr("device", "the plan shown is not on the wire", &[D_CELL], at(|c, n| {
            let f = |v| vec![Ce(Victim, vec![Sp(n[0], 0), Out(Thief, v, 0)], 0, 1)];
            let t = c.mk(3, &f(90), &o());
            c.press_with(&c.request(&f(1), &c.mk(3, &f(1), &o()), &t, 0, 1, Victim, None))?.fin(t)
        })),
        tr("device", "own spend shown as an output", &[I_A_KIND], at(|c, n| {
            let f = |a| vec![Ce(Victim, vec![a, Out(Victim, 0, 11)], 0, 1), Ce(Thief, vec![Out(Thief, 90, 13)], 1, 2)];
            let t = c.mk(3, &f(Sp(n[0], 3)), &o());
            c.press_with(&c.request(&f(Out(Victim, 100, 0)), &t, &t, 0, 1, Victim, None))?.fin(t)
        })),
        tr("device", "deposit leaves to hidden groups", &[D_NET], { let q = deposit.clone(); at(move |c, _| {
            let g = vec![Ce(OneTime, vec![Out(Victim, 0, 11), Out(Victim, 0, 12)], 0, 1), Ce(Thief, vec![Out(Thief, 90, 13)], 1, 2)];
            let t = c.mk(3, &g, &q);
            c.press_with(&c.request(&g, &t, &t, 0, 1, Victim, Some(OneTime)))?.fin(t)
        })}),
        tr("device", "spend under a one-time key", &[D_TMP], { let q = Opt { change: Some(Victim), ..deposit.clone() }; at(move |c, n| {
            let g = vec![Ce(Thief, vec![Sp(n[3], 0), Out(Thief, 150, 12)], 0, 1)];
            let t = c.mk(3, &g, &q);
            c.press_with(&c.request(&g, &t, &t, 0, 1, Victim, Some(Thief)))?.fin(t)
        })}),
        tr("device", "change shown larger", &[I_F_W], at(|c, n| {
            let g = vec![Ce(Thief, vec![Out(Thief, 90, 11), Out(Thief, 0, 12)], 0, 1), Ce(Victim, vec![Sp(n[0], 0)], 1, 2)];
            let t = c.mk(3, &g, &o());
            let shown = t.clone().wit(1, |w| (w.w, w.prev.sigma) = (100, w.prev.sigma.wrapping_add(90)));
            c.press_with(&c.request(&g, &shown, &t, 1, 2, Victim, None))?.fin(t)
        })),
        tr("device", "count of actions hidden", &[I_M_N], at(|c, n| {
            let g = vec![Ce(Thief, vec![Out(Thief, 0, 11), Out(Thief, 0, 12)], 0, 1), Ce(Victim, vec![Sp(n[0], 0)], 1, 2)];
            let t = c.mk(3, &g, &o());
            c.press_with(&c.request(&g, &t, &t.clone().body(|b| b.head.n = 1), 1, 2, Victim, None))?.fin(t)
        })),
        tr("device", "empty range signed", &[D_SOME], at(|c, n| {
            let t = c.mk(3, &[Ce(Victim, vec![Sp(n[0], 0)], 0, 1)], &o());
            c.press(&t, 0, 0).map(|_| ())
        })),
        tr("device", "memo of 2^16 words", &[D_LEN], at(|c, _| review(c, false, &empty_protocol(&c.net), None, &bare(c, false, Head { n: 1, memo: vec![ZERO; 1 << 16], ..Head::default() }, None), None).map(|_| ()))),
        tr("device", "memo that the protocol refuses", &[D_VIRT], at(|c, _| review(c, false, &|_, _, _| None, None, &bare(c, false, Head { n: 1, ..Head::default() }, None), None).map(|_| ()))),
        tr("device", "output with no line", &[slot(71)], at(|c, _| review(c, false, &|_, _, _| Some(vec![]), None, &bare(c, false, Head { n: 1, ..Head::default() }, None), None).map(|_| ()))),
        tr("device", "withdrawal shown to another payee", &[slot(73)], withdrawal(payout(89), 0, Some(payout(90)), false, 1)),
        tr("device", "withdrawal with no section shown", &[slot(73)], withdrawal(payout(90), 0, None, false, 1)),
        tr("device", "identifier not the section's", &[slot(73)], withdrawal(payout(90), 7, Some(payout(90)), false, 1)),
        tr("device", "shared account signs part of a bundle", &[slot(75)], withdrawal(payout(90), 0, Some(payout(90)), true, 3)),
        tr("device", "deposit kept in a shared account", &[slot(70)], kept(true, 7)),
        tr("device", "deposit kept in another account", &[slot(70)], kept(false, 99)),
        tr("device", "threshold above r", &[slot(65)], enroll(3, &[1, 2, 3], true, |_, _| ())),
        tr("device", "roster of one", &[slot(65)], enroll(1, &[1], true, |_, _| ())),
        tr("device", "one key twice", &[slot(66)], enroll(2, &[1, 9, 9], true, |_, _| ())),
        tr("device", "own upgrade word swapped", &[slot(68)], enroll(2, &[1, 2, 3], true, |i, r| r.members[i].1 = num(66))),
        tr("device", "own share swapped", &[slot(68)], enroll(2, &[1, 2, 3], true, |i, r| r.shares[i] = num(66))),
        tr("device", "lz swapped", &[slot(68)], enroll(2, &[1, 2, 3], true, |_, r| r.lz = num(5))),
        tr("device", "lz that does not open", &[slot(74)], enroll(2, &[1, 2, 3], false, |_, _| ())),
        tr("device", "account number too large", &[slot(67)], at(|c, _| named(c.device(Victim).enroll_single(1 << 40)).map(|_| ()))),
        tr("device", "card with another view root", &[slot(69)], edited_card(|k| k.vr = num(1))),
        tr("device", "card with a lower threshold", &[slot(69)], edited_card(|k| k.t = 1)),
        tr("device", "card with another label", &[slot(69)], edited_card(|k| k.label = num(8))),
        tr("authority", "member twice", &[slot(59)], quorum(2, |net, p| p.rows(net, &[2]))),
        tr("authority", "t read as 1", &[slot(57)], quorum(2, |net, p| Quorum { t: 1, ..p.clone() }.rows(net, &[2]))),
        tr("authority", "outside key", &[slot(58)], quorum(2, |net, p| {
            let mut r = p.rows(net, &[1, 2]);
            r[1].ws = vec![num(700), num(3)];
            r
        })),
        tr("authority", "t above the rows", &[slot(60)], quorum(2, |net, p| p.rows(net, &[2])[..2].to_vec())),
        tr("liveness", "credit of a foreign note", &[W_PK], at(move |c, n| credit(c, n[3]))),
        tr("liveness", "credit of no leaf", &[W_LEAF], at(move |c, n| credit(c, Nt { v: 5, ..n[0] }))),
        tr("liveness", "credit of a spent note", &[W_SPENT], at(move |c, n| {
            let t = c.one_as(Victim, n[0], 3, &o(), 90);
            credit(&c.sign(&t).add(&[t])?, n[0])
        })),
        tr("pool", "mint key swapped", &[slot(3)], tied(40, Some(s7()), 7, 0, Some(s7()), |m| m[0].kappa = num(500))),
        tr("pool", "mint left out", &[slot(3)], tied(40, Some(s7()), 7, 0, Some(s7()), |m| m.clear())),
        tr("pool", "mint of no section", &[slot(3)], lane(|l, _| l.run(vec![], vec![], vec![], |m| m.push(Mint { id: num(5), kappa: num(500), v: 9 }), true))),
        tr("pool", "another section under the digest", &[slot(2)], tied(40, Some(s7()), 7, 0, Some(Section { inputs: vec![(num(7), 50)], ..payout(50) }), |_| ())),
        tr("pool", "identifier is no input", &[slot(2)], tied(41, None, 6, 0, None, |_| ())),
        tr("pool", "identifier 0 over an input", &[slot(2)], tied(40, Some(s7()), 0, 0, Some(s7()), |_| ())),
        tr("pool", "deposit with no section", &[slot(2), slot(7)], tied(41, None, 0, -70, None, |_| ())),
        tr("pool", "withdrawal with no section", &[slot(2)], tied(41, None, 0, 90, None, |_| ())),
        tr("pool", "section moved to another txid", &[slot(6)], tied(41, Some(s7()), 7, 0, Some(s7()), |_| ())),
        tr("pool", "section cut loose", &[slot(6)], lane(|l, net| l.run(vec![], vec![], vec![l.signed(&s7(), body(40, Some(&s7()), net, 7, 0).head.txid(net))], |_| (), true))),
        tr("pool", "spent input again", &[LN_ONCE, slot(6)], free(Section { inputs: vec![(num(6), 50)], ..payout(50) })),
        tr("pool", "deposit and mint on one coin", &[LN_FUND], tied(40, Some(s7()), 7, -50, Some(s7()), |_| ())),
        tr("pool", "above the counter", &[LN_POOL], tied(41, Some(payout(101)), 0, 101, Some(payout(101)), |_| ())),
        tr("pool", "coinbase above the issuance", &[slot(7)], free(Section { mints: vec![(num(500), 900)], height: 3, ..Section::default() })),
        tr("pool", "coinbase of another height", &[slot(7)], free(Section { mints: vec![(num(500), 9)], height: 2, ..Section::default() })),
        tr("pool", "section with no input or bundle", &[LN_ONCE], lane(|l, net| {
            let (x, coinbase) = (payout(0), Section { height: 3, ..Section::default() });
            l.run(vec![], vec![], vec![l.signed(&x, x.digest(net)), l.signed(&coinbase, ZERO)], |_| (), true)
        })),
        tr("pool", "one input twice", &[LN_ONCE, slot(6)], free(Section { inputs: vec![(num(8), 50); 2], ..payout(100) })),
        tr("pool", "input overstated", &[slot(7)], free(Section { inputs: vec![(num(8), 55)], ..payout(55) })),
        tr("pool", "false state digest", &[slot(4)], lane(|l, _| l.run(vec![], vec![], vec![], |_| (), false))),
    ]
}
