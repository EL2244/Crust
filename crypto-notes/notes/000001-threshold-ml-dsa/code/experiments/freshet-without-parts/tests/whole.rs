//! A preparation and one view, by the calls that a build with no feature has.
use freshet::prepare::coordinator::{Checking, card, lives, relay};
use freshet::prepare::party::{GOOD, hello};
use freshet::prepare::{Group, Shape};
use freshet::{Carded, Claim, Members, Rows, SALT_LEN, Setting, Shares, head, notarization, stored};
use harness::seed::Seeds;
use harness::vectors::{digest, read};
use nilas::certificate::Identity;

/// One step at each party, with states and replies apart.
fn each<P, Q, R>(states: Vec<P>, step: impl Fn(usize, P) -> (Q, R)) -> (Vec<Q>, Vec<R>) {
    (1..).zip(states).map(|(i, state)| step(i, state)).unzip()
}

#[test]
fn four_parties_meet_the_vectors_and_sign() {
    let (n, seeds) = (4, Seeds::Fixed("vectors"));
    let (setting, all) = (Setting::new(n).unwrap(), Vec::from_iter(1..=n));
    let identity = |i| Identity::from_seed(mldsa::Set::MlDsa65, &seeds.get("identity", i, 0)).unwrap();
    let identities = Vec::from_iter((0..n).map(identity));
    let keys = Vec::from_iter(identities.iter().flat_map(|i| i.public_key().to_vec()));
    let g = &Group::new(&setting, Members::new(&setting, &[b'f'; 61], &keys).unwrap(), &[7; 32]);
    let sign =
        |i: usize, body: &[u8]| identities[i - 1].sign(b"", &g.members.message(i, body), &[0; 32]).unwrap();
    let shape = &Shape { spare_nonces: 2, spare_keys: 1, ..Shape::new(b"note", 100, 6, 4) };
    let seed = |round, i| seeds.get::<64>("prepare", i, round);
    let public = |round| seeds.get::<64>("coordinator", 0, round);
    let lasting = |i| seeds.get::<32>("lasting", i, 0);

    let (p, hellos) = each(all.clone(), |i, _| hello(g, i, &seed(1, i), &lasting(i)).unwrap());
    let listed = lives(g, &hellos);
    let (p, joins) = each(p, |i, p| {
        let (next, keys, body) = p.join(g, shape, &listed, &seed(2, i), &lasting(i)).unwrap();
        (next, [keys, sign(i, &body)].concat())
    });
    let (mut checking, requests) = Checking::new(g, shape, &listed, &joins).unwrap();
    let (p, deals) = each(p, |i, p| p.deal(g, &requests[i - 1], &seed(3, i), &lasting(i)).unwrap());
    assert!((1..).zip(&deals).all(|(i, deal)| checking.take(g, i, &deal.front, &deal.back)));
    let (p, verdicts) = each(p, |l, mut p| {
        let mut take = |i: usize| p.take(g, i, checking.front(i), &deals[i - 1].parcels[l - 1]);
        assert!((1..=n).all(|i| take(i) == Ok(GOOD)));
        p.check()
    });
    (1..).zip(&verdicts).for_each(|(l, reply)| checking.judge(g, l, reply));
    let (counted, request) = checking.count(g, public(4)[..32].try_into().unwrap()).unwrap();
    let (p, echoes) = each(p, |_, p| p.echo(g, &request).unwrap());
    let tags = relay(g, &echoes);
    let (p, replies) = each(p, |i, p| {
        let (next, reply, columns) = p.spares(g, &tags[i - 1]).unwrap();
        (next, (reply, columns))
    });
    let (shares, columns): (Vec<_>, Vec<_>) = replies.into_iter().unzip();
    let judging = counted.spares(g, &shares, &public(6)).unwrap();
    let examined = (0..judging.dealers()).map(|j| judging.examine(g, j)).collect();
    let (planned, request) = judging.plan(g, examined, &public(7)).unwrap();
    let (p, echoes) = each(p, |_, p| p.echo(g, &request).unwrap());
    let tags = relay(g, &echoes);
    let (p, shares) = each(p, |i, p| p.open(g, &tags[i - 1]).unwrap());
    let tabling = planned.open(g, &shares, &public(8)).unwrap();
    let entries = Vec::from_iter((0..tabling.nonces(g)).map(|v| tabling.entry(g, v, 16)));
    let (table, request) = tabling.close(g, &entries).unwrap();
    let (mut holdings, vouches) = each(p, |i, p| {
        let sent = Vec::from_iter(columns.iter().map(|from| from[i - 1].clone()));
        let done = p.vouch(g, &request, &sent, &seed(9, i), &lasting(i)).unwrap();
        (stored::load(&table, i, &stored::seal(&done)).unwrap(), sign(i, &done.body))
    });
    let card = card(g, &table, &vouches, setting.t).unwrap();

    let lines = read(concat!(env!("CARGO_MANIFEST_DIR"), "/../../freshet/vectors/prepare.txt"));
    let held = Vec::from_iter(holdings.iter().flat_map(|h| h.bytes().to_vec()));
    let made = [table.tab.to_vec(), digest(&held).to_vec(), digest(&card).to_vec()];
    assert_eq!(Vec::from_iter(lines[2..5].iter().map(|line| line.1.clone())), made.map(|x| harness::hex(&x)));

    let m = [&100u64.to_be_bytes()[..], b"\x04note", b"block"].concat();
    let (mut rows, mut gathered) =
        (Rows::new(&setting, &table.tab, &m), Shares::new(&setting, &table.tab, &m));
    let votes = Vec::from_iter(holdings.iter_mut().map(|h| h.notarize(&table, &m).unwrap()));
    (1..).zip(&votes).for_each(|(i, vote)| rows.add(&setting, i, vote).unwrap());
    let (mut claim, who) = rows.open(&setting, &all).unwrap();
    claim.extend(head(&setting, &who));
    for &i in &who {
        claim.extend(sign(i, &notarization::statement(&table.tab, &votes[i - 1][..32], &m)));
    }
    let opened = Claim::check(&setting, &g.members, &m, &claim).unwrap();
    for (i, holding) in (1..).zip(&mut holdings) {
        gathered.add(&setting, i, &holding.finalize(&table, &m, &opened).unwrap()).unwrap();
    }
    let (made, _) = gathered.assemble(&table, &opened, &[1; 32], &all).unwrap();
    assert!(Carded::check(&setting, &g.members, setting.t, &card).unwrap().verify(&m, &made));
    let signed = freshet::card::salted(&made[..SALT_LEN], &m);
    harness::stock::assert_verifies(&table.terms.keys[..freshet::PK_LEN], b"", &signed, &made[SALT_LEN..]);
}
