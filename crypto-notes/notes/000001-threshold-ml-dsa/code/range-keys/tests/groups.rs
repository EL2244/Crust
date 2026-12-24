//! Each call of a party refuses a group other than its own.
mod common;
use common::{committee, keygen, terms};
use harness::Meter;
use harness::seed::Seeds;
use range_keys::coordinator::{Fault, Opened, lives, relay};
use range_keys::keygen::hello;
use range_keys::{Abort, Group, Shape, card};

const SHAPE: Shape = Shape { nonces: 2, spare_nonces: 4, spare_keys: 3 };

/// One round on all parties. It ends at the first refusal.
fn step<P, Q>(
    states: Vec<P>,
    call: impl Fn(usize, P) -> Result<(Q, Vec<u8>), Abort>,
) -> Result<(Vec<Q>, Vec<Vec<u8>>), Abort> {
    let moves: Result<Vec<_>, _> = states.into_iter().enumerate().map(|(i, p)| call(i, p)).collect();
    Ok(moves?.into_iter().unzip())
}

/// Nine rounds of key generation and three of signing among five parties. In one round they are handed another group.
fn run(moved: usize, other: &Group) -> Result<(), Abort> {
    let c = committee(5, Seeds::Fixed("groups"));
    let (g, s) = (&c.group, c.seeds);
    let at = |round: usize| if round == moved { other } else { g };
    let lasting = |i| s.get::<32>("lasting", i, 0);
    let rnd = |i, k| s.get::<32>("rnd", i, k);
    let own = |k| s.get::<64>("coordinator", 0, k);
    let (p, hellos) = step(vec![(); 5], |i, _| hello(g, i + 1, &s.get("hello", i, 0), &lasting(i)))?;
    let lives = lives(g, &hellos);
    let (p, joins) = step(p, |i, p| {
        p.join(
            at(2),
            &c.identities[i],
            SHAPE,
            &terms(),
            &lives,
            &s.get("join", i, 0),
            &lasting(i),
            &rnd(i, 0),
        )
    })?;
    let (opened, asks) = Opened::new(g, SHAPE, &terms(), &lives, &joins).unwrap();
    let (p, dealings) =
        step(p, |i, p| p.deal(at(3), &asks[i], &s.get("deal", i, 0), &lasting(i), &rnd(i, 1)))?;
    let (checking, asks) = opened.check(g, dealings).map_err(Fault::from).unwrap();
    let (p, verdicts) = step(p, |i, p| p.check(at(4), &asks[i]))?;
    let (counted, ask) = checking.count(g, &verdicts, &[], &[5; 32]).map_err(Fault::from).unwrap();
    let (p, echoes) = step(p, |_, p| p.echo(at(5), &ask))?;
    let tags = relay(g, &echoes);
    let (p, spares) = step(p, |i, p| p.spares(at(6), &tags[i]))?;
    let (planned, ask) = counted.plan(g, &spares, &own(0)).map_err(Fault::from).unwrap();
    let (p, echoes) = step(p, |_, p| p.echo(at(7), &ask))?;
    let tags = relay(g, &echoes);
    let (p, shares) = step(p, |i, p| p.open(at(8), &tags[i]))?;
    let (key, ask) = planned.open(g, &shares, &own(1)).map_err(Fault::from).unwrap();
    let (p, _) = step(p, |i, p| p.vouch(at(9), &c.identities[i], &ask, &rnd(i, 2)))?;

    let (mut attempt, ask) = key.request(g, 0, b"", b"m").unwrap();
    let (p, echoes) = step(p, |_, mut p| p.echo(at(10), &ask, 0, b"", b"m").map(|reply| (p, reply)))?;
    let tags = relay(g, &echoes);
    let (p, shares) =
        step(p, |i, mut p| p.open(at(11), &[&[0; 4], &tags[i][..]].concat()).map(|reply| (p, reply)))?;
    let ask = [&[0, 0, 0, 0, 1], &key.open(g, &mut attempt, &shares, &own(2)).unwrap()[..]].concat();
    step(p, |_, mut p| p.answer(at(12), &ask).map(|reply| (p, reply)))?;
    Ok(())
}

/// The same list in another domain, and lists of four, six and seven that begin with the same keys.
#[test]
fn each_call_of_a_party_refuses_another_group() {
    let sized = |n| committee(n, Seeds::Fixed("groups"));
    let moved = Group::new(&[8; 32], &sized(5).list).unwrap();
    assert_eq!(run(0, &moved), Ok(()));
    for other in [moved, sized(4).group, sized(6).group, sized(7).group] {
        for round in 2..=12 {
            assert_eq!(run(round, &other), Err(Abort::List), "round {round}, {} parties", other.n());
        }
    }
}

/// Lists of four, five and six have one threshold, and begin with the keys that vouched.
#[test]
fn a_card_serves_no_list_of_another_size() {
    let sized = |n| committee(n, Seeds::Fixed("groups"));
    let card = keygen(&mut Meter::new(5), &sized(5), SHAPE, 0).unwrap().card;
    let verdicts = [4, 5, 6, 7].map(|n| card::check(&sized(n).group, &card).err());
    assert_eq!(verdicts, [Some(Abort::Vouch), None, Some(Abort::Vouch), Some(Abort::Malformed)]);
}
