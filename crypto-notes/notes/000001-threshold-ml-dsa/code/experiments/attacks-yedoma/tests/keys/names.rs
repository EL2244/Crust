//! A salt that repeats brings its name back. In the sealed form each draw here is the first one of a new process.
use crate::kit::common::replay::started;
use crate::kit::{Done, Made, begun, order, report};
use seed_engine::Abort;
use seed_engine::name::Request;
use seed_engine::relay::Relay;
use yedoma::Party;
use yedoma::items::New;
use yedoma::profile::Profile;
use yedoma::sealed::Seals;

fn forms() -> [(Profile, &'static str); 2] {
    [
        (Profile::least(2), "plain"),
        (Profile::least(2).under(Seals::All), "sealed, first draw of a new process"),
    ]
}

/// A new process of j on these bytes takes the recorded request and replies of a key generation. It gives whether all
/// its messages and its share are those of the first run.
fn key_again(m: &Made, j: usize, fresh: &[u8; 64]) -> Result<(bool, bool), Abort> {
    let mut keys = started(&m.keys[j]);
    let mut party = begun(&m.p, &mut keys, fresh)?.0;
    let (mut same, last) = (party.step(&keys, &m.rec.request)? == m.rec.sent[0][j], m.rec.replies.len() - 1);
    for r in 0..last {
        same &= party.step(&keys, &m.rec.replies[r][j])? == m.rec.sent[r + 1][j];
    }
    Ok((same, party.finish(&m.rec.replies[last][j])?.encode() == m.shares[j].encode()))
}

/// The judge: the points of the nonces, high bits and gates that a party holds from a batch.
fn items(party: &Party, d: &Done) -> Vec<Option<Vec<u64>>> {
    let wide = |x: &[u32]| x.iter().map(|&x| x as u64).collect::<Vec<_>>();
    let attempt = |a| {
        let (low, kept, fresh) = party.attempt(&d.attempt(a))?;
        Some([low.w1.concat(), wide(&party.part(&kept)?.y), wide(&fresh.y)].concat())
    };
    let gate = |g| Some(wide(&party.gate(&d.gate(g))?.m));
    (0..d.order.attempts.len()).map(attempt).chain((0..d.order.gates).map(gate)).collect()
}

/// The same in a batch. It gives whether all its messages are the old ones, and the party after its pass.
fn batch_again(m: &Made, d: &Done, j: usize, fresh: &[u8; 64]) -> Result<(bool, Party), Abort> {
    let mut party = m.party(j);
    party.salt(fresh, &[])?;
    let (mut same, last) = (party.join(&d.rec.request)? == d.rec.sent[0][j], d.rec.replies.len() - 1);
    for r in 0..last {
        same &= party.step(&d.rec.replies[r][j])? == d.rec.sent[r + 1][j];
    }
    party.verdict(&d.rec.replies[last][j])?;
    Ok((same, party))
}

#[test]
fn an_old_name_replays_at_one_holder_up_to_a_pass() {
    for (p, form) in forms() {
        let m = Made::new(&p, 3).1;
        let mut w = m.world(3);
        let d = Done::new(&mut w, &order(4, 2, New { turn: 0, slot: 0 }, 0), 0);
        let text = format!("{form}, holder 1 of five alone on the record");
        let key = key_again(&m, 1, &m.rec.fresh[1]);
        report(&format!("key generation, {text}, old bytes: old messages, old share"), key, Ok((true, true)));
        report(
            &format!("control, key generation, {text}, new bytes"),
            key_again(&m, 1, &[1; 64]),
            Err(Abort::Order),
        );
        let old = items(&w.parties[1], &d);
        let equal = |x: &Party| items(x, &d).iter().zip(&old).filter(|x| x.0.is_some() && x.0 == x.1).count();
        let batch = |fresh| batch_again(&m, &d, 1, fresh).map(|x| (x.0, equal(&x.1)));
        let what = "old messages, and items of 6 that stand again after a pass";
        report(&format!("batch, {text}, old bytes: {what}"), batch(&d.rec.fresh[1]), Ok((true, 6)));
        report(&format!("control, batch, {text}, new bytes"), batch(&[1; 64]), Err(Abort::Order));
    }
}

/// Holder 1 repeats its bytes, and the others draw new ones. It gives whether the name is the old one, the share of
/// bytes in round 1 that holder 1 repeats in percent, and its answer to the recorded reply to Join.
fn new_request(m: &Made) -> (bool, usize, Option<Abort>) {
    let plan = m.host.layout().0;
    let start = |j: usize| {
        let mut keys = started(&m.keys[j]);
        let (party, salt) = begun(&m.p, &mut keys, &if j == 1 { m.rec.fresh[1] } else { [2; 64] }).unwrap();
        (keys, party, salt.try_into().unwrap())
    };
    let (old, mut all): (_, Vec<_>) =
        (Request::decode(&m.rec.request).unwrap(), (0..m.p.n).map(start).collect());
    let request = Request { salts: all.iter().map(|x| x.2).collect(), ..old.clone() };
    assert_eq!(request.salts[1], old.salts[1]);
    let joins: Vec<_> = all.iter_mut().map(|x| x.1.step(&x.0, &request.encode()).unwrap()).collect();
    let replies = Relay::new(plan.clone(), &request.name(&[])).round(&joins).unwrap();
    let own = &mut all[1];
    let first = own.1.step(&own.0, &replies[1]).unwrap();
    let equal = first.iter().zip(&m.rec.sent[1][1]).filter(|x| x.0 == x.1).count();
    let (keys, mut party, _) = start(1);
    party.step(&keys, &request.encode()).unwrap();
    (
        request.name(&[]) == old.name(&[]),
        100 * equal / first.len(),
        party.step(&keys, &m.rec.replies[0][1]).err(),
    )
}

#[test]
fn a_new_request_has_a_new_name() {
    for (p, form) in forms() {
        let text =
            format!("control, {form}, one salt repeats in a new request: old name, % of bytes, old Join");
        report(&text, new_request(&Made::new(&p, 3).1), (false, 0, Some(Abort::Test)));
    }
}
