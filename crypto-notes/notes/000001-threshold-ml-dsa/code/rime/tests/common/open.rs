//! Signing sessions of the open form, in which the coordinator tests each message.
use super::{members, offered, order};
use harness::meter::all;
use harness::seed::Seeds;
use harness::{Meter, Phase, Silence, To, stock};
use rime::{Abort, Group, OpenCoordinator, OpenSigner};

fn named(e: Abort) -> String {
    format!("{e:?}")
}
fn silent(e: (usize, Silence<Abort>)) -> String {
    format!("{:?} at party {}", e.1, e.0 + 1)
}

/// Signatures by the first parties of a list that begins with first. An error that reads Party(j) is the coordinator's
/// conviction of party j.
pub fn sign(
    meter: &mut Meter,
    g: &Group,
    parties: &[&OpenSigner],
    first: &[usize],
    count: u64,
    seeds: Seeds,
) -> Result<(Vec<u8>, Vec<u8>), String> {
    let mut co = OpenCoordinator::new(g, &order(parties.len(), first)).map_err(named)?;
    let mut offers: Vec<_> = parties.iter().map(|_| None).collect();
    let (mut made, mut number, mut repeat, mut last) = (0, 0, false, (Vec::new(), Vec::new()));
    while made < count {
        number += 1;
        if number > 64 * count {
            return Err("no signature in 64 sessions".into());
        }
        let message = format!("message {made}").into_bytes();
        let (set, ids) = (co.signers(), &members(co.signers()));
        let names: Vec<[u8; 32]> = ids.iter().map(|&i| ct::open(seeds.get("name", i, number))).collect();
        // One batch is open at a time, so the message waits for the offers and commitments of a repeat.
        if !repeat {
            meter.begin(Phase::Offline);
        }
        let requests = meter.coordinator(|| co.offer(g, &names)).map_err(named)?;
        let step = |i: usize, request: &[u8]| parties[i].offer(request, &seeds.get("offer", i, number));
        let replies = offered(meter, ids, &requests, &mut offers, repeat, step).map_err(silent)?;
        let salts: Vec<[u8; 32]> = ids.iter().map(|&i| ct::open(seeds.get("salt", i, number))).collect();
        let requests = meter.coordinator(|| co.begin(g, &replies, &salts)).map_err(named)?;
        let held = ids.iter().map(|&i| offers[i].take().expect("an offer")).collect();
        let moves = meter.round_by_value(ids, held, To::Each(&requests), |i, offer, request| {
            let made = parties[i].commit(offer, request, &seeds.get("handle", i, number));
            let (state, next, value) = rime::unless_stuck(request, made)?;
            Ok(((state, next), value))
        });
        let (states, values): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
        let (committed, next): (Vec<_>, Vec<_>) = states.into_iter().unzip();
        ids.iter().zip(next).for_each(|(&i, offer)| offers[i] = Some(offer));
        meter.coordinator(|| co.committed(g, &values)).map_err(named)?;

        meter.begin(Phase::Online);
        repeat = true;
        let audits = ct::open(seeds.get("audits", 0, number));
        let requests = meter.coordinator(|| co.reveal(g, b"", &message, &audits)).map_err(named)?;
        let moves = meter.round_by_value(ids, committed, To::Each(&requests), |i, state, request| {
            parties[i].reveal(parties[i].read_reveal(state, request)?, g.gid(), set, b"", &message)
        });
        let (revealed, values): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
        // A session in which no attempt has a challenge fails, and the next one begins.
        let requests = match meter.coordinator(|| co.revealed(g, &values)) {
            Err(Abort::Nobody) => continue,
            other => other.map_err(named)?,
        };
        let moves = meter.round_by_value(ids, revealed, To::Each(&requests), |i, state, request| {
            Ok(((), parties[i].sign(state, request)?))
        });
        // An honest signer aborts if its responses fail Spread. The others are judged, and the next session begins.
        let mut values = Vec::new();
        for (place, reply) in moves.into_iter().enumerate() {
            match reply {
                Ok(((), value)) => values.push(value),
                Err(Silence::Aborted(Abort::Nobody)) => values.push(Vec::new()),
                Err(e) => return Err(silent((place, e))),
            }
        }
        let signature = match meter.coordinator(|| co.signed(g, &values)) {
            Err(Abort::Nobody) => None,
            other => other.map_err(named)?,
        };
        meter.attempts(co.attempts().0, co.attempts().1);
        if let Some(sig) = signature {
            stock::assert_verifies(g.public_key(), b"", &message, &sig);
            meter.signed();
            (made, repeat, last) = (made + 1, false, (message, sig));
        }
    }
    Ok(last)
}

/// One session of two signers among three parties in one round trip after the message, with the coordinator beside
/// own. It gives the signature if there is one.
pub fn pair(
    meter: &mut Meter,
    g: &Group,
    own: &OpenSigner,
    peer: &OpenSigner,
    seeds: Seeds,
) -> Result<Option<Vec<u8>>, String> {
    let (near, far) = (usize::from(own.party()) - 1, usize::from(peer.party()) - 1);
    assert!(near < far);
    let mut co = OpenCoordinator::new(g, &order(3, &[near, far])).map_err(named)?;
    let set = co.signers();
    meter.begin(Phase::Offline);
    let q = co.offer(g, &[seeds.get("name", near, 0), seeds.get("name", far, 0)]).map_err(named)?;
    let (o1, h1) = own.offer(&q[0], &seeds.get("handle", near, 0)).map_err(named)?;
    let offered = meter.round_by_value(&[far], vec![()], To::All(&q[1]), |i, (), b| {
        peer.offer(b, &seeds.get("handle", i, 0))
    });
    let (o2, h2) = all(offered).map_err(silent)?.remove(0);
    let salts = [seeds.get("salt", near, 0), seeds.get("salt", far, 0)];
    let q = co.begin(g, &[h1, h2], &salts).map_err(named)?;
    let (c1, _, v1) = own.commit(o1, &q[0], &seeds.get("handle", near, 1)).map_err(named)?;
    let moves = meter.round_by_value(&[far], vec![o2], To::All(&q[1]), |i, o, b| {
        peer.commit(o, b, &seeds.get("handle", i, 1)).map(|x| (x.0, x.2))
    });
    let (c2, v2) = all(moves).map_err(silent)?.remove(0);
    co.committed(g, &[v1, v2]).map_err(named)?;
    meter.begin(Phase::Online);
    let q = co.reveal(g, b"", b"m", &seeds.get("audits", 0, 0)).map_err(named)?;
    let asked = own.read_reveal(c1, &q[0]).map_err(named)?;
    let (r1, early) = own.reveal(asked, g.gid(), set, b"", b"m").map_err(named)?;
    let request = co.request_pair(g, own.party(), &early).map_err(named)?;
    let replies = meter.round_by_value(&[far], vec![c2], To::All(&request), |_, c, b| {
        Ok(((), peer.reveal_and_sign(peer.read_pair(c, b)?, g.gid(), set, b"", b"m")?))
    });
    let reply = all(replies).map_err(silent)?.remove(0).1;
    let q = co.revealed(g, &[Vec::new(), reply]).map_err(named)?;
    let mine = own.sign(r1, &q[0]).map_err(named)?;
    let signature = co.signed(g, &[mine, Vec::new()]).map_err(named)?;
    signature.iter().for_each(|sig| stock::assert_verifies(g.public_key(), b"", b"m", sig));
    Ok(signature)
}
