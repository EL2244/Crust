//! Sessions with shaped nonces until each message has a signature.
use super::{Made, Party};
use harness::meter::all;
use harness::seed::Seeds;
use harness::stock;
use harness::{Meter, Phase, To};
use rime::shaped::ShapedSigner;
use rime::{Abort, Form, Session};

/// Signatures of the listed parties with shaped nonces.
pub fn sign(
    meter: &mut Meter,
    data: &[u8],
    parties: &[Party],
    signers: &[usize],
    signatures: u64,
    seeds: Seeds,
) -> Result<Made, String> {
    let err = |e| format!("{e:?}");
    let silent = |e: (usize, harness::Silence<Abort>)| match e.1 {
        harness::Silence::Aborted(a) => format!("{a:?}"),
        harness::Silence::Dropped => "Dropped".to_string(),
    };
    let group = rime::group(&parties[0].description, data).map_err(err)?;
    let pk = group.public_key().to_vec();
    let xs: Vec<&ShapedSigner> = parties.iter().map(|p| p.shaped.as_ref().unwrap()).collect();
    let set = signers.iter().map(|&i| 1u16 << i).sum::<u16>();
    meter.begin(Phase::Offline);
    let firsts = meter.round_by_value(signers, vec![(); signers.len()], To::All(&[]), |i, (), _| {
        Ok::<_, Abort>(xs[i].offer(&seeds.get("handle", i, 0)))
    });
    let (mut offers, mut handles): (Vec<_>, Vec<_>) = all(firsts).map_err(silent)?.into_iter().unzip();
    let (mut number, mut last) = (0u64, (Vec::new(), Vec::new()));
    for count in 0..signatures {
        let (message, first) = (format!("message {count}").into_bytes(), number + 1);
        loop {
            number += 1;
            if number > 64 * signatures {
                return Err("no signature in 64 sessions".into());
            }
            meter.begin(super::ahead(number == first));
            let salts: Vec<[u8; 32]> =
                signers.iter().map(|&i| ct::open(seeds.get("salt", i, number))).collect();
            let (mut session, requests) =
                meter.coordinator(|| Session::begin(&group, set, &handles, &salts)).map_err(err)?;
            let moves = meter.round_by_value(signers, offers, To::Each(&requests), |i, o, req| {
                let req = &xs[i].signer().hedged(&o, req, &seeds.get("hedge", i, number))?;
                let (c, next, value) =
                    rime::unless_stuck(req, xs[i].commit(o, req, &seeds.get("handle", i, number)))?;
                Ok::<_, Abort>(((c, next), value))
            });
            let (states, values): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
            let committed: Vec<_>;
            (committed, offers) = states.into_iter().unzip();
            handles = meter.coordinator(|| session.committed(&group, &values)).map_err(err)?;
            meter.begin(Phase::Online);
            let requests = meter.coordinator(|| session.reveal(b"", &message)).map_err(err)?;
            let moves = meter.round_by_value(signers, committed, To::Each(&requests), |i, c, req| {
                xs[i].reveal(xs[i].read_reveal(c, req)?, group.gid(), set, b"", &message)
            });
            let (revealed, values): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
            // A session in which no attempt has a challenge fails, and the next one begins.
            let requests = match meter.coordinator(|| session.revealed(&group, &values)) {
                Ok(requests) => requests,
                Err(Abort::Nobody) => continue,
                Err(e) => return Err(err(e)),
            };
            let signature = if group.row().form() == Form::Masked {
                let replies = meter.round_by_value(signers, revealed, To::Each(&requests), |i, r, req| {
                    Ok::<_, Abort>(((), xs[i].sign(r, req)?))
                });
                let values: Vec<Vec<u8>> = all(replies).map_err(silent)?.into_iter().map(|x| x.1).collect();
                meter.coordinator(|| session.signed(&group, &values)).map_err(err)?
            } else {
                let moves = meter
                    .round_by_value(signers, revealed, To::Each(&requests), |i, r, req| xs[i].flag(r, req));
                let (flagged, values): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
                match meter.coordinator(|| session.flagged(&group, &values)).map_err(err)? {
                    None => None,
                    Some(requests) => {
                        let replies =
                            meter.round_by_value(signers, flagged, To::Each(&requests), |i, f, req| {
                                Ok::<_, Abort>(((), xs[i].respond_to(f, req)?))
                            });
                        let values: Vec<Vec<u8>> =
                            all(replies).map_err(silent)?.into_iter().map(|x| x.1).collect();
                        meter.coordinator(|| session.responded(&group, &values)).map_err(err)?
                    }
                }
            };
            let (made, passed) = session.attempts();
            meter.attempts(made, passed);
            if let Some(sig) = signature {
                stock::assert_verifies(&pk, b"", &message, &sig);
                meter.signed();
                last = (message.clone(), sig);
                break;
            }
        }
    }
    Ok(Made { pk, ctx: Vec::new(), message: last.0, signature: last.1 })
}

/// One signature of two parties in one round trip, with the coordinator beside the first. The second approves theirs.
pub fn sign_pair(
    meter: &mut Meter,
    data: &[u8],
    parties: &[Party],
    [a, b]: [usize; 2],
    theirs: &[u8],
    seeds: Seeds,
) -> Result<Made, String> {
    let err = |e| format!("{e:?}");
    let silent = |e: (usize, harness::Silence<Abort>)| match e.1 {
        harness::Silence::Aborted(a) => format!("{a:?}"),
        harness::Silence::Dropped => "Dropped".to_string(),
    };
    let g = rime::group(&parties[0].description, data).map_err(err)?;
    let (own, peer) = (parties[a].shaped.as_ref().unwrap(), parties[b].shaped.as_ref().unwrap());
    let (set, at) = ((1u16 << a) | (1u16 << b), usize::from(a > b));
    // What own hands to the coordinator passes no wire, and is public all the same.
    let order = |mine: Vec<u8>, other: Vec<u8>| {
        ct::open_slice(&mine);
        if a < b { [mine, other] } else { [other, mine] }
    };
    for n in 0..64 {
        meter.begin(Phase::Offline);
        let (o1, h1) = own.offer(&seeds.get("handle", a, n));
        let offered = meter.round_by_value(&[b], vec![()], To::All(&[]), |i, (), _| {
            Ok::<_, Abort>(peer.offer(&seeds.get("handle", i, n)))
        });
        let (o2, h2) = all(offered).map_err(silent)?.remove(0);
        let salts = [ct::open(seeds.get("salt", a, n)), ct::open(seeds.get("salt", b, n))];
        let (mut s, q) = Session::begin(&g, set, &order(h1, h2), &salts).map_err(err)?;
        let commit = |x: &ShapedSigner, i, o, q: &[u8]| {
            let q = x.signer().hedged(&o, q, &seeds.get("hedge", i, n))?;
            rime::unless_stuck(&q, x.commit(o, &q, &seeds.get("next", i, n))).map(|x| (x.0, x.2))
        };
        let (c1, v1) = commit(own, a, o1, &q[at]).map_err(err)?;
        let made = meter.round_by_value(&[b], vec![o2], To::All(&q[1 - at]), |i, o, q| commit(peer, i, o, q));
        let (c2, v2) = all(made).map_err(silent)?.remove(0);
        s.committed(&g, &order(v1, v2)).map_err(err)?;
        meter.begin(Phase::Online);
        let q = s.reveal(b"", b"m").map_err(err)?;
        let asked = own.read_reveal(c1, &q[at]).map_err(err)?;
        let (r1, x1) = own.reveal(asked, g.gid(), set, b"", b"m").map_err(err)?;
        ct::open_slice(&x1);
        let request = s.pair_request(&g, own.party(), &q[1 - at], &x1).map_err(err)?;
        let replies = meter.round_by_value(&[b], vec![c2], To::All(&request), |_, c, q| {
            let (q, other) = peer.read_pair(c, q)?;
            if g.row().form() == Form::Masked {
                return Ok((None, peer.reveal_and_sign(q, g.gid(), set, b"", theirs, &other)?));
            }
            peer.reveal_and_flag(q, g.gid(), set, b"", theirs, &other).map(|x| (Some(x.0), x.1))
        });
        let (f2, reply) = all(replies).map_err(silent)?.remove(0);
        let (x2, v2) = s.split_reply(peer.party(), &reply).map_err(err)?;
        let q = match s.revealed(&g, &order(x1, x2)) {
            Err(Abort::Nobody) => continue,
            other => other.map_err(err)?,
        };
        let signature = if let Some(f2) = f2 {
            let (f1, v1) = own.flag(r1, &q[at]).map_err(err)?;
            let Some(q) = s.flagged(&g, &order(v1, v2)).map_err(err)? else { continue };
            let z2 = meter.round_by_value(&[b], vec![f2], To::All(&q[1 - at]), |_, f, q| {
                Ok::<_, Abort>(((), peer.respond_to(f, q)?))
            });
            let z2 = all(z2).map_err(silent)?.remove(0).1;
            s.responded(&g, &order(own.respond_to(f1, &q[at]).map_err(err)?, z2)).map_err(err)?
        } else {
            s.signed(&g, &order(own.sign(r1, &q[at]).map_err(err)?, v2)).map_err(err)?
        };
        if let Some(signature) = signature {
            stock::assert_verifies(g.public_key(), b"", b"m", &signature);
            meter.signed();
            return Ok(Made {
                pk: g.public_key().to_vec(),
                ctx: Vec::new(),
                message: b"m".to_vec(),
                signature,
            });
        }
    }
    Err("no signature in 64 sessions".into())
}
