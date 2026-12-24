//! Signing sessions of the clear form, in which the coordinator tests each message and settles disputes.
use super::{frame, members, offered, order};
use harness::meter::all;
use harness::seed::Seeds;
use harness::{Meter, Phase, Silence, To, stock};
use rime::{Abort, Attested, ClearCoordinator, ClearGroup, ClearRecord, ClearSigner, Judged, Verdict};

fn named(e: Abort) -> String {
    format!("{e:?}")
}
fn silent(e: (usize, Silence<Abort>)) -> String {
    format!("{:?} at party {}", e.1, e.0 + 1)
}

/// Attest, and Accuse if the claims differ. A party that aborts is silent, and so is a reply under another frame.
fn settle(
    meter: &mut Meter,
    c: &ClearGroup,
    parties: &[&ClearSigner],
    co: &mut ClearCoordinator,
    requests: Vec<Vec<u8>>,
    records: Vec<ClearRecord>,
    seeds: Seeds,
) -> Result<Verdict, Abort> {
    let ids = members(co.signers());
    let asked = |requests: Vec<Vec<u8>>| requests.into_iter().filter(|q| !q.is_empty()).collect::<Vec<_>>();
    let each = ids.iter().zip(records).zip(&requests).filter(|x| !x.1.is_empty());
    let (pair, mine): (Vec<usize>, Vec<_>) = each.map(|x| x.0).unzip();
    let heard = |co: &ClearCoordinator, said: Vec<Option<Vec<u8>>>| {
        let of = |i: &usize| said[pair.iter().position(|x| x == i)?].clone();
        let heard = |i: &usize| of(i).filter(|b| co.answers(c, *i as u16 + 1, b)).unwrap_or_default();
        ids.iter().map(heard).collect::<Vec<_>>()
    };
    let moves = meter.round_by_value(&pair, mine, To::Each(&asked(requests)), |i, record, request| {
        parties[i].attest(record, request, &seeds.get("attest", i, 0))
    });
    let (kept, said): (Vec<_>, Vec<_>) = moves.into_iter().map(|x| x.ok().unzip()).unzip();
    let requests = match co.attested(c, &heard(co, said))? {
        Attested::Verdict(verdict) => return Ok(verdict),
        Attested::Accuse(requests) => requests,
    };
    let moves = meter.round_by_value(&pair, kept, To::Each(&asked(requests)), |i, kept, request| {
        Ok::<_, Abort>(((), parties[i].accuse(kept.ok_or(Abort::Refused)?, request)?))
    });
    co.accused(c, &heard(co, moves.into_iter().map(|x| x.ok().map(|x| x.1)).collect()))
}

/// Signatures in a mode (0, two rounds after the message, or 1, outcomes first) by the first parties of a list that
/// begins with first. An error that reads Party(j) is the conviction of party j, and one that reads Verdict ends a
/// dispute. With complain, the second signer complains falsely about the first.
#[allow(clippy::too_many_arguments)]
pub fn sign(
    meter: &mut Meter,
    c: &ClearGroup,
    parties: &[&ClearSigner],
    first: &[usize],
    mode: u8,
    complain: bool,
    count: u64,
    seeds: Seeds,
) -> Result<(Vec<u8>, Vec<u8>), String> {
    let mut co = ClearCoordinator::new(c, &order(parties.len(), first)).map_err(named)?;
    let (gid, mut offers): (_, Vec<_>) = (c.group().gid(), parties.iter().map(|_| None).collect());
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
        let requests = meter.coordinator(|| co.offer(c, mode, &names)).map_err(named)?;
        let step = |i: usize, request: &[u8]| parties[i].offer(request, &seeds.get("offer", i, number));
        let replies = offered(meter, ids, &requests, &mut offers, repeat, step).map_err(silent)?;
        let salts: Vec<[u8; 32]> = ids.iter().map(|&i| ct::open(seeds.get("salt", i, number))).collect();
        let requests = meter.coordinator(|| co.begin(c, &replies, &salts, mode)).map_err(named)?;
        let held = ids.iter().map(|&i| offers[i].take().expect("an offer")).collect();
        let moves = meter.round_by_value(ids, held, To::Each(&requests), |i, offer, request| {
            let (state, next, value) = parties[i].commit(offer, request, &seeds.get("handle", i, number))?;
            Ok(((state, next), value))
        });
        let (states, values): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
        let (committed, next): (Vec<_>, Vec<_>) = states.into_iter().unzip();
        ids.iter().zip(next).for_each(|(&i, offer)| offers[i] = Some(offer));
        meter.coordinator(|| co.committed(c, &values)).map_err(named)?;

        meter.begin(Phase::Online);
        repeat = true;
        let audits = ct::open(seeds.get("audits", 0, number));
        let requests = meter.coordinator(|| co.reveal(c, b"", &message, &audits)).map_err(named)?;
        let moves = meter.round_by_value(ids, committed, To::Each(&requests), |i, state, request| {
            parties[i].reveal(parties[i].read_reveal(state, request)?, gid, set, b"", &message)
        });
        let (revealed, values): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
        let requests = match meter.coordinator(|| co.revealed(c, &values)) {
            // A session in which no attempt has a challenge fails, and the next one begins.
            Err(Abort::Nobody) => continue,
            Err(e) => return Err(named(e)),
            Ok(Judged::Passed(requests)) => requests,
            Ok(Judged::Disputed(requests)) => {
                let records = revealed.into_iter().map(|r| r.close()).collect();
                let verdict = settle(meter, c, parties, &mut co, requests, records, seeds);
                return Err(format!("{:?}", verdict.map_err(named)?));
            }
        };
        let moves = meter.round_by_value(ids, revealed, To::Each(&requests), |i, state, request| {
            let (record, value) = parties[i].sign(state, request);
            let complaint = || frame(gid, i as u16 + 1, 4, request, &[1, ids[0] as u8 + 1, 0]);
            Ok((record, if complain && i == ids[1] { complaint() } else { value? }))
        });
        let (mut records, values): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
        let mut signature = match meter.coordinator(|| co.signed(c, &values)).map_err(named)? {
            Judged::Passed(signature) => signature,
            Judged::Disputed(requests) => {
                let verdict = settle(meter, c, parties, &mut co, requests, records, seeds);
                return Err(format!("{:?}", verdict.map_err(named)?));
            }
        };
        while let Some(requests) = meter.coordinator(|| co.want()) {
            let moves = meter.round_by_value(ids, records, To::Each(&requests), |i, record, request| {
                let (record, value) = parties[i].respond(record, request);
                Ok((record, value?))
            });
            let values: Vec<_>;
            (records, values) = all(moves).map_err(silent)?.into_iter().unzip();
            signature = meter.coordinator(|| co.responded(c, &values)).map_err(named)?;
        }
        meter.attempts(co.attempts().0, co.attempts().1);
        if let Some(sig) = signature {
            stock::assert_verifies(c.group().public_key(), b"", &message, &sig);
            meter.signed();
            (made, repeat, last) = (made + 1, false, (message, sig));
        }
    }
    Ok(last)
}
