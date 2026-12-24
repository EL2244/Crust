//! Sessions under the option of wanted attempts, in which the signer beside the coordinator answers first.
use super::{Made, Party};
use harness::meter::all;
use harness::seed::Seeds;
use harness::stock;
use harness::{Meter, Phase, Silence, To};
use rime::{Abort, Session, unless_stuck};

/// Signatures of the listed parties, of which the first runs on the coordinator's machine: its steps count as the
/// coordinator's, and its messages cross no link. It gives what the sessions made last.
pub fn sign(
    meter: &mut Meter,
    data: &[u8],
    parties: &[Party],
    signers: &[usize],
    signatures: u64,
    seeds: Seeds,
) -> Result<Made, String> {
    let err = |e| format!("{e:?}");
    let silent = |e: (usize, Silence<Abort>)| match e.1 {
        Silence::Aborted(a) => format!("{a:?}"),
        Silence::Dropped => "Dropped".to_string(),
    };
    let of = |i: usize| parties[i].signer.as_ref().unwrap();
    let group = rime::group(&parties[0].description, data).map_err(err)?;
    let (local, remote) = (signers[0], &signers[1..]);
    let set = signers.iter().map(|&i| 1u16 << i).sum::<u16>();
    meter.begin(Phase::Offline);
    let (mut offer, handle) = meter.coordinator(|| of(local).offer(&seeds.get("handle", local, 0)));
    // What the local signer hands to the coordinator passes no wire, and is public all the same.
    ct::open_slice(&handle);
    let firsts = meter.round_by_value(remote, vec![(); remote.len()], To::All(&[]), |i, (), _| {
        Ok::<_, Abort>(of(i).offer(&seeds.get("handle", i, 0)))
    });
    let (mut offers, mut handles): (Vec<_>, Vec<_>) = all(firsts).map_err(silent)?.into_iter().unzip();
    handles.insert(0, handle);
    let (mut number, mut last) = (0u64, (Vec::new(), Vec::new()));
    for count in 0..signatures {
        let (message, first) = (format!("message {count}").into_bytes(), number + 1);
        let signature = loop {
            number += 1;
            meter.begin(super::ahead(number == first));
            let salts: Vec<[u8; 32]> =
                signers.iter().map(|&i| ct::open(seeds.get("salt", i, number))).collect();
            let (mut session, requests) =
                meter.coordinator(|| Session::begin(&group, set, &handles, &salts)).map_err(err)?;
            let fresh = seeds.get("handle", local, number);
            let (mine, next, value) = meter
                .coordinator(|| {
                    let q = of(local).hedged(&offer, &requests[0], &seeds.get("hedge", local, number))?;
                    unless_stuck(&q, of(local).commit(offer, &q, &fresh))
                })
                .map_err(err)?;
            ct::open_slice(&value);
            let moves = meter.round_by_value(remote, offers, To::Each(&requests[1..]), |i, o, b| {
                let q = of(i).hedged(&o, b, &seeds.get("hedge", i, number))?;
                let (c, next, value) =
                    unless_stuck(&q, of(i).commit(o, &q, &seeds.get("handle", i, number)))?;
                Ok::<_, Abort>(((c, next), value))
            });
            let (states, mut values): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
            let committed: Vec<_>;
            (offer, (committed, offers)) = (next, states.into_iter().unzip());
            values.insert(0, value);
            handles = meter.coordinator(|| session.committed(&group, &values)).map_err(err)?;
            meter.begin(Phase::Online);
            let requests = meter.coordinator(|| session.reveal(b"", &message)).map_err(err)?;
            let (mine, value) = meter
                .coordinator(|| {
                    of(local).reveal(
                        of(local).read_reveal(mine, &requests[0])?,
                        group.gid(),
                        set,
                        b"",
                        &message,
                    )
                })
                .map_err(err)?;
            let moves = meter.round_by_value(remote, committed, To::Each(&requests[1..]), |i, c, b| {
                of(i).reveal(of(i).read_reveal(c, b)?, group.gid(), set, b"", &message)
            });
            let (revealed, mut values): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
            values.insert(0, value);
            let party = of(local).party();
            let request = match meter.coordinator(|| session.revealed_first(&group, &values, party)) {
                Err(Abort::Nobody) => continue,
                other => other.map_err(err)?,
            };
            // The local signer refuses a session in which no attempt has a challenge, and the next one begins.
            let (value, picks) = match meter.coordinator(|| of(local).sign_wanted(mine, &request)) {
                Err(Abort::Refused) => continue,
                other => other.map_err(err)?,
            };
            ct::open_slice(&value);
            let mut signature = None;
            if let Some(requests) =
                meter.coordinator(|| session.follow(&group, &value, picks)).map_err(err)?
            {
                let replies = meter.round_by_value(remote, revealed, To::Each(&requests), |i, r, b| {
                    Ok::<_, Abort>(((), of(i).sign_wanted(r, b)?.0))
                });
                let mut values: Vec<_> = all(replies).map_err(silent)?.into_iter().map(|x| x.1).collect();
                values.insert(0, value);
                signature = meter.coordinator(|| session.signed(&group, &values)).map_err(err)?;
            }
            let (made, passed) = session.attempts();
            meter.attempts(made, passed);
            if let Some(signature) = signature {
                break signature;
            }
        };
        stock::assert_verifies(group.public_key(), b"", &message, &signature);
        meter.signed();
        last = (message, signature);
    }
    Ok(Made { pk: group.public_key().to_vec(), ctx: Vec::new(), message: last.0, signature: last.1 })
}
