//! A dealer makes a key, and all parties sign until stock ML-DSA-65 verifiers accept.
//! cargo run --release -p all-live --example demo [narrow | stock [T N]]
use all_live::{Abort, Committed, Group, HEAD, Pieces, Row, Session, Signer};
use harness::meter::all;
use harness::seed::Seeds;
use harness::{Meter, Phase, Silence, To, stock};
use std::collections::VecDeque;

fn err(e: Abort) -> String {
    format!("{e:?}")
}

fn silent(e: (usize, Silence<Abort>)) -> String {
    match e.1 {
        Silence::Aborted(a) => err(a),
        Silence::Dropped => "Dropped".to_string(),
    }
}

/// Key generation. The coordinator's part is the dealer's. It gives the group and all parties.
pub fn keygen(
    meter: &mut Meter,
    kind: Pieces,
    t: usize,
    n: usize,
    seeds: Seeds,
) -> Result<(Group, Vec<Signer>), String> {
    let row = Row::find(kind, t as u16, n as u16).ok_or("no row")?;
    let everyone: Vec<usize> = (0..n).collect();
    let mut own: Vec<[u8; 64]> = (0..n).map(|i| seeds.get("party", i, 0)).collect();
    meter.begin(Phase::Keygen);
    let keys = meter.round(&everyone, &mut own, To::All(&[]), |_, s, _| Ok::<_, Abort>(all_live::enrol(s)));
    let keys = all(keys).map_err(silent)?;
    let dealt = meter.coordinator(|| all_live::deal(&row, &keys, &seeds.get("dealer", 0, 0)));
    let (record, parcels) = dealt.map_err(err)?;
    // The record reaches all parties over a channel that they trust, so a party compares it with its own copy.
    let sent: Vec<Vec<u8>> = parcels.iter().map(|p| [&record[..], p].concat()).collect();
    let loaded =
        meter.deliver(&everyone, &mut own, To::Each(&sent), |i, s, m| match m.strip_prefix(&record[..]) {
            Some(parcel) => Signer::load(s, i as u16 + 1, &record, parcel),
            None => Err(Abort::Coordinator),
        });
    // The seed, filed under the names of dealer and deal (32 bytes each here) and the number, then gid, the count of
    // bound sessions, the record and the parcel.
    meter.store(64 + 2 * 32 + 2 + 64 + 8 + sent[0].len());
    let g = meter.coordinator(|| Group::read(&record)).map_err(err)?;
    Ok((g, all(loaded).map_err(silent)?))
}

/// One session on a message that all parties approve. It gives the signature, or None if no attempt passes.
pub fn session(
    meter: &mut Meter,
    g: &Group,
    parties: &[Signer],
    message: &[u8],
    fresh: impl Fn(usize) -> [u8; 48] + Sync,
) -> Result<Option<Vec<u8>>, String> {
    session_on(meter, g, parties, (b"", message), |_| (b"", message), fresh)
}

/// One session in which the coordinator wants the context and message wanted, and party i approves approved(i).
pub fn session_on<'a>(
    meter: &mut Meter,
    g: &Group,
    parties: &[Signer],
    wanted: (&[u8], &[u8]),
    approved: impl Fn(usize) -> (&'a [u8], &'a [u8]) + Sync,
    fresh: impl Fn(usize) -> [u8; 48] + Sync,
) -> Result<Option<Vec<u8>>, String> {
    let ready = commit(meter, Phase::Offline, g, parties, fresh)?;
    finish(meter, g, parties, ready, wanted, approved)
}

/// The states of all parties after Commit, and the coordinator's session on their replies.
pub type Ready = (Vec<Committed>, Session);

/// Commit, which counts in the given phase.
pub fn commit(
    meter: &mut Meter,
    phase: Phase,
    g: &Group,
    parties: &[Signer],
    fresh: impl Fn(usize) -> [u8; 48] + Sync,
) -> Result<Ready, String> {
    let everyone: Vec<usize> = (0..parties.len()).collect();
    meter.begin(phase);
    // The coordinator draws the request of Commit afresh. It takes the place after the last party.
    let call: [u8; HEAD] = ct::open(fresh(parties.len())[..HEAD].try_into().unwrap());
    let moves = meter.round_by_value(&everyone, vec![(); parties.len()], To::All(&call), |i, (), m| {
        parties[i].commit(m, &fresh(i))
    });
    let (states, values): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
    Ok((states, meter.coordinator(|| Session::committed(g, &call, &values)).map_err(err)?))
}

/// Reveal, Flag and Respond.
pub fn finish<'a>(
    meter: &mut Meter,
    g: &Group,
    parties: &[Signer],
    (states, mut s): Ready,
    wanted: (&[u8], &[u8]),
    approved: impl Fn(usize) -> (&'a [u8], &'a [u8]) + Sync,
) -> Result<Option<Vec<u8>>, String> {
    let everyone: Vec<usize> = (0..parties.len()).collect();
    meter.begin(Phase::Online);
    let request = meter.coordinator(|| s.reveal(g, wanted.0, wanted.1)).map_err(err)?;
    let moves = meter.round_by_value(&everyone, states, To::All(&request), |i, c, m| {
        let (ctx, message) = approved(i);
        parties[i].reveal(c, m, ctx, message)
    });
    let (states, values): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
    let request = meter.coordinator(|| s.revealed(g, &values)).map_err(err)?;
    let moves = meter.round_by_value(&everyone, states, To::All(&request), |i, r, m| parties[i].flag(r, m));
    let (states, values): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
    let request = meter.coordinator(|| s.flagged(g, &values)).map_err(err)?;
    meter.attempts(g.row().attempts() as u64, s.passed());
    let Some(request) = request else { return Ok(None) };
    let moves = meter.round_by_value(&everyone, states, To::All(&request), |i, f, m| {
        Ok::<_, Abort>(((), parties[i].respond(f, m)?))
    });
    let values: Vec<Vec<u8>> = all(moves).map_err(silent)?.into_iter().map(|x| x.1).collect();
    meter.coordinator(|| s.responded(g, &values)).map_err(err)
}

/// Key generation, then sessions until each message has a signature. It gives the public key.
pub fn run(
    meter: &mut Meter,
    kind: Pieces,
    t: usize,
    n: usize,
    signatures: u64,
    seeds: Seeds,
) -> Result<Vec<u8>, String> {
    let (g, parties) = keygen(meter, kind, t, n, seeds)?;
    let mut number = 0;
    for count in 0..signatures {
        let message = format!("message {count}").into_bytes();
        // Forty sessions in a row fail with chance under 2^-50.
        let mut sessions = (0..40).map(|_| {
            number += 1;
            session(meter, &g, &parties, &message, |i| seeds.get("fresh", i, number))
        });
        let signature = sessions.find_map(Result::transpose).ok_or("no signature")??;
        stock::assert_verifies(g.public_key(), b"", &message, &signature);
        meter.signed();
    }
    Ok(g.public_key().to_vec())
}

/// Bytes that a party holds for one session after Commit: the nonces, then gid, number, token, seed and digest.
pub fn held(row: &Row) -> usize {
    11 * 1024 * row.attempts() + 64 + 2 + 64 + 48 + 64
}

/// Signatures from a stock of committed sessions, which is filled to its size before each of the first messages. If it
/// runs out, the message waits for a Commit, which counts as online. Further messages then use the stock up with no
/// refill, and the run ends when it is empty. It gives the number of waits.
pub fn stocked(
    meter: &mut Meter,
    g: &Group,
    parties: &[Signer],
    (size, messages): (usize, u64),
    fresh: impl Fn(usize, u64) -> [u8; 48] + Sync,
) -> Result<u64, String> {
    let (mut stock, mut number, mut waits) = (VecDeque::new(), 0, 0);
    let mut next = |meter: &mut Meter, phase| {
        number += 1;
        commit(meter, phase, g, parties, |i| fresh(i, number))
    };
    for count in 0.. {
        while count < messages && stock.len() < size {
            stock.push_back(next(meter, Phase::Offline)?);
        }
        let (message, before) = (format!("message {count}").into_bytes(), waits);
        let signature = loop {
            let ready = match stock.pop_front() {
                Some(ready) => ready,
                None if count >= messages => return Ok(waits),
                None if waits == before + 40 => return Err("no signature".to_string()),
                None => {
                    waits += 1;
                    next(meter, Phase::Online)?
                }
            };
            if let Some(signature) = finish(meter, g, parties, ready, (b"", &message), |_| (b"", &message))? {
                break signature;
            }
        };
        meter.signed_stock(g.public_key(), b"", &message, &signature);
    }
    unreachable!()
}

const USAGE: &str = "usage: demo [narrow | stock [T N]], where T of N is a row of its kind: \
narrow 5 of 9 (the default), 7 of 10, 11 of 15, 13 of 19 or 17 of 25; stock 3 of 5, 4 of 7, 5 of 9 or 7 of 10.";

/// The kind and size that the arguments name, if they name a row.
fn chosen(args: &[String]) -> Option<(Pieces, usize, usize)> {
    let kind = match args.first().map(String::as_str) {
        None | Some("narrow") => Pieces::Narrow,
        Some("stock") => Pieces::Stock,
        Some(_) => return None,
    };
    let (t, n): (u16, u16) = match args.len() {
        0 | 1 => (5, 9),
        3 => (args[1].parse().ok()?, args[2].parse().ok()?),
        _ => return None,
    };
    Row::find(kind, t, n)?;
    Some((kind, t.into(), n.into()))
}

#[allow(dead_code)]
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some((kind, t, n)) = chosen(&args) else {
        eprintln!("{USAGE}");
        std::process::exit(2);
    };
    let pk = run(&mut Meter::new(n), kind, t, n, 2, Seeds::Fresh).unwrap();
    println!(
        "{n} parties, of which {} may be corrupt, hold a key of {} bytes and made two signatures that stock verifiers accept.",
        t - 1,
        pk.len()
    );
}
