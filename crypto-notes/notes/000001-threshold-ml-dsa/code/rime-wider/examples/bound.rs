//! The same as the demo, for a key with bound sessions. cargo run --release -p rime-wider --example bound [T N [FAMILY
//! [groups]]], with the rows of the demo.
#[allow(dead_code)]
#[path = "demo.rs"]
pub mod demo;

use demo::{TRIED, err, places, ran, signer_set, silent};
use harness::meter::all;
use harness::seed::Seeds;
use harness::{Meter, Phase, To, stock};
use rime_wider::bound::{self, Group, KeyGen, Next, Offered, Session, Signer};
use rime_wider::{Abort, HEAD, Name, Parties, Row};
use std::sync::atomic::Ordering;

/// The bytes that the busiest party keeps: its seed, its count of sessions, its secrets and its group as they lie in
/// memory, the record, and the offer that it holds for the next session (gid, party, secret, handle and name).
fn kept(row: &Row, parties: &[Signer], record: &[u8]) -> usize {
    let offer = 64 + 2 + 64 + 48 + 16;
    let secrets = parties.iter().map(Signer::stored).max().unwrap_or(0);
    64 + 8 + secrets + demo::tables(row) + record.len() + offer
}

/// The bytes of a state after Commit, which also holds its set, the members and their handles.
pub fn waiting(row: &Row) -> usize {
    demo::waiting(row) + 8 + (2 + 48) * row.signers()
}

/// Key generation with no dealer, on a description that names the option.
pub fn keygen(meter: &mut Meter, row: &Row, seeds: Seeds, run: u64) -> Result<(Group, Vec<Signer>), String> {
    let n = row.parties();
    let everyone: Vec<usize> = (0..n).collect();
    let own: Vec<[u8; 64]> = (0..n).map(|i| seeds.get("party", i, 0)).collect();
    let enrolments: Vec<Vec<u8>> = own.iter().map(rime_wider::enrol).collect();
    let description = bound::describe(row, &enrolments).map_err(err)?;
    meter.begin(Phase::Keygen);
    let mut relay = meter.coordinator(|| bound::relay(&description)).map_err(err)?;
    let moves = meter.round_by_value(&everyone, vec![(); n], To::All(&[]), |i, (), _| {
        KeyGen::start(&own[i], i as u16 + 1, &description, &seeds.get("run", i, run))
    });
    let (mut states, mut values): (Vec<KeyGen>, Vec<Vec<u8>>) =
        all(moves).map_err(silent)?.into_iter().unzip();
    for _ in 1..8 {
        let reply = meter.coordinator(|| relay.round(&values)).map_err(err)?;
        let step = |_, k: KeyGen, m: &[u8]| match ran(k.on_reply(m))? {
            Next::Send(k, e) => Ok((*k, e)),
            Next::Done(..) => Err(Abort::Refused),
        };
        let moves = meter.round_by_value(&everyone, states, To::All(&reply), step);
        (states, values) = all(moves).map_err(silent)?.into_iter().unzip();
    }
    let reply = meter.coordinator(|| relay.round(&values)).map_err(err)?;
    let last = |_, k: KeyGen, m: &[u8]| match ran(k.on_reply(m))? {
        Next::Done(p, record, certificate) => Ok((p, record, certificate)),
        Next::Send(..) => Err(Abort::Refused),
    };
    let done = all(meter.deliver_by_value(&everyone, states, To::All(&reply), last)).map_err(silent)?;
    let (record, certificate) = (done[0].1.clone(), done[0].2.clone());
    if done.iter().any(|x| x.1 != record) {
        return Err("the parties hold different records".to_string());
    }
    let parties: Vec<Signer> = done.into_iter().map(|x| *x.0).collect();
    meter.store(kept(row, &parties, &record) + certificate.len() + description.len() + 8);
    let g = meter.coordinator(|| bound::check_record(&description, &record, &certificate)).map_err(err)?;
    Ok((g, parties))
}

/// Key generation by a dealer. With a signer set, each party runs the key check on one set alone, for measuring: on
/// this set, or on a quorum of its own if it lies outside.
pub fn keygen_dealt(
    meter: &mut Meter,
    row: &Row,
    seeds: Seeds,
    run: u64,
    only: Option<Parties>,
) -> Result<(Group, Vec<Signer>), String> {
    let n = row.parties();
    let everyone: Vec<usize> = (0..n).collect();
    let mut own: Vec<[u8; 64]> = (0..n).map(|i| seeds.get("party", i, run)).collect();
    meter.begin(Phase::Keygen);
    let keys = meter.round(&everyone, &mut own, To::All(&[]), |_, s, _| Ok::<_, Abort>(rime_wider::enrol(s)));
    let keys = all(keys).map_err(silent)?;
    let dealt = meter.coordinator(|| bound::deal(row, &keys, &seeds.get("dealer", 0, run)));
    let (record, parcels) = dealt.map_err(err)?;
    let trusted: Vec<Vec<u8>> = own.iter().map(rime_wider::enrol).collect();
    let sent: Vec<Vec<u8>> = parcels.iter().map(|p| [&record[..], p].concat()).collect();
    let load = |i: usize, seed: &mut [u8; 64], m: &[u8]| {
        let parcel = m.strip_prefix(&record[..]).ok_or(Abort::Coordinator)?;
        let Some(s) = only else { return Signer::load(row, seed, i as u16 + 1, &record, &trusted, parcel) };
        let others = (0..n).filter(|&j| j != i).take(row.signers() - 1);
        let mine = if s >> i & 1 == 1 { s } else { others.fold(1 << i, |s, j| s | 1 << j) };
        Signer::load_checking(row, seed, i as u16 + 1, &record, &trusted, parcel, mine)
    };
    let parties = all(meter.deliver(&everyone, &mut own, To::Each(&sent), load)).map_err(silent)?;
    if !parties.iter().any(Signer::cached) {
        meter.store(kept(row, &parties, &record));
    }
    Ok((meter.coordinator(|| Group::read(&record)).map_err(err)?, parties))
}

/// A key from up to ten runs, since a share can fail the key check.
pub fn until(
    mut run: impl FnMut(u64) -> Result<(Group, Vec<Signer>), String>,
) -> Result<(Group, Vec<Signer>), String> {
    let refused = |x: &Result<_, String>| matches!(x, Err(e) if e == "Check");
    (0..10).map(&mut run).find(|x| !refused(x)).unwrap_or(Err("ten runs failed the key check".to_string()))
}

/// The offers of a signer set under one name, with the replies that carry their handles.
pub struct Offers {
    name: Name,
    states: Vec<Offered>,
    values: Vec<Vec<u8>>,
}

/// The name of a session, which the coordinator gives to it alone.
fn name(fresh: &impl Fn(usize) -> [u8; 48]) -> Name {
    ct::open(fresh(99))[..16].try_into().unwrap()
}

/// Offer in a round of its own, as before the first session of a signer set.
pub fn offer(
    meter: &mut Meter,
    g: &Group,
    parties: &[Signer],
    s: Parties,
    fresh: impl Fn(usize) -> [u8; 48] + Sync,
) -> Result<Offers, String> {
    let (signers, name) = (places(s), name(&fresh));
    meter.begin(Phase::Offline);
    let request = meter.coordinator(|| Session::ask(g, &name));
    let moves = meter.round_by_value(&signers, vec![(); signers.len()], To::All(&request), |i, (), m| {
        parties[i].on_offer(m, &fresh(i))
    });
    let (states, values) = all(moves).map_err(silent)?.into_iter().unzip();
    Ok(Offers { name, states, values })
}

/// One session on these offers, in which party i approves approved(i). The Offer for the next session of the set travels
/// beside Commit, at the end of each message. It gives the signature, if an attempt passes, and the next offers.
pub fn session<'a>(
    meter: &mut Meter,
    g: &Group,
    parties: &[Signer],
    s: Parties,
    offers: Offers,
    message: &[u8],
    approved: impl Fn(usize) -> &'a [u8] + Sync,
    fresh: impl Fn(usize) -> [u8; 48] + Sync,
) -> Result<(Option<Vec<u8>>, Offers), String> {
    session_in(meter, false, g, parties, s, offers, message, approved, fresh)
}

/// The same, as the first session on the message or as a repeat.
fn session_in<'a>(
    meter: &mut Meter,
    repeat: bool,
    g: &Group,
    parties: &[Signer],
    s: Parties,
    offers: Offers,
    message: &[u8],
    approved: impl Fn(usize) -> &'a [u8] + Sync,
    fresh: impl Fn(usize) -> [u8; 48] + Sync,
) -> Result<(Option<Vec<u8>>, Offers), String> {
    let (signers, next) = (places(s), name(&fresh));
    demo::ahead(meter, repeat);
    let opened = meter.coordinator(|| Session::offered(g, s, &offers.name, &offers.values));
    let (mut session, mut request) = opened.map_err(err)?;
    request.extend(meter.coordinator(|| Session::ask(g, &next)));
    let moves = meter.round_by_value(&signers, offers.states, To::All(&request), |i, o, m| {
        let (first, second) = m.split_at(m.len().min(HEAD + 8 + 48 * signers.len()));
        let (later, handle) = parties[i].on_offer(second, &fresh(i))?;
        let (c, out) = ran(parties[i].on_commit(o, first, &fresh(100 + i)))?;
        Ok::<_, Abort>(((c, later), [out, handle].concat()))
    });
    let (both, mut values): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
    let (states, later): (Vec<_>, Vec<_>) = both.into_iter().unzip();
    // The second reply begins with its own head. Where it is missing, the next session finds silence.
    let cut = |(v, i): (&mut Vec<u8>, &usize)| {
        let (at, head) = (v.len().saturating_sub(HEAD + 48), [&[0, *i as u8 + 1, 0][..], &next].concat());
        if v[at..].starts_with(&head) { v.split_off(at) } else { Vec::new() }
    };
    let handles = values.iter_mut().zip(&signers).map(cut).collect();
    let offers = Offers { name: next, states: later, values: handles };
    meter.coordinator(|| session.committed(g, &values)).map_err(err)?;
    meter.begin(Phase::Online);
    let request = meter.coordinator(|| session.reveal(g, b"", message)).map_err(err)?;
    let moves = meter.round_by_value(&signers, states, To::All(&request), |i, c, m| {
        ran(parties[i].on_reveal(c, m, b"", approved(i)))
    });
    let (states, values): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
    let requests = meter.coordinator(|| session.revealed(g, &values)).map_err(err)?;
    let moves =
        meter.round_by_value(&signers, states, To::Each(&requests), |i, r, m| ran(parties[i].on_flag(r, m)));
    let (states, values): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
    let request = meter.coordinator(|| session.flagged(g, &values)).map_err(err)?;
    meter.attempts(g.row().attempts() as u64, session.passed());
    let Some(request) = request else { return Ok((None, offers)) };
    let moves = meter.round_by_value(&signers, states, To::All(&request), |i, f, m| {
        Ok::<_, Abort>(((), ran(parties[i].on_respond(f, m))?))
    });
    let values: Vec<Vec<u8>> = all(moves).map_err(silent)?.into_iter().map(|x| x.1).collect();
    let signature = meter.coordinator(|| session.responded(g, &values)).map_err(err)?;
    TRIED.fetch_add(session.tried(), Ordering::Relaxed);
    Ok((signature, offers))
}

/// Sessions of the signer set s until each of count messages has a signature. It gives the last one.
pub fn sign(
    meter: &mut Meter,
    g: &Group,
    parties: &[Signer],
    s: Parties,
    count: u64,
    seeds: Seeds,
) -> Result<Vec<u8>, String> {
    let (mut number, mut last) = (s << 24, Vec::new());
    let mut offers = offer(meter, g, parties, s, |i| seeds.get("fresh", i, number))?;
    for k in 0..count {
        let (message, mut found) = (format!("message {k}").into_bytes(), None);
        // Forty sessions in a row fail with chance under 2^-50.
        for turn in 0..40 {
            number += 1;
            let fresh = |i| seeds.get("fresh", i, number);
            (found, offers) =
                session_in(meter, turn > 0, g, parties, s, offers, &message, |_| &message, fresh)?;
            if found.is_some() {
                break;
            }
        }
        last = found.ok_or("no signature")?;
        stock::assert_verifies(g.public_key(), b"", &message, &last);
        meter.signed();
    }
    Ok(last)
}

/// Key generation, then one signature from each of the first sets of the demo's list. It gives the public key.
pub fn run(meter: &mut Meter, row: &Row, sets: usize, seeds: Seeds) -> Result<Vec<u8>, String> {
    let (g, parties) = until(|r| keygen(meter, row, seeds, r))?;
    for k in 0..sets {
        sign(meter, &g, &parties, signer_set(row, k), 1, seeds)?;
    }
    Ok(g.public_key().to_vec())
}

#[allow(dead_code)]
fn main() {
    let row = demo::row_of_arguments();
    let pk = run(&mut Meter::new(row.parties()), &row, 2, Seeds::Fresh).unwrap();
    println!(
        "{} parties hold a key of {} bytes; two signer sets of {} made signatures in bound sessions that stock verifiers \
         accept.",
        row.parties(),
        pk.len(),
        row.signers()
    );
}
