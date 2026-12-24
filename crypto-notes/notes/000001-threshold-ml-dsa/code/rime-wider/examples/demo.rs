//! Key generation with no dealer makes a key of a row, and signer sets of T among N parties sign until stock ML-DSA-65
//! verifiers accept. cargo run --release -p rime-wider --example demo [T N [FAMILY [groups]]]: the ramp's rows are 7 of
//! 10, 9 of 13 and 13 of 19 (17 of 25 keeps 735,471 pieces of 11 KB a party, 8.3 GB, and its key check would
//! take about four days a party, so only the bench runs it, dealt and checked on one set, two at one party),
//! with FAMILY 0; the family of 30,000 holder sets at 17 of 25 is FAMILY 30000 (about 100 minutes a party).
//! Group estimates are 3 10 0 groups, 3 25 0 groups and 3 64 0 groups (FAMILY stays 0: the family of groups belongs to
//! the row). On 5 25 0 groups key generation has not run: by count a party needs 2.3 GB and 30 to 160 times
//! the minute that it needs at 3 of 64. Six parties load a dealt key in tests/largest_groups.rs, at a peak of
//! 1.8 GB each.
use harness::meter::all;
use harness::seed::Seeds;
use harness::{Meter, Phase, Silence, To, stock};
use rime_wider::{Abort, Group, Heard, KeyGen, Name, Next, Parties, Relay, Row, Session, Signer};
use std::sync::atomic::{AtomicU64, Ordering};

/// The attempts whose summed responses were tried against the format, over all sessions of this process.
pub static TRIED: AtomicU64 = AtomicU64::new(0);

/// The name of a refusal.
pub fn err(e: Abort) -> String {
    format!("{e:?}")
}

/// Why a reply is missing.
pub fn silent(e: (usize, Silence<Abort>)) -> String {
    match e.1 {
        Silence::Aborted(a) => err(a),
        Silence::Dropped => "Dropped".to_string(),
    }
}

/// Key generation with no dealer. The parties agree on a description that lists their keys, then run eight rounds
/// through the coordinator, which at last delivers the signatures of round 8. It gives the group and all parties, or
/// the refusal of the run; a run fails if one share fails the key check, and then the parties run again with fresh
/// bytes.
pub fn keygen(meter: &mut Meter, row: &Row, seeds: Seeds, run: u64) -> Result<(Group, Vec<Signer>), String> {
    let n = row.parties();
    let everyone: Vec<usize> = (0..n).collect();
    let own: Vec<[u8; 64]> = (0..n).map(|i| seeds.get("party", i, 0)).collect();
    // The description reaches all parties over a channel that they trust; it lists each party's keys.
    let enrolments: Vec<Vec<u8>> = own.iter().map(rime_wider::enrol).collect();
    let description = rime_wider::describe(row, &enrolments).map_err(err)?;
    meter.begin(Phase::Keygen);
    let mut relay = meter.coordinator(|| Relay::new(&description)).map_err(err)?;
    let moves = meter.round_by_value(&everyone, vec![(); n], To::All(&[]), |i, (), _| {
        KeyGen::start(&own[i], i as u16 + 1, &description, &seeds.get("run", i, run))
    });
    let (mut states, mut values): (Vec<KeyGen>, Vec<Vec<u8>>) =
        all(moves).map_err(silent)?.into_iter().unzip();
    for _ in 1..8 {
        let reply = meter.coordinator(|| relay.round(&values)).map_err(err)?;
        let moves =
            meter.round_by_value(&everyone, states, To::All(&reply), |_, k, m| match ran(k.on_reply(m))? {
                Next::Send(k, e) => Ok((*k, e)),
                Next::Done(..) => Err(Abort::Refused),
            });
        (states, values) = all(moves).map_err(silent)?.into_iter().unzip();
    }
    // The last delivery needs no reply, so it is no round.
    let reply = meter.coordinator(|| relay.round(&values)).map_err(err)?;
    let done =
        meter.deliver_by_value(&everyone, states, To::All(&reply), |_, k, m| match ran(k.on_reply(m))? {
            Next::Done(p, record, certificate) => Ok((p, record, certificate)),
            Next::Send(..) => Err(Abort::Refused),
        });
    let (mut parties, mut records, mut certificate) = (Vec::new(), Vec::new(), Vec::new());
    for (p, record, c) in all(done).map_err(silent)? {
        parties.push(*p);
        records.push(record);
        certificate = c;
    }
    if records.iter().any(|r| *r != records[0]) {
        return Err("the parties hold different records".to_string());
    }
    // A party of a generated key also keeps the certificate, the description and its count of runs.
    meter.store(kept(&parties, &records[0]) + certificate.len() + description.len() + 8);
    // A relying party that holds the description checks the record and its certificate.
    let g = meter
        .coordinator(|| rime_wider::check_record(&description, &records[0], &certificate))
        .map_err(err)?;
    Ok((g, parties))
}

/// The number of sets of k among n.
fn choose(n: usize, k: usize) -> usize {
    if k > n { 0 } else { (0..k.min(n - k)).fold(1, |c, a| c * (n - a) / (a + 1)) }
}

/// Whether the row is one of the ramp.
fn ramp(row: &Row) -> bool {
    row.corrupt() + 1 < row.signers()
}

/// The bytes of a group in memory: its fixed part with the expanded key, then the key's bytes, the fraction, the
/// digests, the holder sets, t0, the tables of steering, and the row's table or its size of groups.
pub fn tables(row: &Row) -> usize {
    let (t, n) = (row.signers(), row.parties());
    let holders = if row.family() == 0 { choose(n, t - 1) } else { row.family() };
    let cells = if (t, n) == (7, 10) { 20 } else { 10 };
    let test = if ramp(row) { 8 * (20 * cells + 2) } else { 48 };
    size_of::<Group>() + 1952 + 1024 * 5 + 64 * n + 8 * holders + 1024 * 6 + 4864 * 6 + test
}

/// The bytes that the busiest party keeps: its seed, its count of sessions, its secrets and its group as they lie in
/// memory, and the record.
fn kept(parties: &[Signer], record: &[u8]) -> usize {
    let secrets = parties.iter().map(Signer::stored).max().unwrap_or(0);
    64 + 8 + secrets + tables(parties[0].group().row()) + record.len()
}

/// The bytes of a state after Commit: gid, party, token, nonces, seed, digest and name.
pub fn waiting(row: &Row) -> usize {
    64 + 2 + 64 + 11 * 1024 * row.attempts() + 48 + 64 + 16
}

/// The bytes that the busiest party sends, and that each party receives, in the eight rounds of key generation on a
/// row with all holder sets. The least holder of a piece deals its seed to the others.
pub fn keygen_bytes(row: &Row) -> (usize, usize) {
    let (n, g) = (row.parties(), row.parties() - row.signers() + 1);
    let opening = if ramp(row) { 3520 + 4416 } else { 4416 };
    let alike = 64 + 1568 * (n - 1) + 64 * choose(n - 1, g - 1) + 32 + 64 + opening + 32 + 8 * 4627;
    let dealt = |j: usize| 32 * (g - 1) * choose(n - j, g - 1);
    (alike + dealt(1), (1..=n).map(|j| alike + dealt(j)).sum())
}

/// Key generation by a dealer, which stands in for the rounds above. It gives the group and all parties.
pub fn keygen_dealt(
    meter: &mut Meter,
    row: &Row,
    seeds: Seeds,
    run: u64,
) -> Result<(Group, Vec<Signer>), String> {
    let n = row.parties();
    let everyone: Vec<usize> = (0..n).collect();
    let mut own: Vec<[u8; 64]> = (0..n).map(|i| seeds.get("party", i, run)).collect();
    meter.begin(Phase::Keygen);
    let keys = meter.round(&everyone, &mut own, To::All(&[]), |_, s, _| Ok::<_, Abort>(rime_wider::enrol(s)));
    let keys = all(keys).map_err(silent)?;
    let dealt = meter.coordinator(|| rime_wider::deal(row, &keys, &seeds.get("dealer", 0, run)));
    let (record, parcels) = dealt.map_err(err)?;
    // The enrolments that the parties trust reach them over a channel that they trust, and so does the record, so a
    // party compares the record's origin with the list that it trusts, not with the list that the network carried.
    let trusted: Vec<Vec<u8>> = own.iter().map(rime_wider::enrol).collect();
    let sent: Vec<Vec<u8>> = parcels.iter().map(|p| [&record[..], p].concat()).collect();
    let loaded =
        meter.deliver(&everyone, &mut own, To::Each(&sent), |i, s, m| match m.strip_prefix(&record[..]) {
            Some(parcel) => Signer::load(row, s, i as u16 + 1, &record, &trusted, parcel),
            None => Err(Abort::Coordinator),
        });
    let parties = all(loaded).map_err(silent)?;
    meter.store(kept(&parties, &record));
    Ok((meter.coordinator(|| Group::read(&record)).map_err(err)?, parties))
}

/// Key generation, run again with new fresh bytes while a share fails the key check, up to ten runs. It gives the
/// group, the parties and the number of runs.
pub fn keygen_until(meter: &mut Meter, row: &Row, seeds: Seeds) -> Result<(Group, Vec<Signer>, u64), String> {
    let mut last = String::new();
    for run in 0..10 {
        match keygen(meter, row, seeds, run) {
            Ok((g, parties)) => return Ok((g, parties, run + 1)),
            Err(e) if e == "Check" => last = e,
            Err(e) => return Err(e),
        }
    }
    Err(format!("ten runs of key generation failed, the last with {last}"))
}

/// A dealt key: the group, the parties, and what party 1 needs to load again.
pub struct Dealt {
    /// The group.
    pub group: Group,
    /// All parties.
    pub parties: Vec<Signer>,
    seed: [u8; 64],
    record: Vec<u8>,
    trusted: Vec<Vec<u8>>,
    parcel: Vec<u8>,
}

impl Dealt {
    /// Loads party 1 again with a second signer set, so that it keeps all its pieces, as a party from Load does.
    pub fn keep_pieces(&mut self, meter: &mut Meter) -> Result<(), String> {
        let row = self.group.row();
        let sets = [signer_set(row, 0), signer_set(row, row.parties() - 1)];
        let load = rime_wider::parts::load_checking;
        self.parties[0] =
            load(row, &self.seed, 1, &self.record, &self.trusted, &self.parcel, &sets).map_err(err)?;
        meter.store(kept(&self.parties, &self.record));
        Ok(())
    }
}

/// Key generation by a dealer in which each party runs the key check on the listed signer sets alone, for measuring
/// signing at sizes where the check over every set takes hours (rime_wider::parts::load_checking).
pub fn keygen_checking(
    meter: &mut Meter,
    row: &Row,
    seeds: Seeds,
    run: u64,
    sets: &[Parties],
) -> Result<Dealt, String> {
    let n = row.parties();
    let everyone: Vec<usize> = (0..n).collect();
    let mut own: Vec<[u8; 64]> = (0..n).map(|i| seeds.get("party", i, run)).collect();
    meter.begin(Phase::Keygen);
    let keys = meter.round(&everyone, &mut own, To::All(&[]), |_, s, _| Ok::<_, Abort>(rime_wider::enrol(s)));
    let keys = all(keys).map_err(silent)?;
    let dealt = meter.coordinator(|| rime_wider::deal(row, &keys, &seeds.get("dealer", 0, run)));
    let (record, parcels) = dealt.map_err(err)?;
    let trusted: Vec<Vec<u8>> = own.iter().map(rime_wider::enrol).collect();
    let sent: Vec<Vec<u8>> = parcels.iter().map(|p| [&record[..], p].concat()).collect();
    let loaded =
        meter.deliver(&everyone, &mut own, To::Each(&sent), |i, s, m| match m.strip_prefix(&record[..]) {
            Some(parcel) => {
                // A party checks the sets that hold it; one outside all of them checks a quorum of its own, i and
                // the first T - 1 other parties, and never signs.
                let p = 1u64 << i;
                let mut mine: Vec<Parties> = sets.iter().copied().filter(|s| s & p != 0).collect();
                if mine.is_empty() {
                    let others = (0..n).filter(|&j| j != i).take(row.signers() - 1);
                    mine.push(others.fold(p, |s, j| s | 1u64 << j));
                }
                rime_wider::parts::load_checking(row, s, i as u16 + 1, &record, &trusted, parcel, &mine)
            }
            None => Err(Abort::Coordinator),
        });
    let parties = all(loaded).map_err(silent)?;
    // A party that streamed its pieces for one set keeps a cached share, not what a party from Load keeps.
    if !parties.iter().any(Signer::cached) {
        meter.store(kept(&parties, &record));
    }
    let group = meter.coordinator(|| Group::read(&record)).map_err(err)?;
    Ok(Dealt { group, parties, seed: own[0], record, trusted, parcel: parcels[0].clone() })
}

/// The members of a signer set, from 0.
pub fn places(s: Parties) -> Vec<usize> {
    (0..64).filter(|b| (s >> b) & 1 == 1).collect()
}

/// One session of the signer set s on a message that they approve. It gives the signature, or None if no attempt
/// passes.
pub fn session(
    meter: &mut Meter,
    g: &Group,
    parties: &[Signer],
    s: Parties,
    message: &[u8],
    fresh: impl Fn(usize) -> [u8; 48] + Sync,
) -> Result<Option<Vec<u8>>, String> {
    session_on(meter, g, parties, s, message, |_| message, fresh)
}

/// The result of a step. This host has no other message to give, so it drops what comes back. A real host keeps it,
/// since a dropped run loses its share.
pub fn ran<S, T>(heard: Result<Heard<S, T>, Abort>) -> Result<T, Abort> {
    match heard? {
        Heard::Done(x) => Ok(x),
        Heard::Back(_, why) => Err(why),
    }
}

/// One session in which the coordinator wants the message, and party i approves approved(i).
pub fn session_on<'a>(
    meter: &mut Meter,
    g: &Group,
    parties: &[Signer],
    s: Parties,
    message: &[u8],
    approved: impl Fn(usize) -> &'a [u8] + Sync,
    fresh: impl Fn(usize) -> [u8; 48] + Sync,
) -> Result<Option<Vec<u8>>, String> {
    session_in(meter, false, g, parties, s, message, approved, fresh)
}

/// Begins the steps that need no message. In a repeat the message waits for them, so they count as online.
pub fn ahead(meter: &mut Meter, repeat: bool) {
    if repeat {
        meter.restart(Phase::Offline);
        meter.book(Phase::Online);
    } else {
        meter.begin(Phase::Offline);
    }
}

/// The same, as the first session on the message or as a repeat.
fn session_in<'a>(
    meter: &mut Meter,
    repeat: bool,
    g: &Group,
    parties: &[Signer],
    s: Parties,
    message: &[u8],
    approved: impl Fn(usize) -> &'a [u8] + Sync,
    fresh: impl Fn(usize) -> [u8; 48] + Sync,
) -> Result<Option<Vec<u8>>, String> {
    let signers = places(s);
    ahead(meter, repeat);
    // The coordinator gives each session a name of its own.
    let name: Name = ct::open(fresh(99))[..16].try_into().unwrap();
    let request = meter.coordinator(|| Session::ask(g, &name));
    let moves = meter.round_by_value(&signers, vec![(); signers.len()], To::All(&request), |i, (), m| {
        parties[i].on_commit(m, &fresh(i))
    });
    let (states, values): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
    let mut session = meter.coordinator(|| Session::committed(g, s, &name, &values)).map_err(err)?;
    meter.begin(Phase::Online);
    let request = meter.coordinator(|| session.reveal(g, b"", message)).map_err(err)?;
    let moves = meter.round_by_value(&signers, states, To::All(&request), |i, c, m| {
        ran(parties[i].on_reveal(c, m, b"", approved(i)))
    });
    let (states, values): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
    let request = meter.coordinator(|| session.revealed(g, &values)).map_err(err)?;
    let moves =
        meter.round_by_value(&signers, states, To::All(&request), |i, r, m| ran(parties[i].on_flag(r, m)));
    let (states, values): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
    let request = meter.coordinator(|| session.flagged(g, &values)).map_err(err)?;
    meter.attempts(g.row().attempts() as u64, session.passed());
    let Some(request) = request else { return Ok(None) };
    let moves = meter.round_by_value(&signers, states, To::All(&request), |i, f, m| {
        Ok::<_, Abort>(((), ran(parties[i].on_respond(f, m))?))
    });
    let values: Vec<Vec<u8>> = all(moves).map_err(silent)?.into_iter().map(|x| x.1).collect();
    let signature = meter.coordinator(|| session.responded(g, &values)).map_err(err)?;
    TRIED.fetch_add(session.tried(), Ordering::Relaxed);
    Ok(signature)
}

/// The signer set of number k: T parties from party k mod N on, cyclically.
pub fn signer_set(row: &Row, k: usize) -> Parties {
    let (t, n) = (row.signers(), row.parties());
    (0..t).map(|a| 1u64 << ((k + a) % n)).sum()
}

/// Key generation, then sessions until each message has a signature, each from another signer set. It gives the
/// public key.
pub fn run(meter: &mut Meter, row: &Row, signatures: u64, seeds: Seeds) -> Result<Vec<u8>, String> {
    let (g, parties, _) = keygen_until(meter, row, seeds)?;
    sign_all(meter, row, &g, &parties, signatures, seeds, true)
}

/// Key generation, then every signature from one signer set, so that its busiest party signs each: the bench's form,
/// since a party's bytes and time are read per signature that it signs.
pub fn run_one_set(meter: &mut Meter, row: &Row, signatures: u64, seeds: Seeds) -> Result<Vec<u8>, String> {
    let (g, parties, _) = keygen_until(meter, row, seeds)?;
    sign_all(meter, row, &g, &parties, signatures, seeds, false)
}

/// The bench's form on a dealer's key whose shares passed the key check on the one signer set of the signatures alone.
pub fn run_checking(meter: &mut Meter, row: &Row, signatures: u64, seeds: Seeds) -> Result<Dealt, String> {
    let sets: Vec<Parties> = vec![signer_set(row, 0)];
    let mut last = String::new();
    for run in 0..10 {
        match keygen_checking(meter, row, seeds, run, &sets) {
            Ok(d) => return sign_all(meter, row, &d.group, &d.parties, signatures, seeds, false).map(|_| d),
            Err(e) if e == "Check" => last = e,
            Err(e) => return Err(e),
        }
    }
    Err(format!("ten runs of key generation failed, the last with {last}"))
}

/// Sessions until each message has a signature: message k from set k if rotate, else each from set 0. One Commit
/// stands ready ahead of each message.
pub fn sign_all(
    meter: &mut Meter,
    row: &Row,
    g: &Group,
    parties: &[Signer],
    signatures: u64,
    seeds: Seeds,
    rotate: bool,
) -> Result<Vec<u8>, String> {
    let mut number = 0;
    for count in 0..signatures {
        let message = format!("message {count}").into_bytes();
        let s = signer_set(row, if rotate { count as usize } else { 0 });
        // Forty sessions in a row fail with chance under 2^-50.
        let mut sessions = (0..40).map(|k| {
            number += 1;
            session_in(meter, k > 0, g, parties, s, &message, |_| &message, |i| seeds.get("fresh", i, number))
        });
        let signature = sessions.find_map(Result::transpose).ok_or("no signature")??;
        stock::assert_verifies(g.public_key(), b"", &message, &signature);
        meter.signed();
    }
    Ok(g.public_key().to_vec())
}

/// The row that the arguments of the command name.
pub fn row_of_arguments() -> Row {
    let args: Vec<String> = std::env::args().collect();
    let t = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(9);
    let n = args.get(2).and_then(|x| x.parse().ok()).unwrap_or(13);
    let family = args.get(3).and_then(|x| x.parse().ok()).unwrap_or(0);
    let groups = args.get(4).is_some_and(|x| x == "groups");
    let row = if groups { Row::find_form(2, t, n, family, false) } else { Row::find(t, n, family) };
    let Some(row) = row else {
        eprintln!(
            "No such row. The ramp has 7 10, 9 13, 13 19, 17 25 and 17 25 30000; group estimates have 3 10 0 groups, \
             3 25 0 groups, 3 64 0 groups and 5 25 0 groups. The head of examples/demo.rs says which are too large to run."
        );
        std::process::exit(2);
    };
    row
}

#[allow(dead_code)]
fn main() {
    let row = row_of_arguments();
    let (t, n) = (row.signers(), row.parties());
    let pk = run(&mut Meter::new(n), &row, 2, Seeds::Fresh).unwrap();
    println!(
        "{n} parties hold a key of {} bytes; two signer sets of {t}, each with at most {} corrupt, made signatures that \
         stock verifiers accept.",
        pk.len(),
        row.corrupt()
    );
}
