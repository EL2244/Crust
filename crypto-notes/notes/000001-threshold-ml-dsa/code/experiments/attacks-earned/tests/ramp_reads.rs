//! Rime on a ramp at 7 of 10: what recordings, failed runs and a dealer's records give away. One play also runs at 3 of
//! 10 with group estimates.
//!
//! A read of a lasting seed gives its ML-KEM key. A read of the shared keys of a run, as in a log kept for blame, gives
//! the keys behind the pair keys that the run has formed. Where seeds are missing, a forgery that fails shows that the sum
//! of the others is not the key, and no more.
extern crate self as rime_wider;
include!("common/ramp_source.rs");
#[path = "common/judge.rs"]
mod judge;
#[allow(dead_code)]
#[path = "common/ramp_runs.rs"]
mod runs;

use attacks_earned::source;
use keygen::IDENTITY;
use params::KEM;
use runs::*;

#[track_caller]
fn compare(name: &str, outcomes: &[String]) {
    attacks_earned::compare(name, outcomes, include_str!("../results/ramp-reads.txt"));
}

/// The ciphertext from j to i in an entry of round 1.
fn ciphertext(entry: &[u8], j: Party, i: Party) -> &[u8] {
    let place = usize::from(if i < j { i } else { i - 1 }) - 1;
    &entry[64 + KEM * place..64 + KEM * (place + 1)]
}

fn decaps(seed: &[u8; 64], ct: &[u8]) -> Key {
    *ext::decaps(&hash::sub_seed64(seed, b"kem").0, ct).0
}

/// The log of party i: the shared key of the ciphertext from j, if its run has taken the reply to round 1. The judge
/// tests that this key lies behind the pair key in the run.
fn logged(run: &mut Run, i: Party, j: Party) -> Option<Key> {
    let formed = run.states[usize::from(i) - 1].as_ref()?.pair_key(j);
    let key = |from: Party, to: Party| {
        decaps(&run.seeds[usize::from(to) - 1], ciphertext(&run.past[0][usize::from(from) - 1], from, to))
    };
    let (lo, hi) = (i.min(j), i.max(j));
    assert!(formed == *labels::pair(&run.did(), &run.view(1), lo, hi, &key(lo, hi), &key(hi, lo)).0);
    Some(key(j, i))
}

/// The seeds that a recording shows to a reader of shared keys. shared(j, i) is the key of j's encapsulation to i.
fn unsealed(run: &Run, shared: impl Fn(Party, Party) -> Option<Key>) -> Vec<Option<Key>> {
    let holders = family::holders(&ramp());
    let mut out = vec![None; holders.len()];
    for j in 1..=10 {
        let mut sealed = body(&run.past[1][usize::from(j) - 1]).chunks(32);
        for i in j + 1..=10 {
            let pair = shared(j, i).zip(shared(i, j));
            let pair = pair.map(|(by_j, by_i)| labels::pair(&run.did(), &run.view(1), j, i, &by_j, &by_i));
            for m in
                (0..holders.len()).filter(|&m| sets::members(holders[m])[0] == j && sets::has(holders[m], i))
            {
                let mut seed: Key = sealed.next().unwrap().try_into().unwrap();
                if let Some(pair) = &pair {
                    wipe::xor(&mut seed, &hash::seal(&pair.0, m).0[..]);
                    out[m] = Some(seed);
                }
            }
        }
    }
    out
}

/// A certified key, with all seeds for the judge.
fn live(label: u64, draw: u64) -> (Run, Group, Vec<Option<Key>>) {
    let mut run = Run::start(label, |_| draw);
    run.until(8);
    let mut all = vec![None; 210];
    run.read(1023, &mut all);
    let g = run.until(9).checked().expect("a certified key");
    (run, g, all)
}

fn outcome(g: &Group, read: &[Option<Key>], all: &[Option<Key>]) -> String {
    let right = read.iter().zip(all).filter(|(a, b)| a == b).count();
    format!("{right} of 210 seeds, forgery {}", judge::forges(&g.pk, &key_of(&g.row, &g.salt, read)))
}

#[test]
fn a_recording_and_later_keys_open_the_seeds() {
    // Two keys on one description. The same lasting seeds serve under each.
    let mut out = Vec::new();
    for draw in [0, 1] {
        let (run, g, all) = live(11, draw);
        for read in [0b1, 0b11, 0x7f, 0xff] {
            let shared = |j: Party, i: Party| {
                let ct = ciphertext(&run.past[0][usize::from(j) - 1], j, i);
                sets::has(read, i).then(|| decaps(&run.seeds[usize::from(i) - 1], ct))
            };
            let line = outcome(&g, &unsealed(&run, shared), &all);
            out.push(format!("key {draw}, ML-KEM keys of parties 1 to {}, {line}", sets::size(read)));
        }
    }
    // A thief runs in the places whose seeds it has read, on bytes of its own.
    for stolen in [1, 7] {
        let mut run = Run::start(11, |i| if i < stolen { 9 } else { 2 });
        let mut read = vec![None; 210];
        run.until(8).read((1 << stolen) - 1, &mut read);
        let g = run.until(9).checked().expect("a certified key");
        let forged = judge::forges(&g.pk, &key_of(&g.row, &g.salt, &read));
        let held = read.iter().flatten().count();
        out.push(format!(
            "a thief in {stolen} places of a new run, certified, {held} of 210 seeds, forgery {forged}"
        ));
    }
    compare("recording", &out);
}

#[test]
fn replayed_entries_of_round_1_reach_other_runs() {
    let (run, g, all) = live(12, 0);
    // A side run of party i takes its own new entry beside these entries, and then meets the entries of round 2.
    let side = |i: Party, from: &Run, spoiled: bool| {
        let (mut side, at) = (Run::start(12, |_| 7), usize::from(i) - 1);
        let own = side.entries[at].clone();
        side.entries = from.past[0].clone();
        side.entries[at] = own;
        *side.entries[9].last_mut().unwrap() ^= u8::from(spoiled);
        if !side.deliver(sets::one(i)).is_empty() {
            return None;
        }
        let log: Vec<_> = (1..=10).map(|j| if j == i { None } else { logged(&mut side, i, j) }).collect();
        let own = side.entries[at].clone();
        side.entries = from.past[1].clone();
        side.entries[at] = own;
        Some((log, side.deliver(sets::one(i)) == [(i, Abort::Nobody)]))
    };
    let (other, mut out) = (live(12, 1).0, Vec::new());
    let cases = [
        ("live", &run, 2, false),
        ("live", &run, 8, false),
        ("other", &other, 8, false),
        ("spoiled", &run, 8, true),
    ];
    for (name, from, count, spoiled) in cases {
        let sides: Vec<_> = (1..=count).map(|i| side(i, from, spoiled)).collect();
        let (taken, stopped) =
            (sides.iter().flatten().count(), sides.iter().flatten().filter(|s| s.1).count());
        let shared = |j: Party, i: Party| sides.get(usize::from(i) - 1)?.as_ref()?.0[usize::from(j) - 1];
        let line = outcome(&g, &unsealed(&run, shared), &all);
        out.push(format!(
            "{name} entries, {taken} of {count} side runs take them, {stopped} stop at step 8, {line}"
        ));
    }
    compare("replay", &out);
}

#[test]
fn a_cheater_copies_ciphertexts_of_a_live_run() {
    let ((run, g, all), mut out) = (live(12, 0), Vec::new());
    for copied in [true, false] {
        // Party 10 puts the ciphertexts between parties 1 and 2 of the live run into its entry of a new run.
        let mut side = Run::start(12, |_| 8);
        if copied {
            let mut first = body(&side.entries[9]).to_vec();
            first[64..64 + KEM].copy_from_slice(ciphertext(&run.past[0][1], 2, 1));
            first[64 + KEM..64 + 2 * KEM].copy_from_slice(ciphertext(&run.past[0][0], 1, 2));
            side.entries[9] = side.state(10).resign(first);
        }
        side.until(3);
        let log = [logged(&mut side, 1, 10), logged(&mut side, 2, 10)];
        let line = outcome(
            &g,
            &unsealed(&run, |j, i| if i + j == 3 { log[usize::from(i) - 1] } else { None }),
            &all,
        );
        out.push(format!("copied {copied}, all runs pass step 8, two shared keys give {line}"));
    }
    compare("ciphertexts", &out);
}

/// A dealt key on the enrolments of a label.
fn dealt(row: &Row, label: u64, bytes: u64) -> (Vec<u8>, Vec<Vec<u8>>) {
    deal(row, &enrolled(label).1, &source("dealer", 0, bytes)).unwrap()
}

#[test]
fn a_copied_ciphertext_of_a_parcel_passes_step_8() {
    // The seeds serve a dealer and a description, which the specification bars. Party 2 cheats.
    let (record, parcels) = dealt(&ramp(), 13, 0);
    let (g, mut out) = (Group::read(&record).unwrap(), Vec::new());
    for copied in [true, false] {
        let mut run = Run::start(13, |_| 0);
        if copied {
            let mut first = body(&run.entries[1]).to_vec();
            first[64..64 + KEM].copy_from_slice(&parcels[0][..KEM]);
            run.entries[1] = run.state(2).resign(first);
        }
        run.until(3);
        let shared = logged(&mut run, 1, 2).unwrap();
        let mut seeds = parcels[0][KEM..parcels[0].len() - 32].to_vec();
        wipe::xor(&mut seeds, &hash::parcel_pad(&shared, parcels[0].len() - KEM - 32).0);
        let opens = seeds == party::opened(&g, &run.seeds[0], 1, &parcels[0]).unwrap().0[..];
        out.push(format!("copied {copied}, party 1 passes step 8, its shared key opens its parcel {opens}"));
    }
    compare("parcel", &out);
}

#[test]
fn the_bytes_of_a_dealer_are_the_key() {
    let (record, _) = dealt(&ramp(), 14, 0);
    let g = Group::read(&record).unwrap();
    let others = [dealt(&ramp(), 14, 0).0 == record, dealt(&ramp(), 15, 0).0[69..2021] == record[69..2021]];
    let mut out = vec![format!(
        "the same bytes, the same record {}, on other parties the same key {}",
        others[0], others[1]
    )];
    for bytes in [0, 1] {
        let dk = hash::deal_key(&source("dealer", 0, bytes), &g.row.digest(), &g.origin);
        let seed = |m: usize| Some(hash::deal(&dk.0, 1, m as u64, 32).0[..].try_into().unwrap());
        let forged = judge::forges(&g.pk, &key_of(&g.row, &g.salt, &(0..210).map(seed).collect::<Vec<_>>()));
        out.push(format!("bytes {}, forgery {forged}", ["known", "guessed"][bytes as usize]));
    }
    compare("dealer", &out);
}

/// Sessions until one signs, or the refusal.
fn until_signed(
    g: &Group,
    signers: &[&Signer],
    true_key: &[u8],
    approves: impl Fn(&Signer) -> bool,
) -> String {
    for n in 0..60 {
        match session_with(g, signers, b"m", n, &approves, |_| None) {
            Ok(Seen { sig: Some(sig), .. }) if harness::stock::verifies(true_key, b"", b"m", &sig) => {
                return "a signature under the true key".to_string();
            }
            Ok(_) => {}
            Err(why) => return format!("{why:?}"),
        }
    }
    "no signature in 60 sessions".to_string()
}

#[test]
fn a_false_record_with_the_true_parcel_meets_the_seal() {
    let mut out = Vec::new();
    for row in [ramp(), Row::find_form(2, 3, 10, 0, false).unwrap()] {
        let (seeds, keys) = enrolled(16);
        let (record, parcels) = dealt(&row, 16, 0);
        // Anyone changes the digest of the parcel of party 10.
        let mut other = record.clone();
        *other.last_mut().unwrap() ^= 1;
        let (g, false_g) = (Group::read(&record).unwrap(), Group::read(&other).unwrap());
        // A cheater seals its own parcel to the record that it loads, and party 1 takes the true parcel.
        let load = |i: usize, on: &Group, r: &[u8]| {
            let (party, mut parcel) = (i as Party + 1, parcels[i].clone());
            if i > 0 {
                let shared = ext::decaps(&hash::sub_seed64(&seeds[i], b"kem").0, &parcel[..KEM]);
                parcel.truncate(parcel.len() - 32);
                parcel.extend(labels::record_tag(&shared.0, party, &on.gid));
            }
            Signer::load(&row, &seeds[i], party, r, &keys, &parcel)
        };
        let end = |lead: &Group, on: &dyn Fn(usize) -> bool| {
            let one = |i: usize| if on(i) { load(i, &false_g, &other) } else { load(i, &g, &record) };
            match (0..row.signers()).map(one).collect::<Result<Vec<_>, _>>() {
                Ok(set) => until_signed(lead, &set.iter().collect::<Vec<_>>(), &g.pk, |_| true),
                Err(why) => format!("{why:?} at the load"),
            }
        };
        let t = row.t;
        out.push(format!("{t} of 10, another name {}", g.gid != false_g.gid));
        out.push(format!(
            "{t} of 10, party 1 alone on it, in a session on the true record, {}",
            end(&g, &|i| i == 0)
        ));
        out.push(format!("{t} of 10, T - 1 cheaters on it too, {}", end(&false_g, &|_| true)));
        out.push(format!("{t} of 10, all on the true record, {}", end(&g, &|_| false)));
    }
    compare("false record", &out);
}

/// A host with the keys that it has loaded and the approvals of its application, filed by the key or by the name.
struct Host {
    held: Vec<Signer>,
    filed: Vec<Vec<u8>>,
    by_name: bool,
}

impl Host {
    fn file(&self, g: &Group) -> Vec<u8> {
        if self.by_name { g.gid.to_vec() } else { g.pk.clone() }
    }
}

#[test]
fn a_second_dealer_copies_the_key_into_its_record() {
    let (seeds, keys) = enrolled(17);
    let (record, parcels) = dealt(&ramp(), 17, 0);
    let g = Group::read(&record).unwrap();
    // The second dealer keeps the fields up to the fraction, with a salt and seeds of its own.
    let mut copy = record[..record.len() - 640].to_vec();
    let at = copy.len() - 128;
    copy[at..at + 64].copy_from_slice(&source::<64>("salt", 0, 0));
    let head = hash::head(&copy);
    let parcel = |i: Party| {
        let places = sets::holding(&g.holders, sets::one(i));
        let mut held: Vec<u8> = places.iter().flat_map(|&m| source::<32>("piece", m, 0)).collect();
        held.extend(hash::seeds_tag(&head, i, &held));
        let (ct, shared) = ext::encaps(&keys[usize::from(i) - 1][IDENTITY..], &source("coins", i.into(), 0));
        let pad = hash::parcel_pad(&shared.0, held.len());
        wipe::xor(&mut held, &pad.0);
        ([ct, held].concat(), shared)
    };
    let (mut second, shared): (Vec<_>, Vec<_>) = (1..=10).map(parcel).unzip();
    copy.extend(second.iter().flat_map(|p| hash::parcel_digest(p)));
    let false_g = Group::read(&copy).unwrap();
    (0..10).for_each(|i| second[i].extend(labels::record_tag(&shared[i].0, i as Party + 1, &false_g.gid)));
    let same = format!("the same key {}, another name {}", false_g.pk == g.pk, false_g.gid != g.gid);
    let mut out = vec![same];
    // The seeds serve two dealers, which the specification bars. A careful host refuses a second record under a key that
    // it holds. Each application approves the message for the second dealer's group alone, if its host has loaded it.
    let cases =
        [("the key", false, false, false), ("the name", true, false, false), ("the key", false, true, false)];
    for (name, by_name, careful, false_first) in cases.into_iter().chain([("the name", true, true, true)]) {
        let host = |i: usize| {
            let mut h = Host { held: Vec::new(), filed: Vec::new(), by_name };
            let mut order = [(&record, &parcels), (&copy, &second)];
            order.rotate_left(usize::from(false_first));
            for (r, p) in order {
                if !careful || h.held.iter().all(|p| p.g.pk[..] != r[69..2021]) {
                    h.held.push(Signer::load(&ramp(), &seeds[i], i as Party + 1, r, &keys, &p[i]).unwrap());
                }
            }
            if h.held.iter().any(|p| p.g.gid == false_g.gid) {
                h.filed.push(h.file(&false_g));
            }
            h
        };
        let hosts: Vec<Host> = (0..7).map(host).collect();
        let end = |lead: &Group| {
            let serving = |h: &'_ Host| h.held.iter().position(|p| p.g.gid == lead.gid).unwrap_or(0);
            let signers: Vec<&Signer> = hosts.iter().map(|h| &h.held[serving(h)]).collect();
            let approves = |p: &Signer| {
                let h = &hosts[usize::from(p.i) - 1];
                h.filed.contains(&h.file(&p.g))
            };
            until_signed(lead, &signers, &g.pk, approves)
        };
        let (held, first) = (hosts[0].held.len(), if false_first { "false" } else { "true" });
        let ends = format!("the true group gives {}, the false one {}", end(&g), end(&false_g));
        out.push(format!("the {first} record first, {held} held, approvals filed by {name}, {ends}"));
    }
    compare("second dealer", &out);
}
