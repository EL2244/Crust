//! Resharing: lists of dealers that check R1 refuses, marks that a writer or a host plants, and a second run toward
//! one committee (specs/graupel-keygen.md, sections 8 and 11). The variants few-dealers and dealer-twice drop one part
//! of R1 each, stands-* the tests that no share stands, and first-keys-apart the dealer's test on repeated keys.
#[path = "../../../graupel/core/tests/common/mod.rs"]
mod common;

use attacks_graupel::{opening_from, report};
use common::clear::{self, Clear};
use graupel::Abort;
use graupel::dealer::{Dealt, deal_with};
use graupel::ext::key_file_holds;
use graupel::key::{GroupKey, KeyShare};
use graupel::mark;
use graupel::party::Approval;
use graupel::sharing::{self, lagrange};
use graupel::table::Table;
use graupel_fhe::opening::{DEGREE, LIMBS, PRIMES, Words};
use graupel_reshare::{self as reshare, Committee, Coordinator, NewListed, NewStored, hash};
use harness::meter::Meter;
use harness::seed::{Seeds, fixed};

fn host(number: usize) -> [u8; 64] {
    fixed("host", number as u64)
}

fn committee(threshold: u8, order: u64, first: usize, count: usize) -> Committee {
    Committee {
        threshold,
        order,
        keys: (first..first + count).map(|k| reshare::kem_public_key(&host(k))).collect(),
    }
}

/// A dealing with no committee yet, its table, and the opening key for the judge.
fn dealing(threshold: u8, parties: u8) -> (Dealt, Table<Clear>, Vec<i64>) {
    let mut opening = Vec::new();
    let dealt = deal_with(threshold, parties, &fixed("reshare", 0), &mut |secrets, table| {
        opening = secrets.opening.clone();
        table.extend_from_slice(&clear::part(secrets))
    });
    let table = Table::load_with(&dealt.table, Clear::load).unwrap();
    (dealt, table, opening)
}

/// The same under a sound first committee.
fn key(threshold: u8, parties: u8) -> (Dealt, Table<Clear>, Vec<i64>) {
    let (mut dealt, table, opening) = dealing(threshold, parties);
    committee(threshold, 0, 1, parties as usize).register(&mut dealt).unwrap();
    (dealt, table, opening)
}

fn copy(share: &KeyShare) -> KeyShare {
    KeyShare::decode(&share.encode()).unwrap()
}

/// What the coordinator holds after round 6, and the new parties.
struct Listed {
    parties: Vec<NewListed>,
    lists: Vec<u8>,
    weights: Vec<u8>,
    group: GroupKey,
}

/// A first run toward a committee of 2 of count.
fn to_lists(dealt: &Dealt, table: &Table<Clear>, dealers: &[u8], count: usize) -> Result<Listed, Abort> {
    run_to_lists(dealt, table, dealers, &vec![Vec::new(); count], 0)
}

/// Rounds 1 to 6 toward a committee of threshold 2, with the names that stand at each new host and the fresh bytes of
/// this run. A dealer runs once, and its messages go out for each of its places.
fn run_to_lists(
    dealt: &Dealt,
    table: &Table<Clear>,
    dealers: &[u8],
    standing: &[Vec<[u8; mark::NAME]>],
    run: u64,
) -> Result<Listed, Abort> {
    let (group, m, count) = (&dealt.group, dealers.len(), standing.len());
    let (old, new) = (committee(group.threshold, 0, 1, group.parties as usize), committee(2, 1, 201, count));
    let task = reshare::request(group, &old, &new, dealers);
    let first = |place: usize| dealers.iter().position(|&j| j == dealers[place]).unwrap();
    let (mut olds, mut news, mut sent) = (Vec::new(), Vec::new(), Vec::<Vec<u8>>::new());
    for (place, &j) in dealers.iter().enumerate() {
        if first(place) < place {
            sent.push(sent[first(place)].clone());
            continue;
        }
        let (share, fresh) = (&dealt.shares[j as usize - 1], fixed("fresh", 1_000 * run + j as u64));
        let (state, message) = reshare::start_old(share, &host(j as usize), &old, &new, &task, &fresh)?;
        olds.push((place, state));
        sent.push(message);
    }
    for i in 1..=count {
        let (seed, lasting, fresh) =
            (host(200 + i), fixed("lasting", i as u64), fixed("fresh", 1_000 * run + 200 + i as u64));
        let names = &standing[i - 1];
        let (state, message) =
            reshare::start_new(&seed, &lasting, i as u8, names, group, table, &old, &new, &task, &fresh)?;
        news.push(state);
        sent.push(message);
    }
    let mut coordinator = Coordinator::start(group, &old, &new, dealers)?.0;
    let nonces: Vec<u8> = sent.iter().flat_map(|x| x[..64].to_vec()).collect();
    let id = hash::reshare_id(&hash::reshare_task(&task), dealers, &nonces);
    let replies = coordinator.greetings(&sent)?;
    let doubled = |by: &[(usize, Vec<u8>)]| -> Vec<Vec<u8>> {
        (0..m).map(|place| by.iter().find(|x| x.0 == first(place)).unwrap().1.clone()).collect()
    };
    let (mut joined, mut tags) = (Vec::new(), Vec::new());
    for (place, state) in olds {
        let (state, message) = state.join(&replies[place])?;
        joined.push((place, state));
        tags.push((place, message));
    }
    let (mut sent, mut waiting) = (doubled(&tags), Vec::new());
    for (k, state) in news.into_iter().enumerate() {
        let (state, message) = state.join(&replies[m + k])?;
        waiting.push(state);
        sent.push(message);
    }
    let (replies, mut values) = (coordinator.joined(&sent)?, Vec::new());
    for (place, state) in joined {
        values.push((place, state.deal(table.ring(), &replies[place])?));
    }
    let replies = coordinator.dealt(&doubled(&values))?;
    let added = waiting.into_iter().zip(&replies).map(|(s, reply)| s.add(table.ring(), reply));
    let (added, sent): (Vec<_>, Vec<_>) = added.collect::<Result<Vec<_>, _>>()?.into_iter().unzip();
    let fresh = coordinator.fresh(&sent)?;
    let weighed = added.into_iter().map(|s| s.weigh(&fresh));
    let (weighed, sent): (Vec<_>, Vec<_>) = weighed.collect::<Result<Vec<_>, _>>()?.into_iter().unzip();
    let replies = coordinator.weighed(&sent)?;
    let listed = weighed.into_iter().zip(&replies).map(|(s, reply)| s.list(table, reply));
    let (parties, sent): (Vec<_>, Vec<_>) = listed.collect::<Result<Vec<_>, _>>()?.into_iter().unzip();
    let (lists, group) = coordinator.lists(&sent)?;
    Ok(Listed { parties, lists, weights: hash::reshare_weights(&id, &fresh, 40 * 3 * DEGREE), group })
}

/// The 40 inner products of the weights with ct0 + ct1 x over the zero rows, for x by coefficient, limb after limb.
fn weighed(table: &Table<Clear>, weights: &[u8], x: &[u32]) -> Vec<i128> {
    let ring = table.ring();
    let phase = |row: &graupel_fhe::opening::Ciphertext| {
        let mut y = ring.mul(&row.c1, &ring.from_residues(x));
        ring.add(&mut y, &row.c0);
        ring.residues(&y, DEGREE)
    };
    let phases: Vec<Words> = table.zero_rows().iter().map(phase).collect();
    let term = |limb: usize, k: usize, t: usize| {
        (weights[3 * DEGREE * k + t] as i128 - 128) * phases[t / DEGREE][limb * DEGREE + t % DEGREE] as i128
    };
    let sum = |at: usize| (0..3 * DEGREE).map(|t| term(at / 40, at % 40, t)).sum::<i128>();
    (0..40 * LIMBS).map(|at| sum(at).rem_euclid(PRIMES[at / 40] as i128)).collect()
}

fn gcd(a: i128, b: i128) -> i128 {
    if b == 0 { a.abs() } else { gcd(b, a % b) }
}

fn lowest((a, b): (i128, i128)) -> (i128, i128) {
    (a * b.signum() / gcd(a, b), b.abs() / gcd(a, b))
}

/// The Lagrange weight of a among the points, at x, as a fraction.
fn fraction(points: &[u8], x: u8, a: u8) -> (i128, i128) {
    let step =
        |w: (i128, i128), &k: &u8| lowest((w.0 * (x as i128 - k as i128), w.1 * (a as i128 - k as i128)));
    points.iter().filter(|&&k| k != a).fold((1, 1), step)
}

fn inverse(a: i128, m: i128) -> i128 {
    let (mut r, mut s) = ((a.rem_euclid(m), m), (1, 0));
    while r.1 != 0 {
        let q = r.0 / r.1;
        (r, s) = ((r.1, r.0 - q * r.1), (s.1, s.0 - q * s.1));
    }
    s.0.rem_euclid(m)
}

/// The move of attacks-graupel-reshare-dealers.py on one run, beside parties 10 to 25: 40 values <wt, e>.
fn read_lists(dealt: &Dealt, table: &Table<Clear>, dealers: &[u8], run: &Listed) -> Vec<i128> {
    let (ring, points): (_, Vec<u8>) = (table.ring(), [0].into_iter().chain(10..=25).collect());
    let (mut factor, mut known) = ((0, 1), Words::new(vec![0; LIMBS * DEGREE]));
    for &j in dealers {
        let (w, on_key) = (fraction(dealers, 0, j), fraction(&points, j, 0));
        let term = lowest((w.0 * on_key.0, w.1 * on_key.1));
        factor = lowest((factor.0 * term.1 + term.0 * factor.1, factor.1 * term.1));
        for c in 10..=25 {
            let mut part = dealt.shares[c as usize - 1].share().to_vec();
            ring.scale(&mut part, &lagrange(&points, j, c));
            ring.scale(&mut part, &lagrange(dealers, 0, j));
            ring.add(&mut known, &part);
        }
    }
    let size = sharing::length(40);
    let lists: Vec<Words> =
        (0..2).map(|k| sharing::read(&run.lists[size * k..][..size], 40).unwrap()).collect();
    let at_zero = ring.combine(&lists, &[lagrange(&[1, 2], 0, 1), lagrange(&[1, 2], 0, 2)]);
    let (less, first) =
        (weighed(table, &run.weights, &known), weighed(table, &run.weights, &vec![0; LIMBS * DEGREE]));
    let (a, d) = factor;
    let value = |k: usize| {
        let (mut whole, mut modulus) = (0i128, 1i128);
        for (limb, p) in PRIMES[..4].iter().map(|&p| p as i128).enumerate() {
            let at = 40 * limb + k;
            let residue = ((at_zero[at] as i128 - less[at]) * (d % p) + first[at] * (a % p)).rem_euclid(p);
            whole += (residue - whole % p).rem_euclid(p) * inverse(modulus, p) % p * modulus;
            modulus *= p;
        }
        let whole = if whole > modulus / 2 { whole - modulus } else { whole };
        let x = whole.rem_euclid(d) * inverse(a, d) % d;
        if x > d / 2 { x - d } else { x }
    };
    (0..40).map(value).collect()
}

#[test]
fn lists_of_dealers_at_17_of_25() {
    let (dealt, table, opening) = key(17, 25);
    let residues: Vec<u32> =
        PRIMES.iter().flat_map(|&p| opening.iter().map(move |x| x.rem_euclid(p as i64) as u32)).collect();
    let twice: Vec<u8> = (1..=9).chain(18..=25).chain([25]).collect();
    let cases = [
        ("17 dealers", (1..=17).collect::<Vec<u8>>(), "0 of 40 true, the run stores"),
        ("16 dealers", (1..=16).collect(), "refused, BadTask"),
        ("17 dealers, one named twice", twice, "refused, BadTask"),
    ];
    for (name, dealers, expected) in cases {
        let outcome = match to_lists(&dealt, &table, &dealers, 2) {
            Err(abort) => format!("refused, {abort:?}"),
            Ok(mut run) => {
                let (found, truth) =
                    (read_lists(&dealt, &table, &dealers, &run), weighed(&table, &run.weights, &residues));
                let right = (0..40).filter(|&k| found[k].rem_euclid(PRIMES[0] as i128) == truth[k]).count();
                let end = run.parties.remove(0).store(table.ring(), &[], &run.lists).err();
                format!(
                    "{right} of 40 true, {}",
                    end.map_or("the run stores".into(), |e| format!("the run ends at {e:?}"))
                )
            }
        };
        report(&format!("equations on the opening key from the lists of {name}"), outcome, expected);
    }
}

/// Whether parties 1 and 2 sign a key file that holds.
fn key_file(group: GroupKey, shares: Vec<KeyShare>, table: &Table<Clear>) -> String {
    let (key, hash) = (group.public_key, group.table);
    match signed_file(group, shares, table) {
        Ok(file) => format!("a file that holds: {}", key_file_holds(&key, &hash, &file)),
        Err(why) => why,
    }
}

/// The report and the signature that parties 1 and 2 give on a request for the key file.
fn signed_file(group: GroupKey, shares: Vec<KeyShare>, table: &Table<Clear>) -> Result<Vec<u8>, String> {
    let (signers, report, mut meter) = ([1u8, 2], shares[0].report(), Meter::new(3));
    Approval::key_file(&shares[0], &signers).map_err(|abort| format!("refused, {abort:?}"))?;
    let moved = Dealt { group, shares, table: Vec::new() };
    let mut prepared =
        common::prepare(&mut meter, &moved, table, &signers, 1, Seeds::Fixed("file"), 0).unwrap();
    for attempt in 0..7u8 {
        let request = |batch: graupel::coordinator::Batch| batch.request_key_file(&[attempt], &report);
        let approve =
            |i: usize, _: &graupel::party::Batch<Clear>| Approval::key_file(&moved.shares[i], &signers);
        let (next, got) =
            common::session_on(&mut meter, table, &signers, prepared, request, &approve).unwrap();
        prepared = next;
        if let Some(signature) = got {
            return Ok([report, signature].concat());
        }
    }
    Err("no attempt passes".into())
}

/// A move to 2 of 3. Party 2 is corrupt, and honest party 3 never gets the lists, so it stores nothing.
#[test]
fn a_key_file_while_an_honest_party_has_not_stored() {
    let (dealt, table, _) = key(2, 3);
    let holds = "a file that holds: true";
    let cases = [
        ("made-up tags at party 1", "refused, NotMarked"),
        ("a writer replaces the sealed tags of party 1", holds),
        ("a writer who cannot read sets the byte of the mark, loaded by unseal", "refused at the load"),
        ("the same, loaded by decode", holds),
        ("the host restores the mark of its old share", "refused, NotMarked"),
        ("the host keeps the mark for the key alone", holds),
        ("a writer who has read the record sets the byte and the checksum, loaded by unseal", holds),
        ("a reader of the sealed tags hands party 1 those that it expects", holds),
    ];
    for (case, (name, expected)) in cases.into_iter().enumerate() {
        let mut run = to_lists(&dealt, &table, &[1, 2], 3).unwrap();
        run.parties.truncate(2);
        let (mut cheater, ..) = run.parties.remove(1).store(table.ring(), &[], &run.lists).unwrap();
        let (mut share, mut tags, _) = run.parties.remove(0).store(table.ring(), &[], &run.lists).unwrap();
        cheater.set_mark();
        let (made_up, name_of, at) = ([7; 64], mark::name(&share), share.encode().len() - 1);
        let mut bytes = share.sealed().to_vec();
        bytes[at] = 1;
        let loaded = match case {
            2 => KeyShare::unseal(&bytes).ok(),
            3 => KeyShare::decode(&bytes[..=at]).ok(),
            6 => KeyShare::unseal(&graupel::stored::seal(&bytes[..=at])).ok(),
            _ => {
                if case == 1 {
                    let planted = [&run.group.handle[..], &[1, 2], &made_up, &made_up].concat();
                    tags =
                        NewStored::unseal(&NewStored::decode(&planted).unwrap().sealed(&name_of), &name_of)
                            .unwrap();
                }
                let read = tags.sealed(&name_of)[mark::NAME + 66 + 64..][..64].to_vec();
                let _ = tags.finish(&mut share, if case == 7 { &read } else { &made_up });
                if case == 4 {
                    let _ = mark::restore(&mut share, &mark::to_store(&dealt.shares[0]).unwrap());
                }
                if case == 5 && dealt.shares[0].marked() {
                    share.set_mark();
                }
                Some(share)
            }
        };
        let outcome =
            loaded.map_or("refused at the load".into(), |s| key_file(run.group, vec![s, cheater], &table));
        report(name, outcome, expected);
    }
}

/// A new host. It lists the names that stand, and a write replaces the record that is filed at its spot: the place
/// (committee and number), or the whole name, which is new in each run. open is a run that waits for its lists.
struct Host {
    records: Vec<(KeyShare, NewStored)>,
    open: Option<NewListed>,
    by_place: bool,
    ends_others: bool,
}

impl Host {
    fn names(&self) -> Vec<[u8; mark::NAME]> {
        self.records.iter().map(|record| mark::name(&record.0)).collect()
    }

    /// Round 7 with its write. Gives the tags to send.
    fn write(&mut self, run: NewListed, table: &Table<Clear>, lists: &[u8]) -> Result<Vec<u8>, Abort> {
        let (share, tags, sent) = run.store(table.ring(), &self.names(), lists)?;
        let (name, from) = (mark::name(&share), if self.by_place { 64 } else { 0 });
        self.records.retain(|record| mark::name(&record.0)[from..] != name[from..]);
        self.records.push((share, tags));
        if self.ends_others {
            self.open = None;
        }
        Ok(sent.to_vec())
    }

    /// A reply to the open run, if there is one.
    fn reply(&mut self, table: &Table<Clear>, lists: &[u8]) -> Option<Result<Vec<u8>, Abort>> {
        self.open.take().map(|run| self.write(run, table, lists))
    }
}

/// A move from 2 of 3 to 2 of 3, on a request that all parties are told twice. New party 2 and the coordinator are
/// corrupt. All store in the first run, and the coordinator holds back the last tags. It gives the lists of the second
/// run to party 3, and ends this run at party 1 by a short reply. Then party 1 gets the tags of the first run, parties
/// 1 and 2 sign the key file, the old shares are retired on it, and party 2 stays silent.
#[test]
fn a_second_run_toward_one_committee() {
    let (dealt, table, opening) = key(2, 3);
    let (start, write) = ("refused at the start, the key is kept", "refused at the write, the key is kept");
    let cases = [
        ("a retry after all have stored", false, true, true, start),
        ("a retry, at hosts that file by the whole name", false, true, false, start),
        ("two runs side by side, and a write ends the other", true, true, true, "ended, the key is kept"),
        ("side by side, at hosts that leave the other run", true, false, true, write),
        ("the same at hosts that file by the whole name", true, false, false, write),
    ];
    for (name, beside, ends_others, by_place, expected) in cases {
        let host = |_| Host { records: Vec::new(), open: None, by_place, ends_others };
        let mut hosts: Vec<Host> = (0..3).map(host).collect();
        let second = |hosts: &mut [Host]| {
            let standing = [hosts[0].names(), Vec::new(), hosts[2].names()];
            let run = run_to_lists(&dealt, &table, &[1, 2], &standing, 1)?;
            hosts.iter_mut().zip(run.parties).for_each(|(host, party)| host.open = Some(party));
            Ok::<_, Abort>(run.lists)
        };
        let first = to_lists(&dealt, &table, &[1, 2], 3).unwrap();
        let early = beside.then(|| second(&mut hosts));
        let stored = first.parties.into_iter().zip(&mut hosts);
        let sent: Vec<Vec<u8>> = stored.map(|(p, h)| h.write(p, &table, &first.lists).unwrap()).collect();
        let step = match early.unwrap_or_else(|| second(&mut hosts)) {
            Err(Abort::BadTask) => "refused at the start",
            Err(other) => panic!("{other:?}"),
            Ok(lists) => {
                assert!(hosts[0].reply(&table, &lists[1..]).is_none_or(|end| end.is_err()));
                match hosts[2].reply(&table, &lists) {
                    None => "ended",
                    Some(Err(Abort::BadTask)) => "refused at the write",
                    Some(Err(other)) => panic!("{other:?}"),
                    Some(Ok(_)) => "party 3 writes a second share",
                }
            }
        };
        let (share, tags) = &mut hosts[0].records[0];
        let tag = sent[0].len() / 2;
        tags.finish(share, &[&sent[1][..tag], &sent[2][..tag]].concat()).unwrap();
        let (honest, mut cheater) = (copy(share), copy(&hosts[1].records[0].0));
        cheater.set_mark();
        let file = signed_file(first.group.clone(), vec![copy(&honest), cheater], &table).unwrap();
        assert!(dealt.shares.iter().all(|old| old.retired_by(&file)));
        // The judge looks for a record of party 3 that opens the key beside that of party 1. Such a pair must also
        // sign for the stock verifiers. The record of party 1 fills the unused slot of party 2.
        let opens = |other: &KeyShare| opening_from(&[(1, honest.share()), (3, other.share())]) == opening;
        let kept = hosts[2].records.iter().map(|record| &record.0).find(|other| opens(other));
        if let Some(other) = kept {
            let shares = vec![copy(&honest), copy(&honest), copy(other)];
            let left = Dealt { group: first.group.clone(), shares, table: Vec::new() };
            common::run(&mut Meter::new(3), &left, &table, &[1, 3], 1, Seeds::Fixed("left")).unwrap();
        }
        report(name, format!("{step}, the key is {}", kept.map_or("lost", |_| "kept")), expected);
    }
}

/// The core's call takes the hash of any committee, and the call of graupel-reshare tests the committee first. Each
/// case starts from a dealing with no committee, since this call also refuses a second one.
#[test]
fn a_repeated_key_in_the_first_committee_bars_each_move() {
    let (dealt, _, _) = dealing(2, 3);
    let (sound, new) = (committee(2, 0, 1, 3), committee(2, 1, 201, 2));
    let mut twice = sound.clone();
    twice.keys[2] = twice.keys[1].clone();
    let cases = [
        ("a sound committee, by the call that tests", &sound, true, "moves start: [true, true, true]"),
        ("a repeated key, by the call that tests", &twice, true, "refused, BadTask"),
        ("a repeated key, by the core's call", &twice, false, "moves start: [false, false, false]"),
    ];
    for (name, old, tests, expected) in cases {
        let shares = dealt.shares.iter().map(copy).collect();
        let mut dealt = Dealt { group: dealt.group.clone(), shares, table: Vec::new() };
        let taken = if tests {
            old.register(&mut dealt)
        } else {
            dealt.register(&old.hash());
            Ok(())
        };
        let start = |dealers: [u8; 2]| {
            let (task, j) = (reshare::request(&dealt.group, old, &new, &dealers), dealers[0] as usize);
            reshare::start_old(&dealt.shares[j - 1], &host(j), old, &new, &task, &[0; 48]).is_ok()
        };
        let outcome = match taken {
            Err(abort) => format!("refused, {abort:?}"),
            Ok(()) => format!("moves start: {:?}", [[1, 2], [1, 3], [2, 3]].map(start)),
        };
        report(name, outcome, expected);
    }
}
