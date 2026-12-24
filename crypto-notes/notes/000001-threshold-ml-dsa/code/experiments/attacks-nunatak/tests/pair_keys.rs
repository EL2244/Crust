//! Shortcuts in a refresh. In the plays on the key the adversary reads one party in the first epoch and lets it go,
//! and reads another party after the refresh, so it never holds two parties at once. The refresh forms pair keys,
//! parts and shifts as steps 1 to 3 of proofs/nunatak-refresh.md do, on ideal shared secrets that nobody reads. It
//! has a fixed name, no tags and no echo, and leaves salts and piece hashes as they were.
use attacks_nunatak::group::{Host, ROLES, batch, session};
use attacks_nunatak::insider::Insider;
use attacks_nunatak::links::Links;
use attacks_nunatak::ring::{minus, plus};
use attacks_nunatak::{hosts, judge, pair_keys, report};
use harness::seed::Seeds;
use nunatak::engine::Plan;
use nunatak::hash::{self, Key, Sid};
use nunatak::keygen::{Job, Share};

const SEEDS: Seeds = Seeds::Fixed("attacks-nunatak/pair-keys");
const ORDERS: [(usize, usize); 6] = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)];

/// A generation: the shares, the name of the run and the replies of each round.
fn generation() -> (Vec<Share>, Sid, Vec<Vec<Vec<u8>>>) {
    let (callers, mut record) = (hosts::generators(&Links::signed(SEEDS), SEEDS, 0), Vec::new());
    let keep = |_, replies: &[Vec<u8>], _: &mut [Vec<u8>]| record.push(replies.to_vec());
    let mut run = hosts::rounds(Job::Generate(ROLES), callers, keep).unwrap();
    ((0..3).map(|i| run.deliver(i).unwrap()).collect(), run.sid, record)
}

/// The name of the refresh.
const NAME: Sid = [7; 64];

fn derived(key: &Key, label: &[u8], number: usize) -> Key {
    let mut out = [0; 32];
    hash::stream(key, &NAME, label, number as u32).squeeze(&mut out);
    out
}

fn xor(a: Key, b: Key) -> Key {
    std::array::from_fn(|i| a[i] ^ b[i])
}

/// The shift of piece j from the seed of the refresh.
fn shift(seed: &Key, j: usize) -> Vec<u32> {
    let mut values = vec![0; 2 * 2816];
    hash::uniform(&mut hash::stream(seed, &NAME, b"shift", 0), &mut values);
    let (first, second) = values.split_at(2816);
    [first.to_vec(), second.to_vec(), minus(&minus(&[0; 2816], first), second)][j].clone()
}

/// A refresh. The pair keys are new or stay, and the parts of the seed travel under keys of the run or under the
/// pair keys that are then stored. It gives the padded parts, by sender and receiver.
fn refresh(shares: &mut [Share], new_keys: bool, run_keys: bool) -> [[Key; 3]; 3] {
    let secret = |j: usize| SEEDS.get("shared secret", j, 0);
    let part = |i: usize| SEEDS.get("part", i, 0);
    let (mut sent, mut links) = ([[[0; 32]; 3]; 3], [[[0; 32]; 3]; 3]);
    for (i, share) in shares.iter_mut().enumerate() {
        let f = share.fields();
        for j in (0..3).filter(|&j| j != i) {
            if new_keys {
                f.keys[j] = xor(derived(&secret(j), b"pair", 0), derived(&f.keys[j], b"carry", 0));
            }
            links[i][j] = if run_keys { derived(&secret(j), b"run", 0) } else { f.keys[j] };
            sent[i][3 - i - j] = xor(part(i), derived(&links[i][j], b"pad", i));
        }
    }
    for (i, share) in shares.iter_mut().enumerate() {
        let opened = |from: usize| xor(sent[from][i], derived(&links[i][3 - i - from], b"pad", from));
        let (f, seed) = (share.fields(), xor(xor(part(i), opened((i + 1) % 3)), opened((i + 2) % 3)));
        for j in (0..3).filter(|&j| j != i) {
            let by = shift(&seed, j);
            (f.s1[j], f.s2[j]) = (plus(&f.s1[j], &by[..1280]), plus(&f.s2[j], &by[1280..]));
        }
    }
    sent
}

/// The two pieces of s1 on the disk x, and a third.
fn with_third(x: &Insider, third: &[u32]) -> Vec<u32> {
    (0..3).filter(|&j| j != x.number).fold(third[..1280].to_vec(), |sum, j| plus(&sum, &x.s1[j]))
}

/// The later disk y opens each recorded part with its pair keys, and takes the shift off the piece that x lacks.
fn by_parts(sent: &[[Key; 3]; 3], x: &Insider, y: &Insider) -> Vec<u32> {
    let (i, k) = (x.number, y.number);
    let part = |from: usize, to: usize| xor(sent[from][to], derived(&y.pair[3 - from - to], b"pad", from));
    let seed = xor(xor(part(k, i), part(i, k)), part(3 - i - k, k));
    with_third(x, &minus(&y.s1[i], &shift(&seed, i)[..1280]))
}

/// The later disk y rebuilds the first form of the piece that x lacks from the record of the generation.
fn by_record(sid: &Sid, record: &[Vec<Vec<u8>>], x: &Insider, y: &Insider) -> Vec<u32> {
    with_third(x, &pair_keys::first_piece(&y.pair[x.number], x.number, ROLES, sid, record))
}

/// One batch and one signature among honest parties in an epoch: the request, the frames and the signature.
fn signed(shares: &[Share], epoch: u64, message: &[u8]) -> (Vec<u8>, Vec<Vec<u8>>, Vec<u8>) {
    let mut hosts = Host::all(shares, SEEDS);
    hosts.iter_mut().for_each(|h| (h.draw, h.clock) = (epoch, epoch));
    let plan = Plan { roles: ROLES, fresh: 32, old: Vec::new(), attempts: (0..32).collect() };
    let request = batch(&mut hosts, plan).unwrap().remove(2);
    let mut approval = hosts[1].party.approve(ROLES, b"", message).unwrap();
    let ended = session(&mut hosts, ROLES, &mut approval, message, 1).unwrap();
    (request, ended.sent, ended.signature.unwrap())
}

/// The two reads, for each order of the parties.
fn reads(
    before: &[Insider],
    after: &[Share],
    play: impl Fn(&Insider, &Insider) -> Option<Vec<u32>>,
) -> String {
    let key = |&&(x, y): &&(usize, usize)| {
        play(&before[x], &Insider::new(&after[y])).is_some_and(|s1| judge::signs(&before[x].pk, &s1))
    };
    format!("key in {} of 6 orders", ORDERS.iter().filter(key).count())
}

#[test]
fn an_old_pair_key_with_an_old_signature_or_the_record_of_the_generation() {
    for (new_keys, expected) in [(true, "key in 0 of 6 orders"), (false, "key in 6 of 6 orders")] {
        let (mut shares, sid, record) = generation();
        let (request, frames, signature) = signed(&shares, 1, b"in the first epoch");
        let before: Vec<Insider> = shares.iter().map(Insider::new).collect();
        refresh(&mut shares, new_keys, true);
        let again = signed(&shares, 2, b"in the second epoch").2;
        assert!(harness::stock::verifies(shares[0].pk(), b"", b"in the second epoch", &again));
        let by_pieces = |x: &Insider, y: &Insider| Some(with_third(x, &y.s1[x.number]));
        let by_signature = |x: &Insider, y: &Insider| {
            let mut pair = x.pair;
            pair[x.number] = y.pair[x.number];
            pair_keys::from_a_signature(&pair, &x.pk, &request, &frames, &signature)
        };
        let by_record = |x: &Insider, y: &Insider| Some(by_record(&sid, &record, x, y));
        let line = |by| format!("new pair keys {new_keys}, {by}");
        report(&line("pieces of two epochs"), &reads(&before, &shares, by_pieces), "key in 0 of 6 orders");
        report(&line("an old signature"), &reads(&before, &shares, by_signature), expected);
        report(&line("the record of the generation"), &reads(&before, &shares, by_record), expected);
    }
}

#[test]
fn parts_of_the_seed_under_keys_that_are_stored() {
    for (run_keys, expected) in [(true, "key in 0 of 6 orders"), (false, "key in 6 of 6 orders")] {
        let (mut shares, _, _) = generation();
        let before: Vec<Insider> = shares.iter().map(Insider::new).collect();
        let sent = refresh(&mut shares, true, run_keys);
        let outcome = reads(&before, &shares, |x, y| Some(by_parts(&sent, x, y)));
        report(&format!("keys of the run {run_keys}"), &outcome, expected);
    }
}

/// Party 0 stores its new share. An echo to party 1 is lost, so it times out, erases its run and keeps its old share.
/// Party 2 refuses all help. The test sets the disks by hand. The judge tries each sum of three pieces on them, and
/// the roads through the parts and the record from the old disk of party 1 and the new disk of party 0.
#[test]
fn an_old_share_that_goes_as_soon_as_the_new_one_is_stored() {
    let (mut shares, sid, record) = generation();
    let old = [0, 1].map(|i| Insider::new(&shares[i]));
    let sent = refresh(&mut shares, true, true);
    let new = [0, 1, 2].map(|i| Insider::new(&shares[i]));
    for (course, disks, expected) in [
        ("party 0 erases at once", vec![&new[0], &old[1]], "key lost"),
        ("it waits for both others", vec![&new[0], &old[0], &old[1]], "key kept"),
        ("it erases, and the echo arrives", vec![&new[0], &new[1]], "key kept"),
        ("it erases, and party 2 helps", vec![&new[0], &old[1], &new[2]], "key kept"),
    ] {
        let held = |j: usize| disks.iter().filter(move |d| d.number != j).map(move |d| &d.s1[j]);
        let sums =
            held(0).flat_map(|a| held(1).flat_map(move |b| held(2).map(move |c| plus(&plus(a, b), c))));
        let roads = [by_parts(&sent, &old[1], &new[0]), by_record(&sid, &record, &old[1], &new[0])];
        let kept = sums.chain(roads).any(|s1| judge::signs(shares[0].pk(), &s1));
        report(course, if kept { "key kept" } else { "key lost" }, expected);
    }
}

/// The adversary has read E1 in the first epoch and holds E2 in the second. It asks the honest dealer for a batch
/// in the name of E1, under roles that the dealer's caller has agreed. No approval and no record take part.
#[test]
fn an_earlier_reader_asks_the_dealer_in_the_name_of_a_signer() {
    for (new_keys, expected) in [(true, "refused, Mac"), (false, "key")] {
        let (mut shares, _, _) = generation();
        let old = Insider::new(&shares[ROLES.first]).pair[ROLES.a()];
        refresh(&mut shares, new_keys, true);
        let (e2, dealer) = (Insider::new(&shares[ROLES.second]), Host::start(&shares[ROLES.dealer], SEEDS));
        let request = pair_keys::request(&e2.public.tr, ROLES, &old, &e2.pair[ROLES.b()]);
        let outcome = match dealer.party.deal(ROLES, &request) {
            Ok(reply) => {
                let s1 = pair_keys::from_key_tags(&e2, ROLES, &old, &request, &reply);
                judge::key(&e2.pk, s1.as_deref()).to_string()
            }
            Err(why) => format!("refused, {why:?}"),
        };
        report(&format!("new pair keys {new_keys}, one request"), &outcome, expected);
    }
}
