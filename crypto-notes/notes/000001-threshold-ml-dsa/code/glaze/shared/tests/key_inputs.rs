//! What key generation reads: values formed a second time from the specification, masks of pairs, and a copy on forged parcels.
use mldsa::keccak::Xof;
use mldsa::ring;
use pingo::bound::{self, Form, KeyGen, Next, Relay};
use pingo::ext::{self, IDENTITY, KEM};
use pingo::hash::number;
use pingo::key::{FRACTION, IMAGE};
use pingo::keygen::{self, Parted};
use pingo::params::{Row, row};
use pingo::ramp::{self, GRID, Ramp};
use pingo::{Abort, key, wire};

const N: usize = 7;
const ENTRY: usize = 64 + FRACTION + IMAGE;

fn hash<const L: usize>(label: &str, parts: &[&[u8]]) -> [u8; L] {
    let mut out = [0; L];
    Xof::labelled(label.as_bytes()).with(&parts.concat()).finish().squeeze(&mut out);
    out
}

fn small() -> Row {
    row(5, N, 3).unwrap()
}

fn lasting(i: usize) -> [u8; 64] {
    [1 + i as u8; 64]
}

fn enrolled() -> Vec<Vec<u8>> {
    (0..N).map(|i| keygen::enrol(&lasting(i))).collect()
}

/// The string of a run of party i.
fn run_string(seed: &[u8], did: &[u8], i: usize, bytes: &[u8]) -> [u8; 64] {
    hash("pingo/key-run", &[seed, did, &number(i), bytes])
}

/// The commitment to the coin of a run.
fn coin_digest(run: &[u8], did: &[u8], i: usize) -> [u8; 64] {
    let coin: [u8; 64] = hash("pingo/key-draw", &[run, &[0; 5]]);
    hash("pingo/key-coin", &[did, &number(i), &coin])
}

/// A run in the bound or late form on one fixed build, with party and bytes from two numbers.
fn start(description: &[u8], i: usize, bytes: u8) -> (KeyGen, Vec<u8>) {
    KeyGen::start(&lasting(i), &keygen::digest(description), i, description, &[9; 32], &[bytes; 64]).unwrap()
}

fn next(run: KeyGen, msg: &[u8]) -> Result<(KeyGen, Vec<u8>), Abort> {
    match run.reply(msg)? {
        Next::Send(run, out) => Ok((*run, out)),
        Next::Certify(..) => Err(Abort::Refused),
    }
}

/// The runs before round r + 1, and the replies to rounds 1 to r.
fn rounds(description: &[u8], bytes: u8, r: usize) -> (Vec<KeyGen>, Vec<Vec<Vec<u8>>>) {
    let (mut relay, mut replies) = (Relay::new(description).unwrap(), Vec::new());
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = (0..N).map(|i| start(description, i, bytes)).unzip();
    for round in 1..=r {
        replies.push(relay.round(&sent).unwrap());
        if round < r {
            let moved = runs.into_iter().zip(&replies[round - 1]).map(|(k, m)| next(k, m).unwrap());
            (runs, sent) = moved.unzip();
        }
    }
    (runs, replies)
}

/// Whoever knows description, build and bytes, and not the lasting seed, forms no coin.
#[test]
fn a_run_reads_the_lasting_seed_in_each_hash() {
    let (plain, seed) = (keygen::describe(&small(), &enrolled()).unwrap(), lasting(2));
    let did = keygen::digest(&plain);
    let sent = keygen::KeyGen::start(&seed, &did, 2, &plain, &[3; 64]).unwrap().1;
    let formed = |seed: &[u8]| coin_digest(&run_string(seed, &did, 2, &[3; 64]), &did, 2);
    assert!(sent[..64] == formed(&seed) && sent[..64] != formed(&[]));
    let other = bound::describe(Form::Bound, &small(), &enrolled()).unwrap();
    let (did, sent) = (keygen::digest(&other), start(&other, 2, 3).1);
    let formed = |first: &[u8], second: &[u8]| {
        let bytes: [u8; 64] = hash("pingo/key-build", &[first, &[9; 32], &[3; 64]]);
        coin_digest(&run_string(second, &did, 2, &bytes), &did, 2) == sent[..64]
    };
    assert!(formed(&seed, &seed) && !formed(&[], &seed) && !formed(&seed, &[]) && !formed(&[], &[]));
}

/// sd of the bound form reads the own root and the contribution.
#[test]
fn sd_reads_the_own_root_and_the_contribution() {
    let description = bound::describe(Form::Bound, &small(), &enrolled()).unwrap();
    let certified = |bytes| {
        let (mut runs, replies) = rounds(&description, bytes, 4);
        let Ok(Next::Certify(record, stored, _)) = runs.swap_remove(0).reply(&replies[3][0]) else {
            return None;
        };
        Some((bytes, record, stored, replies))
    };
    let (bytes, record, stored, replies) = (0..8).find_map(certified).expect("a key");
    let (did, sid, sd) = (&record[..64], record[64..128].try_into().unwrap(), &replies[3][0][..64]);
    let pad: [u8; ENTRY] = hash("pingo/key-commit", &[&record[64..128], &number(0), sd]);
    let part: Vec<u8> = (64..ENTRY).map(|x| replies[2][0][x] ^ pad[x]).collect();
    assert_eq!(pad[..64], replies[2][0][..64]);
    let root = ramp::root(&sid, 1).with(&stored[2 + record.len()..stored.len() - 32]).digest64();
    let built: [u8; 64] = hash("pingo/key-build", &[&lasting(0), &[9; 32], &[bytes; 64]]);
    let formed = |root: &[u8], part: &[u8]| {
        let state: [u8; 64] = hash("pingo/key-state", &[root, part]);
        hash::<64>("pingo/key-draw", &[&run_string(&lasting(0), did, 0, &built), &[3], &state]) == *sd
    };
    assert!(formed(&root, &part) && !formed(&[], &part) && !formed(&root, &[]));
}

/// On carried sums of zero each opened contribution holds masks alone, in both parts, and they cancel in the record.
#[test]
fn contributions_open_under_masks_of_pairs() {
    let description = keygen::describe(&small(), &enrolled()).unwrap();
    let begin = |i| Parted::start_under(&lasting(i), i, &description, &[8; 64], &[3; 64]).unwrap();
    let (mut runs, sent): (Vec<_>, Vec<_>) = (0..N).map(begin).unzip();
    let mut relay = keygen::Relay::new(&description).unwrap();
    let replies = relay.round(&sent).unwrap();
    let sent: Vec<_> = runs.iter_mut().zip(&replies).map(|(k, m)| k.part_compare(m).unwrap()).collect();
    let replies = relay.round(&sent).unwrap();
    runs.iter_mut().zip(&replies).for_each(|(k, m)| k.part_toss(m).unwrap());
    let sent: Vec<_> = runs.iter_mut().map(|k| k.part_bind(&[0; ramp::SIZE])).collect();
    let replies = relay.round(&sent).unwrap();
    let sds: Vec<_> = runs.iter_mut().zip(&replies).map(|(k, m)| k.part_open(m).unwrap()).collect();
    let (mut steps, mut image) = (vec![0; ramp::SIZE], vec![[0; 256]; 6]);
    for j in 0..N {
        let part = runs[0].part_contribution(j, &sds[j]).unwrap();
        let (low, high) = (
            wire::unpack(&part[..FRACTION], GRID, ramp::SIZE).unwrap(),
            key::image(&part[FRACTION..]).unwrap(),
        );
        let zeros = |x: &[u32]| x.iter().filter(|&&x| x == 0).count();
        assert!(zeros(&low) < ramp::SIZE / 50 && zeros(high.as_flattened()) < 8, "{j}");
        steps.iter_mut().zip(&low).for_each(|(s, x)| *s = (*s + x) % (1 << GRID));
        (0..6).for_each(|l| ring::add_assign(&mut image[l], &high[l]));
    }
    assert!(steps.iter().all(|&s| s == 0) && image == [[0; 256]; 6]);
}

/// (G4). A copy of party 0 takes a parcel that a stranger made in the name of an honest dealer. The values same of the
/// true run do not serve it, and a copy on the true parcels goes on.
#[test]
fn a_copy_on_forged_parcels_stops_before_the_toss() {
    for form in [Form::Bound, Form::Late] {
        let description = bound::describe(form, &small(), &enrolled()).unwrap();
        let (did, replies) = (keygen::digest(&description), rounds(&description, 3, 2).1);
        let ramp = Ramp::new(&small()).unwrap();
        let dealer =
            |(m, &set): (usize, &u64)| (0..N).filter(|j| set >> j & 1 == 1).nth(m % ramp.g()).unwrap();
        let holders = ramp.holders().unwrap();
        let count = |j| holders.iter().enumerate().filter(|x| x.1 & 1 == 1 && dealer(*x) == j).count();
        let mut at = 64 * N;
        for j in 1..N {
            let (ct, ss) = ext::encaps(&enrolled()[0][IDENTITY..], &[j as u8; 32]).unwrap();
            let (sealed, cm) = (vec![7; 32 * count(j)], &replies[0][0][64 * j..64 * j + 64]);
            let tag: [u8; 32] =
                hash("pingo/key-tag", &[&did, &number(j), &number(0), cm, &ct, &ss[..], &sealed]);
            let (mut forged, end) = (replies[0][0].clone(), at + KEM + sealed.len() + 32);
            forged[at..end].copy_from_slice(&[&ct[..], &sealed, &tag].concat());
            let copy = next(start(&description, 0, 3).0, &forged).unwrap().0;
            assert_eq!(next(copy, &replies[1][0]).err(), (count(j) > 0).then_some(Abort::Test), "{j}");
            at = end;
        }
        assert!(at == replies[0][0].len() && (1..N).any(|j| count(j) > 0));
        let copy = next(start(&description, 0, 3).0, &replies[0][0]).unwrap().0;
        assert!(next(copy, &replies[1][0]).is_ok());
    }
}
