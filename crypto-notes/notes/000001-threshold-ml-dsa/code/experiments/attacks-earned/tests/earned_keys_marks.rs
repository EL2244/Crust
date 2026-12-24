//! Stops and marks (specs/rime-earned.md, section 10, "Faults"). The mark of a fault is a duty of the host, so a
//! host of a few lines stands here around the crate's calls. A *blind writer* sets bits on the disk of one party, reads
//! none, and sees whether the next start passes.
#[path = "common/earned.rs"]
mod common;
#[path = "common/judge.rs"]
mod judge;
#[path = "common/earned_keys.rs"]
mod kit;

use attacks_earned::{compare, source};
use common::groups::{Committee, Keys, hand_out};
use common::world::{Halt, World};
use harness::seed::Seeds;
use harness::{Meter, Phase, Silence};
use kit::{KEM, PRIME, SIG, host_key, inverse, le2, mask, sets, spread, weight, xor};
use rime_earned::groups::{self, Deal, Receiver, probe};
use rime_earned::{Abort, Row, plays};

const RECORD: usize = 6182;
const STORED: &str = include_str!("../results/earned-keys-marks.txt");

/// When the host writes its mark: before the call, as the rule asks, the same where a start with no person clears it once
/// the call passes, after a fault, or never.
#[derive(Clone, Copy, PartialEq)]
enum Marks {
    Before,
    Cleared,
    After,
    Never,
}
struct Host<'a> {
    marks: Marks,
    /// Whether the machine is reset once a call has failed, so that no later write reaches the disk.
    reset: bool,
    mark: bool,
    disk: Vec<u8>,
    starts: usize,
    /// The call on the bytes of the disk: whether it passed, and whether the host reads its refusal as a fault.
    call: &'a dyn Fn(&[u8]) -> (bool, bool),
}
impl<'a> Host<'a> {
    fn new(marks: Marks, reset: bool, disk: Vec<u8>, call: &'a dyn Fn(&[u8]) -> (bool, bool)) -> Self {
        Host { marks, reset, mark: false, disk, starts: 0, call }
    }
    /// A start with no person: whether the call passed, or None while a mark stands.
    fn start(&mut self) -> Option<bool> {
        if self.mark && (self.marks != Marks::Cleared || !(self.call)(&self.disk).0) {
            return None;
        }
        self.mark = matches!(self.marks, Marks::Before | Marks::Cleared);
        let (passed, fault) = (self.call)(&self.disk);
        if passed || !self.reset {
            self.mark = fault && self.marks != Marks::Never;
        }
        self.starts += 1;
        Some(passed)
    }
    /// The writer clears a bit, and sets it again if the start fails. Where a mark stands it waits for one more start.
    fn bit(&mut self, at: usize) -> Option<bool> {
        if self.mark {
            self.start()?;
        }
        self.disk[at / 8] &= !(1 << (at % 8));
        let one = !self.start()?;
        self.disk[at / 8] |= u8::from(one) << (at % 8);
        Some(one)
    }
    /// The number of bits from place at on that the writer reads, of count, which the judge compares with the disk.
    fn reads(mut self, at: usize, count: usize) -> String {
        let truth = self.disk.clone();
        let got: Vec<_> = (at..at + count).map_while(|x| Some((x, self.bit(x)?))).collect();
        assert!(got.iter().all(|&(x, one)| one == (truth[x / 8] >> (x % 8) & 1 == 1)));
        format!("{} of {count} bits read", got.len())
    }
}
fn verdict<T>(x: Result<T, Abort>) -> (bool, bool) {
    (x.is_ok(), x.err() == Some(Abort::Fault))
}
fn dealt() -> Keys {
    Keys::make(&mut Meter::new(10), &Row::find(215).unwrap(), Seeds::Fixed("marks"), 4).unwrap()
}

#[test]
fn blind_writes_read_a_pair_key_unless_the_mark_comes_first() {
    let k = dealt();
    let hosts = vec![
        ("no mark", Marks::Never, false),
        ("mark after the test", Marks::After, false),
        ("mark after the test, reset", Marks::After, true),
        ("mark first", Marks::Before, false),
        ("mark first, reset", Marks::Before, true),
        ("mark first, cleared with no person", Marks::Cleared, false),
    ];
    let got = spread(hosts, |(name, marks, reset)| {
        let call = |s: &[u8]| verdict(groups::load(&k.description, &k.kid, 9, s, &k.host_keys[9]));
        let host = Host::new(marks, reset, k.strings[9].clone(), &call);
        format!("row 215, {name}: {}", host.reads(8 * (RECORD + 256), 256))
    });
    compare("blind writes on a pair key", &got, STORED);
}

/// Beside six stores each value of the share is a known value plus a known factor times a number with a deviation
/// near 9. The writer reads the bit that best splits the weight of the numbers that are left.
#[test]
#[ignore = "time"]
fn blind_writes_read_the_key_beside_six_stores() {
    let k = dealt();
    let call = |s: &[u8]| verdict(groups::load(&k.description, &k.kid, 9, s, &k.host_keys[9]));
    let (set, shares) = ([0, 1, 2, 3, 4, 5, 9], (0..6).map(|i| kit::share(&k.signer(i))).collect::<Vec<_>>());
    let (factor, weights) = (inverse(weight(&set, 9, 0)), [0, 1, 2, 3, 4, 5].map(|i| weight(&set, i, 0)));
    let play = |(marks, name)| {
        let mut host = Host::new(marks, false, k.strings[9].clone(), &call);
        let mut s1 = vec![[0; 256]; 7];
        for p in 0..7 * 256 {
            let known: i64 =
                (0..6).map(|i| weights[i] * i64::from(shares[i][p / 256][p % 256]) % PRIME).sum();
            let value = |s: i64| (s - known).rem_euclid(PRIME) * factor % PRIME;
            let mut left: Vec<i64> = (-64..65).collect();
            while left.len() > 1 && !host.mark {
                let lean = |b: usize| {
                    let side = |s: &i64| (2 * (value(*s) >> b & 1) - 1) << (40 - s * s / 120);
                    let splits = left.iter().any(|&s| (value(s) ^ value(left[0])) >> b & 1 == 1);
                    (!splits, left.iter().map(side).sum::<i64>().abs())
                };
                let b = (0..20).min_by_key(|&b| lean(b)).unwrap();
                let one = host.bit(8 * (RECORD + 32 * 19) + 20 * p + b).unwrap();
                left.retain(|&s| (value(s) >> b & 1 == 1) == one);
            }
            s1[p / 256][p % 256] = mldsa::ring::from_signed(left[0] as i32);
        }
        let forged = if judge::forges(k.group().public_key(), &s1) { "a forgery" } else { "no forgery" };
        format!("row 215, {name}: {forged} after {} starts", host.starts)
    };
    compare(
        "blind writes on the share",
        &[(Marks::Never, "no mark"), (Marks::Before, "mark first")].map(play),
        STORED,
    );
}

/// Whether a description for a deal holds these keys at one of the places of its parties.
fn placed(d: &[u8], keys: &[u8]) -> bool {
    d[77 + 2592..].chunks(keys.len()).any(|x| x == keys)
}
/// A false description reaches the host of party 9, and then the true one. One lacks its keys, and one holds them from
/// the place of the dealer's key on. A host may look for a kept copy of the keys before it writes a mark.
#[test]
fn a_false_description_stops_a_party_unless_its_host_compares() {
    let (row, seeds) = (Row::find(215).unwrap(), Seeds::Fixed("marks"));
    let (c, lacks) =
        (Committee::new(&row, seeds, 1), Committee::new(&row, Seeds::Fixed("other"), 1).description);
    let (keys, mut moved) = (groups::enrol(&c.seeds[9]).unwrap(), lacks.clone());
    moved[77..77 + keys.len()].copy_from_slice(&keys);
    let call = |d: &[u8]| verdict(Receiver::start(&c.seeds[9], d, &[1; 64]));
    let play = |(look, wrong): (usize, usize)| {
        let mut host = Host::new(Marks::Before, false, Vec::new(), &call);
        let mut start = |d: &[u8]| {
            host.disk = d.to_vec();
            let finds = [true, d.windows(keys.len()).any(|w| w == keys), placed(d, &keys)][look];
            if finds { host.start() } else { Some(false) }
        };
        assert_eq!(start([&lacks, &moved][wrong]), Some(false));
        let got = start(&c.description).map_or("is barred by a mark", |x| if x { "passes" } else { "fails" });
        let (look, wrong) =
            (["no look", "look anywhere", "look at the places"][look], ["lacking", "moved"][wrong]);
        format!("row 215, keys {wrong}, {look}: the true start {got}")
    };
    compare("false description", &[(0, 0), (1, 0), (1, 1), (2, 0), (2, 1)].map(play), STORED);
}

/// The writer aims at the lasting seed. The host looks for keys that it forms from the seed, or for a kept copy. It then
/// keeps the mark after Abort::Fault alone, as the README of the crate words the duty, or after each refusal of the seed,
/// as Table 13 does. variants/earned-keys-refusal.toml gives the call another refusal, as a sibling of the crate could
/// (security/attacks.md, "Guards that open a road").
#[test]
fn blind_writes_on_a_lasting_seed() {
    let c = Committee::new(&Row::find(215).unwrap(), Seeds::Fixed("marks"), 1);
    let start = |s: &[u8]| verdict(Receiver::start(s.try_into().unwrap(), &c.description, &[1; 64]));
    let formed = |s: &[u8]| {
        let finds = placed(&c.description, &groups::enrol(s.try_into().unwrap()).unwrap());
        if finds { start(s) } else { (false, false) }
    };
    let by_table = |s: &[u8]| if start(s).0 { (true, false) } else { (false, true) };
    let read = |call| Host::new(Marks::Before, false, c.seeds[9].to_vec(), call).reads(0, 512);
    let lines = [
        format!("row 215, keys formed anew: {}", read(&formed)),
        format!("row 215, kept copy, mark kept after Abort::Fault: {}", read(&start)),
        format!("row 215, kept copy, mark kept after a refusal of the seed: {}", read(&by_table)),
    ];
    compare("blind writes on a seed", &lines, STORED);
}

/// A false dealer tries deals until all its tests pass and a set of party 9 reads a copy whose draw fails. It opens
/// its own parcels. A draw fails with a chance under 2^-119, which variants/earned-keys-search-*.toml raise.
#[test]
#[ignore = "time"]
fn a_false_dealer_searches_for_seeds_on_which_a_new_set_fails() {
    let c = Committee::new(&Row::find(206).unwrap(), Seeds::Fixed("search"), 1);
    let (asks, did, key) = (c.asks(9), groups::description_id(&c.description), [1; 32]);
    let tried = spread((0..40).collect(), |draw| {
        let fresh = source("deal", 0, draw);
        let deal = Deal::new(&c.dealer, &c.description, &asks, &fresh).ok()?;
        let ss = probe::of_deal(&deal, &c.dealer, &fresh)
            .into_iter()
            .filter(|x| x.0 == "shared key")
            .nth(9)
            .unwrap();
        let d = hand_out(deal, 10, 1).ok()?;
        let (ct, boxed) = (&d.parcels[9][..KEM], &d.parcels[9][KEM + RECORD..d.parcels[9].len() - SIG]);
        let pad = common::steps::long("parcel-pad", &[&did, &le2(9), ct, &ss.1], boxed.len());
        let string = probe::sealed(&key, 2, &[d.record.clone(), xor(boxed, &pad)].concat());
        let s = groups::load(&c.description, &d.kid, 9, &string, &key).unwrap();
        let fails = sets(10, 7).into_iter().filter(|x| x.contains(&9) && !plays::forms(&s, mask(x)));
        Some((d, fails.collect::<Vec<_>>()))
    });
    let passed: Vec<_> = tried.into_iter().flatten().collect();
    let found: usize = passed.iter().map(|x| x.1.len()).sum();
    let mut lines = vec![format!("row 206: {} of 40 deals pass, with {found} such sets", passed.len())];
    if let Some((d, fails)) = passed.into_iter().find(|x| !x.1.is_empty()) {
        let take =
            |i: usize| c.receiver(i, 9).0.take(&d.parcels[i], &host_key(i)).ok().unwrap().string().to_vec();
        let (strings, host_keys) = ((0..10).map(take).collect(), (0..10).map(host_key).collect());
        let keys =
            Keys { description: c.description.clone(), kid: d.kid, record: d.record, host_keys, strings };
        let all: Vec<_> = (0..10).map(|i| keys.signer(i)).collect();
        let sound = |x: &Vec<usize>| x.contains(&9) && x.iter().all(|&i| plays::forms(&all[i], mask(x)));
        let mut w =
            World::new(&common::Keys::Dealt(keys), &common::files::stored(), Seeds::Fixed("search"), 0);
        let mut open = |set: &[usize]| {
            w.meet(mask(set));
            w.open(&mut Meter::new(10), mask(set), Phase::Online)
        };
        let other = open(&sets(10, 7).into_iter().find(sound).unwrap()).is_ok();
        let fault = matches!(open(&fails[0]), Err(Halt::Party(9, Silence::Aborted(Abort::Fault))));
        lines.push(format!("row 206: all ten take and load; another set opens {other}; party 9 ends in a fault on this one {fault}"));
    }
    compare("search of a false dealer", &lines, STORED);
}
