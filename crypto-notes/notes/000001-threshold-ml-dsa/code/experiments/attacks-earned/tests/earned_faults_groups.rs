//! Faults in the five rounds and in a deal of rime-earned on small groups (row 205, 7 of 10 on groups of two). A fault is
//! armed for one step of one party or of the dealer, under a number that a file in variants/ gives to a place in the crate.
//! The crate as built knows no such number, so there the same play runs with no fault, as a control.
#[path = "common/earned.rs"]
mod common;
#[allow(dead_code)]
#[path = "common/judge.rs"]
mod judge;
#[path = "common/earned_faults_tools.rs"]
mod tools;

use attacks_earned::{report, source};
use common::groups::Committee;
use harness::seed::Seeds;
use mldsa::encode::unpack;
use rime_earned::groups::{self, Deal, Dealt, Receiver, probe, run};
use rime_earned::hooks::slip_set;
use rime_earned::{Row, Signer};
use std::panic::{AssertUnwindSafe, catch_unwind};
use tools::*;

const SEEDS: Seeds = Seeds::Fixed("faults on groups");
const HOST: Key = [5; 32];
const SEVEN: u64 = 0b111_1111;
/// Bytes of a key or ciphertext of ML-KEM-1024, of a record, and of a store up to its share.
const KEM: usize = 1568;
const RECORD: usize = 6182;
const SHARE: usize = 32 * 19;

#[track_caller]
fn says(name: &str, outcome: Result<String, String>, expected: &str) {
    report(format!("{name}: {}", outcome.unwrap_or_else(|why| why)), &format!("{name}: {expected}"));
}
fn armed<T>(number: u8, step: impl FnOnce() -> T) -> T {
    slip_set(number, 1);
    let out = step();
    slip_set(0, 0);
    out
}
fn yes(x: bool) -> &'static str {
    if x { "yes" } else { "no" }
}
fn row() -> Row {
    Row::find(205).expect("a row")
}
fn ints(x: &[[i32; 256]]) -> Ints {
    x.iter().map(|p| p.map(i64::from)).collect()
}
fn share(s: &Signer) -> Ints {
    ints(&probe::formed(s, SEVEN).expect("a share").1)
}
fn signs(pk: &[u8], s1: &Ints) -> &'static str {
    if judge::forges(pk, &lifted(&centred(s1, PRIME))) { "a forgery verifies" } else { "no forgery" }
}
/// The own copy of party i from its own seed, the noise from the secret of its part, and the part from both.
fn copy(i: usize, seed: &[u8], sid: &[u8], salt: &[u8]) -> Ints {
    let (set, steps) = ((1u64 << i).to_le_bytes(), probe::numbers(&row()).0[0]);
    let root = hx("root", &[sid, &set, seed], 64);
    sample((steps[0], 1), (steps[1], 1), 7, 8, |len| hx("copy", &[salt, &set, &set, &root], len))
}
fn noise(i: usize, secret: &[u8], salt: &[u8]) -> Ints {
    sample((128 << 10, 1), (128 << 10, 1), 7, 8, |len| {
        hx("centre", &[salt, &(1u64 << i).to_le_bytes(), secret], len)
    })
}
fn part(copy: &Ints, noise: &Ints) -> Ints {
    plus(copy, 1, noise)[..7].iter().map(|p| p.map(|v| (v + 64).div_euclid(128))).collect()
}
/// The share of party i under its weight among the first seven, from the bytes of its store.
fn weighted(store: &[u8], i: usize) -> Ints {
    let power = |b: i64, e: i64| {
        (0..20).rev().fold(1, |r, k| r * r % PRIME * if e >> k & 1 == 1 { b } else { 1 } % PRIME)
    };
    let factor = |j: i64| (j + 1) * power((j - i as i64).rem_euclid(PRIME), PRIME - 2) % PRIME;
    let weight = (0..7).filter(|&j| j != i as i64).fold(1, |w, j| w * factor(j) % PRIME);
    (0..7).map(|l| unpack(store, SHARE + 640 * l, 20).map(|v| i64::from(v) * weight % PRIME)).collect()
}

/// A run in which a fault strikes party 0 in the step that forms its message of this round. Nobody cheats. A reader of the
/// record forms values from zeros. The judge takes the part as the key less all other parts, and tests the noise beside
/// the true copy.
fn rounds(number: u8, round: usize) -> Result<String, String> {
    let (own, d) = common::runs::enrolled(&row(), SEEDS);
    let (mut relay, at) =
        (run::Relay::new(&d).expect("a relay"), |i, r| if (i, r) == (0, round) { number } else { 0 });
    let start = |i: usize| {
        armed(at(i, 1), || run::KeyGen::start(&own[i], &d, 1, &source("run", i, 0)).expect("a run"))
    };
    let (mut all, mut sent): (Vec<_>, Vec<_>) = (0..10).map(start).unzip();
    let (centres, mut others) =
        (all.iter().map(|k| run::probe::centre(k)).collect::<Vec<_>>(), vec![[0; 256]; 7]);
    for r in 2..=4 {
        let step = |(i, (k, m)): (usize, (Box<run::KeyGen>, Vec<u8>))| match armed(at(i, r), || k.reply(&m)) {
            Ok(run::Next::Round(k, out)) => Ok((k, out)),
            _ => Err(format!("party {i} ends before message {r}")),
        };
        let replies = relay.round(&sent).expect("replies");
        (all, sent) = all
            .into_iter()
            .zip(replies)
            .enumerate()
            .map(step)
            .collect::<Result<Vec<_>, _>>()?
            .into_iter()
            .unzip();
        if r == 3 {
            (1..10).for_each(|i| others = plus(&others, 1, &ints(&run::probe::part(&all[i], &centres[i]))));
        }
    }
    let last = |(k, m): (Box<run::KeyGen>, Vec<u8>)| match k.reply(&m) {
        Ok(run::Next::Certified(x)) => (x.string(&HOST).expect("a string").bytes().to_vec(), x.release()),
        _ => panic!("a certification"),
    };
    let (strings, sent): (Vec<_>, Vec<_>) =
        all.into_iter().zip(relay.round(&sent).expect("replies")).map(last).unzip();
    let (certificate, (record, kid)) =
        (relay.round(&sent).expect("replies").remove(0), relay.record().expect("a record"));
    let load = |i: usize| run::load(&d, &kid, i as u16, &strings[i], &HOST, &certificate).expect("a key");
    let keys: Vec<_> = (0..10).map(load).collect();
    let key = centred(&keys[..7].iter().fold(vec![[0; 256]; 7], |sum, s| plus(&sum, 1, &share(s))), PRIME);
    assert!(judge::forges(keys[0].group().public_key(), &lifted(&key)));
    let (true_part, true_copy) = (plus(&key, -1, &others), ints(&probe::sum_with(&keys[0], 0)));
    let (sid, salt) = (&record[64..128], &record[192..256]);
    let draw = |kind: u8, len| plain("glaze/key-draw", &[&[0; 64], &[kind], &[0; 4]], len);
    let (copies, noise) =
        ([copy(0, &[0; 32], sid, salt), copy(0, &draw(6, 32), sid, salt)], noise(0, &draw(5, 64), salt));
    let pair = |seed: &[u8]| {
        let root = hx("root", &[sid, &3u64.to_le_bytes(), seed], 64);
        let stored = plain("glaze/key-pair", &[&kid, &3u64.to_le_bytes(), &root], 32);
        kappa(&kid, 0, 1, &stored.try_into().expect("a key"))
    };
    let [a, b, c, d] = [
        copies.contains(&true_copy),
        part(&true_copy, &noise) == true_part,
        part(&copies[1], &noise) == true_part,
        [pair(&[0; 32]), pair(&draw(1, 32))].contains(&probe::keys(&keys[0], 1).1),
    ]
    .map(yes);
    Ok(format!("all load; found own copy: {a}, noise: {b}, part: {c}, pair key with party 1: {d}"))
}
#[test]
fn zero_in_a_run() {
    let want = "all load; found own copy: no, noise: no, part: no, pair key with party 1: no";
    says("zero in a run, own seed in round 1", rounds(104, 1), want);
    says("zero in a run, seed for parties 0 and 1 in round 1", rounds(115, 1), want);
    says("zero in a run, secret of the run in round 3", rounds(105, 3), want);
    says("zero in a run, secret of the run in round 1", rounds(106, 1), want);
}

/// A deal in which a fault strikes step 4 or step 5, or the key of the deal between them: the asks, the deal, and the
/// keys of the parties that take and load.
struct Made {
    c: Committee,
    asks: Vec<Vec<u8>>,
    dealt: Dealt,
    keys: Vec<Option<Signer>>,
}
fn deal(four: u8, five: u8, between: bool) -> Result<Made, String> {
    let c = Committee::new(&row(), SEEDS, 1);
    let ask = |i: usize| Receiver::start(&c.seeds[i], &c.description, &source("ask", i, 0)).expect("an ask");
    let (receivers, asks): (Vec<_>, Vec<_>) = (0..10).map(ask).unzip();
    let mut x =
        armed(four, || Deal::new(&c.dealer, &c.description, &asks, &source("deal", 0, 0))).expect("a deal");
    probe::flip(&mut x, if between { 10 } else { 0 });
    let drawn = (0..10)
        .map(|i| x.drawn(i))
        .collect::<Result<_, _>>()
        .map_err(|e| format!("the deal ends with {e:?}"))?;
    let dealt = armed(five, || catch_unwind(AssertUnwindSafe(|| x.finish(drawn))))
        .map_err(|_| "the dealer stops with a panic")?
        .expect("parcels");
    let take = |(i, r): (usize, Receiver)| {
        let taken = r.take(&dealt.parcels[i], &HOST).ok()?;
        groups::load(&c.description, &dealt.kid, i as u16, taken.string(), &HOST).ok()
    };
    let keys = receivers.into_iter().enumerate().map(take).collect();
    Ok(Made { c, asks, dealt, keys })
}
impl Made {
    fn says(&self, rest: &str) -> String {
        format!("{} load; {rest}", self.keys.iter().flatten().count())
    }
    fn signs(&self, s1: &Ints) -> &'static str {
        signs(
            groups::group(&self.c.description, &self.dealt.kid, &self.dealt.record)
                .expect("a group")
                .public_key(),
            s1,
        )
    }
    /// The box of party i less the pad for this key of ML-KEM and these coins.
    fn open(&self, i: usize, ek: &[u8], coins: &Key) -> Vec<u8> {
        let parcel = &self.dealt.parcels[i];
        let shared = *kem::encapsulate_checked(kem::Set::MlKem1024, ek, coins).expect("a key").1;
        let (did, boxed) =
            (groups::description_id(&self.c.description), &parcel[KEM + RECORD..parcel.len() - 4627]);
        let pad =
            long("parcel-pad", &[&did, &(i as u16).to_le_bytes(), &parcel[..KEM], &shared], boxed.len());
        boxed.iter().zip(pad).map(|(a, b)| a ^ b).collect()
    }
}
/// Draw under a key of zeros.
fn draw(kind: u8, set: u32, len: usize) -> Vec<u8> {
    hx("deal-draw", &[&[0; 64], &[kind], &set.to_le_bytes()], len)
}
fn from_parcels(x: Made) -> String {
    let open = |i: usize| x.open(i, &x.asks[i][..KEM], &draw(4, 1 << i, 32).try_into().expect("coins"));
    let key = (0..7).fold(vec![[0; 256]; 7], |sum, i| plus(&sum, 1, &weighted(&open(i), i)));
    x.says(&format!("from asks and parcels {}", x.signs(&key)))
}
#[test]
fn zero_key_of_a_deal() {
    let names = draw(0, 0, 160);
    let (sid, salt) = (&names[..64], &names[64..128]);
    let one =
        |i: usize| part(&copy(i, &draw(1, 1 << i, 32), sid, salt), &noise(i, &draw(3, 1 << i, 64), salt));
    let key = (0..10).fold(vec![[0; 256]; 7], |sum, i| plus(&sum, 1, &one(i)));
    let line = deal(107, 0, false).map(|x| x.says(&format!("from no message {}", x.signs(&key))));
    says("zero in a deal, key before the draws", line, "10 load; from no message no forgery");
    says(
        "zero in a deal, key in step 5",
        deal(0, 108, false).map(from_parcels),
        "10 load; from asks and parcels no forgery",
    );
    says(
        "zero in a deal, key between two steps",
        deal(0, 0, true).map(from_parcels),
        "the deal ends with Fault",
    );
}
#[test]
fn zero_seed_or_link_key_of_a_deal() {
    let line = deal(109, 0, false).map(|x| {
        let guess = copy(0, &[0; 32], &x.dealt.record[134..198], &x.dealt.record[198..262]);
        let found = x.keys[0].as_ref().is_some_and(|s| ints(&probe::sum_with(s, 0)) == guess);
        x.says(&format!("own copy found: {}", yes(found)))
    });
    says("zero in a deal, own seed of party 0 in step 4", line, "10 load; own copy found: no");
    // Under a key of zeros the second part of the ciphertext shows the coins, one in each value of five bits.
    let line = deal(0, 110, false).map(|x| {
        let v = &x.dealt.parcels[0][1408..KEM];
        let value = |c: usize| (0..5).map(|b| (v[(5 * c + b) / 8] >> ((5 * c + b) % 8) & 1) << b).sum::<u8>();
        let coins = std::array::from_fn(|a| (0..8).map(|b| ((value(8 * a + b) + 8) >> 4 & 1) << b).sum());
        let opened = weighted(&x.open(0, &[0; KEM], &coins), 0);
        let key = x.keys[1..7].iter().flatten().fold(opened, |sum, s| plus(&sum, 1, &share(s)));
        x.says(&format!("from the parcel of party 0 and 6 stores {}", x.signs(&key)))
    });
    says(
        "zero in a deal, link key of party 0 in step 5",
        line,
        "10 load; from the parcel of party 0 and 6 stores no forgery",
    );
}
