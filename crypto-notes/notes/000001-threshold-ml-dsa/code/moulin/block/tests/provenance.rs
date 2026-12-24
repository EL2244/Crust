//! Where the hidden values of a block come from. Each secret stream serves once, each share leaves under a fresh pad,
//! each nonce lifts on dithers of its own, the public signs follow toss 1, and sid follows the task. No test here
//! compares pinned bytes.
mod common;

use std::collections::{BTreeMap, BTreeSet};

use common::block;
use common::unaided::lies::{Log, bytes, watch};
use common::unaided::view::{centred, s1_mod_q};
use common::unaided::{Group, Ready, keygen, lucky, sign};
use harness::Meter;
use harness::seed::Seeds;
use moulin_block::suite::{LARGE, SMALL, Ten};
use moulin_block::{BLOCKS, Eighteen, Suite, Tables, WIDE_BLOCKS, read_task};
use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Fq, P, Q};
use moulin_core::fips::{LEN_K, LEN_L};
use moulin_core::gauss::widths::square;
use moulin_core::hash::watch::{Call, calls};
use moulin_core::lift::phase;
use moulin_core::ntt::inverse_each;
use moulin_core::pack::read_values;
use moulin_core::params::Params;
use moulin_mpc::coins::Coins;
use moulin_mpc::commitment;
use moulin_mpc::hash::{hash, hash_owned, spans};
use moulin_mpc::labels::{Echo, SID, VIEW};
use moulin_mpc::rounds::CHECK_SHARE;
use moulin_mpc::testing::sum;
use moulin_mpc::toss::Coin;
use moulin_unaided::engine::Plain;
use moulin_unaided::online::PACKED;
use moulin_unaided::placement::KEY_WITH_MACS;
use moulin_unaided::{Crs, Prepared};

const SEEDS: Seeds = Seeds::Fixed("provenance");

/// A meter that runs all parties on this thread, with its log.
fn watched(n: usize) -> (Meter, Log) {
    let mut meter = Meter::new(n).with_threaded_parties();
    let log = watch(&mut meter, |_, _| ());
    (meter, log)
}

/// A key of 2 of n, with tables for all n parties.
fn keyed<S: Suite>(n: usize, set: u8) -> (Tables<S>, Group) {
    let mut crs = Crs::new();
    let group = lucky(|k| keygen::<Plain>(&mut Meter::new(n), &mut crs, (2, n), set, SEEDS, k)).unwrap();
    let mut tables = Tables::new(crs);
    tables.prepare(&group.committee, &group.key, &group.committee.indices()).unwrap();
    (tables, group)
}

/// One block on all parties of the group, in a world where the chosen calls give other output.
fn turned<S: Suite>(
    (tables, group): &(Tables<S>, Group),
    chosen: impl Fn(&Call) -> bool + 'static,
) -> (Ready, Log, Vec<Call>) {
    let ((mut meter, log), all) = (watched(group.committee.size()), group.committee.indices());
    let (ready, made) = calls(chosen, || block::<Plain, S>(&mut meter, tables, group, &all, SEEDS, 0));
    (ready.unwrap(), log, made)
}

/// The count of keyed streams by purpose. A party's own stream must open once, and a pair's at both ends.
fn streams(all: &[Call]) -> BTreeMap<String, usize> {
    let mut inputs = BTreeMap::<_, (String, usize)>::new();
    for call in all.iter().filter(|call| call.prf || call.label == "u/draw") {
        let step = match &call.label[..] {
            "u/draw" => &call.parts[1][..],
            "u/coins" => &call.parts[3][..],
            "u/nonce" => b"own",
            _ => b"",
        };
        let name = format!("{} {}", &call.label["u/".len()..], String::from_utf8_lossy(step));
        inputs.entry(call.input).or_insert((name, 0)).1 += 1;
    }
    let mut counts = BTreeMap::new();
    for (name, opened) in inputs.into_values() {
        let own = ["draw", "coins", "nonce own"].iter().any(|own| name.starts_with(own));
        assert_eq!(opened, if own { 1 } else { 2 }, "{name}");
        *counts.entry(name).or_default() += 1;
    }
    counts
}

/// Three blocks under one key, with two requests each. The first two take the same fresh bytes at two parties.
#[test]
fn each_secret_stream_serves_once() {
    let ((tables, group), mut meter) = (keyed::<Ten>(4, BLOCKS), watched(4).0);
    let work = || {
        let mut live = 0;
        for (signers, number) in [([1, 2, 3], 0), ([1, 2, 4], 0), ([1, 2, 3], 1)] {
            let mut ready =
                block::<Plain, Ten>(&mut meter, &tables, &group, &signers, SEEDS, number).unwrap();
            let left = ready.coordinator.left();
            for request in [&left[..1], &left[1..]] {
                sign(&mut meter, &mut ready, request, b"message").unwrap();
            }
            live += left.len();
        }
        live
    };
    let (live, all) = calls(|_| false, work);
    // The three blocks have nine signers and nine pairs of signers in all.
    let due = [
        ("nonce own", 9),
        ("coins early", 9),
        ("coins dither", 9),
        ("coins check", 9),
        ("draw engine", 4 * 9),
        ("draw upload", 9),
        ("draw products", 9),
        ("draw piece", 3 * 9),
        ("draw toss-rnd", 3 * 9),
        ("draw dither", 8 * 3 * live),
        ("draw check-rnd", 9),
        ("prep ", 9 * 9),
        ("share ", 9),
        ("nonce-pad ", 9),
        ("load ", 9),
        ("check ", 9),
        ("online ", 8 * 9),
    ];
    let mut found = streams(&all);
    assert!(found.remove("echo ").is_some());
    assert_eq!(found, BTreeMap::from(due.map(|(name, count)| (name.to_string(), count))));
}

/// The nonce x of an attempt, from the shares of its test row.
fn nonce(ready: &Ready, number: u8) -> Vec<i64> {
    let mut x = sum(&Vec::from_iter(ready.signers.iter().map(|signer| signer.carried(number).unwrap().0)));
    inverse_each(&mut x[..COORDINATES]);
    x[..COORDINATES].iter().map(|x| x.centred()).collect()
}

/// The nonce mod q less the scaled x, which is the sum of the signers' dithers. Its second part follows from w, to
/// within rounding.
fn dithers(group: &Group, params: &Params, ready: &Ready, number: u8) -> [Vec<f64>; 2] {
    let held = Vec::from_iter(ready.signers.iter().map(|p| p.attempts()[number as usize].as_ref().unwrap()));
    let (public, matrix, x) = (&held[0].public, group.key.key.matrix(), nonce(ready, number));
    let packed =
        |j: usize| held.iter().fold(held[0].masked_w[j], |w, own| w + own.rows.digits.mask(j / 3, j % 3));
    let mut y = Vec::from_iter((0..LEN_L).map(|j| held.iter().fold(public[j], |y, own| y + own.y[j])));
    let (ay, open) = (matrix.times(&y), matrix.times(&public[..LEN_L]));
    let w = |j: usize| {
        ((packed(j / 2).value() >> (21 * (j % 2))) + phase(open[j] + public[LEN_L + j]) as u64) & 0x3fff
    };
    y.extend((0..LEN_K).map(|j| Fq::reduce((w(j) * Q as u64 + (1 << 13)) >> 14) - ay[j]));
    let error = |g: usize| centred(y[g]) as f64 - x[g] as f64 * params.lift(g) as f64 * Q as f64 / P as f64;
    [(0..LEN_L).map(error).collect(), (LEN_L..COORDINATES).map(error).collect()]
}

/// The mean square of these values over that which t dithers of this part and the roundings of w give.
fn ratio(params: &Params, t: usize, part: usize, values: &[f64]) -> f64 {
    let one = 13.2 * 13.2 * square(params.dithers[part]) as f64 / (P as f64).powi(2);
    let due = t as f64 * one + (part * (t + 1)) as f64 * (Q as f64 / 16_384.0).powi(2) / 12.0;
    values.iter().map(|e| e * e).sum::<f64>() / values.len() as f64 / due
}

fn correlation(a: &[f64], b: &[f64]) -> f64 {
    let dot = |a: &[f64], b: &[f64]| a.iter().zip(b).map(|(a, b)| a * b).sum::<f64>();
    let count = a.len().min(b.len());
    dot(a, b) / (dot(&a[..count], &a[..count]) * dot(&b[..count], &b[..count])).sqrt()
}

/// Whether each part of each attempt has its due width, alone and over the block, and no two are tied.
fn lifted_apart(group: &Group, params: &Params, ready: &Ready) -> bool {
    let (left, t) = (ready.coordinator.left(), ready.signers.len());
    let all = Vec::from_iter(left.iter().map(|&number| dithers(group, params, ready, number)));
    let wide = |part: usize| {
        let each = Vec::from_iter(all.iter().map(|both| ratio(params, t, part, &both[part])));
        let mean = each.iter().sum::<f64>() / each.len() as f64;
        each.iter().all(|x| (x - 1.0).abs() < 0.2) && (mean - 1.0).abs() < 0.18 / (each.len() as f64).sqrt()
    };
    let all = all.concat();
    let apart = |i: usize| all[..i].iter().all(|other| correlation(&all[i], other).abs() < 0.17);
    wide(0) && wide(1) && (0..all.len()).all(apart)
}

#[test]
fn nonces_lift_on_dithers_of_their_own_and_the_key_shares_sum_to_the_key() {
    for (set, t, params, other) in [(BLOCKS, 2, SMALL, LARGE), (WIDE_BLOCKS, 3, LARGE, SMALL)] {
        let keyed = keyed::<Ten>(t, set);
        let (ready, group) = (turned(&keyed, |_| false).0, &keyed.1);
        let left = ready.coordinator.left();
        assert!(left.len() > 7 && lifted_apart(group, &params, &ready));
        for both in left.iter().map(|&number| dithers(group, &params, &ready, number)) {
            let shifted = |a: &Vec<f64>| (1..=a.len() / 2).all(|lag| correlation(a, &a[lag..]).abs() < 0.25);
            assert!(both.iter().all(shifted), "places of a dither are tied");
        }
        let shares = (0..LEN_L).map(|j| ready.signers.iter().fold(Fq::ZERO, |x, p| x + p.key_share()[j]));
        assert!(shares.eq(s1_mod_q(group, &[1, 2])));
        // Controls: the widths of the other set, and those of the other part.
        let widths = |dithers| lifted_apart(group, &Params { dithers, ..params }, &ready);
        assert!(!widths(other.dithers) && !widths([params.dithers[1], params.dithers[0]]));
    }
}

/// The block of the specification, where the numbers of dithers pass one byte.
#[test]
fn each_of_the_238_attempts_has_streams_and_dithers_of_its_own() {
    let keyed = keyed::<Eighteen>(2, BLOCKS);
    let (ready, _, all) = turned(&keyed, |_| false);
    let live = ready.coordinator.left().len();
    assert!(live > 230 && streams(&all)["draw dither"] == 8 * 2 * live);
    assert!(lifted_apart(&keyed.1, &SMALL, &ready));
}

/// The messages of the parties, or those to them.
fn sent(log: &Log, from_party: bool) -> Vec<Vec<u8>> {
    log.borrow().iter().filter(|(hop, _)| hop.from_party == from_party).map(|x| x.1.clone()).collect()
}

fn moved(a: &[u8], b: &[u8]) -> Vec<u64> {
    read_values::<Fp>(a).into_iter().zip(read_values::<Fp>(b)).map(|(a, b)| (a - b).value()).collect()
}

/// Other pads move each value that a signer sends in the eight rounds of the program, the loading and the four online
/// rounds. No move comes twice, and the sums stay.
#[test]
fn each_share_leaves_under_a_pad_of_its_own() {
    let (tables, group) = keyed::<Ten>(3, BLOCKS);
    let [a, b] = [&[][..], &["u/prep", "u/load", "u/online"]].map(|pads| {
        let (mut meter, log) = watched(3);
        let work = || {
            let mut ready = block::<Plain, Ten>(&mut meter, &tables, &group, &[1, 2, 3], SEEDS, 0).unwrap();
            let left = ready.coordinator.left();
            sign(&mut meter, &mut ready, &left, b"message").unwrap();
        };
        calls(move |call| call.prf && pads.contains(&&call.label[..]), work);
        log
    });
    assert!(sent(&a, false) == sent(&b, false), "the pads cancel in each sum");
    let (a, b) = (sent(&a, true), sent(&b, true));
    let padded = Vec::from_iter(a.iter().zip(&b).filter(|(a, b)| a != b));
    assert_eq!(padded.len(), 3 * (8 + 1 + 4));
    let first = Vec::from_iter(padded.iter().step_by(3).flat_map(|(a, b)| moved(a, b)));
    assert!(padded.iter().all(|(a, b)| !moved(a, b).contains(&0)), "a share has no pad");
    assert_eq!(BTreeSet::from_iter(&first).len(), first.len(), "a value of a pad serves twice");
}

/// Another pad moves each value of each opened check share, and the check still passes.
#[test]
fn each_check_share_opens_under_a_pad() {
    let keyed = keyed::<Ten>(3, BLOCKS);
    let opened = |turn: bool| {
        let (ready, log, _) = turned(&keyed, move |call| turn && call.label == "u/check");
        let from = sent(&log, true);
        let (commitments, openings) = from[from.len() - 6..].split_at(3);
        Vec::from_iter((0..3).map(|place| {
            let (listed, opening) = (&commitments[place][..64 + CHECK_SHARE], &openings[place][..64]);
            let channel = ready.coordinator.channel();
            let (value, holds) =
                commitment::open(channel, place, Echo::LoadOpen, listed, opening, CHECK_SHARE);
            assert!(holds);
            value
        }))
    };
    let (a, b) = (opened(false), opened(true));
    assert!(a == opened(false), "the control: the same pads give the same shares");
    let moves = Vec::from_iter(a.iter().zip(&b).flat_map(|(a, b)| moved(a, b)));
    assert!(moves.len() == 9 && !moves.contains(&0), "a check share has no pad");
    assert_eq!(BTreeSet::from_iter(&moves).len(), 9, "a value of the pad serves twice");
}

/// The pads on the nonces and on the share of s1 mod q move what a signer keeps, and not the sums.
#[test]
fn kept_shares_of_nonce_and_key_lie_under_pads() {
    let keyed = keyed::<Ten>(3, BLOCKS);
    let base = turned(&keyed, |_| false).0;
    let parts: [fn(&Prepared, u8) -> &[Fq]; 2] =
        [|p, _| p.key_share(), |p, number| &p.attempts()[number as usize].as_ref().unwrap().y];
    for (pad, label) in ["u/share", "u/nonce-pad"].into_iter().enumerate() {
        let other = turned(&keyed, move |call| call.label == label).0;
        for (number, part) in base.coordinator.left().into_iter().flat_map(|a| [(a, 0), (a, 1)]) {
            let moved = |p: usize, j: usize| {
                parts[part](&base.signers[p], number)[j] - parts[part](&other.signers[p], number)[j]
            };
            let still = |p: usize| (0..LEN_L).filter(|&j| centred(moved(p, j)).abs() < 100).count();
            assert!((0..3).all(|p| if part == pad { still(p) < 3 } else { still(p) == LEN_L }));
            assert!((0..LEN_L).all(|j| centred(moved(0, j) + moved(1, j) + moved(2, j)).abs() < 4));
        }
    }
}

/// The pad on the nonces shows in what a signer lifts: in its share of y, and through its share of w in that of y'.
/// Each move is read in steps of q/4,096 at the lift of part 1, and no run of six moves may recur.
#[test]
fn the_pad_on_the_nonces_is_fresh_at_each_place_of_each_attempt() {
    let keyed = keyed::<Ten>(2, BLOCKS);
    let [(a, a_log, _), (b, b_log, _)] =
        [false, true].map(|turn| turned(&keyed, move |call| turn && call.label == "u/nonce-pad"));
    let (live, mut steps) = (a.coordinator.left(), Vec::new());
    let loading = |log: &Log| {
        let length = bytes(KEY_WITH_MACS + PACKED * live.len());
        read_values::<Fp>(sent(log, true).iter().find(|message| message.len() == length).unwrap())
    };
    let (a_sent, b_sent, step) =
        (loading(&a_log), loading(&b_log), |x: Fq| x.value() as u64 * 4_096 / Q as u64);
    for (k, &number) in live.iter().enumerate() {
        let y = |p: &Ready| p.signers[0].attempts()[number as usize].as_ref().unwrap().y.to_vec();
        let dy = Vec::from_iter(y(&a).into_iter().zip(y(&b)).map(|(a, b)| a - b));
        steps.extend(dy.iter().map(|&x| step(x)));
        let ady = keyed.1.key.key.matrix().times(&dy);
        for j in 0..LEN_K {
            let at = KEY_WITH_MACS + PACKED * k + j / 2;
            let both = (a_sent[at] - b_sent[at]).centred() + (1 << 20);
            let phase = if j % 2 == 0 { both % (1 << 21) - (1 << 20) } else { both >> 21 };
            steps.push(step(
                (Fq::from_i64((phase.rem_euclid(1 << 14) * Q as i64) >> 14) - ady[j]) * Fq::from_i64(4),
            ));
        }
    }
    let mut places = vec![Vec::new(); 4_096];
    steps.windows(6).for_each(|run| places[run[0] as usize].push(run));
    let near = |a: &[u64], b: &[u64]| a.iter().zip(b).all(|(a, b)| (a + 4_098 - b) % 4_096 <= 4);
    let twice = |run: &[u64]| {
        let close = (0..5).flat_map(|d| &places[(run[0] as usize + 4_094 + d) % 4_096]);
        close.filter(|other| near(run, other)).count() > 1
    };
    assert!(live.len() > 7 && !steps.windows(6).any(twice));
}

/// The coins of party i, before sid is known.
fn coins(group: &Group, i: usize) -> Coins {
    Coins::new(group.identities[i].coin_secret(), &SEEDS.get("block", i, 0))
}

/// The share of places at which two blocks have the same nonce.
fn alike(a: &Ready, b: &Ready) -> f64 {
    let left = a.coordinator.left();
    let same = |&n: &u8| nonce(a, n).into_iter().zip(nonce(b, n)).filter(|(x, y)| x == y).count();
    left.iter().map(same).sum::<usize>() as f64 / (COORDINATES * left.len()) as f64
}

#[test]
fn the_public_signs_follow_the_total_of_toss_1() {
    let keyed = keyed::<Ten>(2, BLOCKS);
    let (base, _, all) = turned(&keyed, |_| false);
    // The total is the sum of the two pieces. Both signers and the coordinator open the stream of each direction.
    let (sid, mut total, mut carry) = (*base.coordinator.sid(), [0; 64], 0);
    let pieces = [0, 1].map(|i| {
        let mut coins = coins(&keyed.1, i);
        coins.derive(&sid);
        calls(|_| false, || coins.early(b"piece", 1).unwrap().bytes::<64>())
    });
    for k in 0..64 {
        carry += pieces[0].0[k] as u32 + pieces[1].0[k] as u32;
        (total[k], carry) = (carry as u8, carry >> 8);
    }
    let directions = 64..64 + Ten::PROFILE.directions;
    let due = calls(|_| false, || directions.for_each(|i| drop(Coin::on(sid, 1, total).stream(i, 0)))).1;
    let opened = all.iter().filter(|call| call.label == "u/toss" && call.parts[3][0] >= 64);
    let mut opened = Vec::from_iter(opened.map(|call| call.input));
    let mut thrice = Vec::from_iter(due.iter().flat_map(|call| [call.input; 3]));
    opened.sort_unstable();
    thrice.sort_unstable();
    assert!(thrice.len() == 33 && opened == thrice);
    // Either signer's piece moves the nonces, and so does the stream of one direction.
    for input in [pieces[0].1[0].input, pieces[1].1[0].input, due[0].input, due[10].input] {
        assert!(alike(&base, &turned(&keyed, move |call| call.input == input).0) < 0.01);
    }
    // Control: the pieces of the later tosses leave the nonces as they are.
    let later = |call: &Call| call.label == "u/draw" && call.parts[1] == b"piece" && call.parts[2][0] > 1;
    assert!(alike(&base, &turned(&keyed, later).0) == 1.0);
}

/// The nonces of round 0, sid, the first digest and the keys of coins read the task with its kind 5. Dithers and the
/// pads of loading read the digest that follows the final check.
#[test]
fn sid_follows_the_task_and_loading_follows_the_final_check() {
    let keyed = keyed::<Ten>(2, BLOCKS);
    let (ready, log, all) = turned(&keyed, |_| false);
    let (from, to) = (sent(&log, true), sent(&log, false));
    let (task, listed) = (&to[0], &to[2]);
    let parts = Vec::from_iter(spans(task, 6).unwrap().iter().map(|span| span.of(task).to_vec()));
    let batch = read_task(task).unwrap();
    assert!(parts[1] == [5] && batch.parts()[1] == [2]);
    for i in 0..2 {
        assert!(
            from[i] == coins(&keyed.1, i).nonce_of(&parts) && from[i] != coins(&keyed.1, i).nonce(&batch)
        );
    }
    let sid = hash_owned(SID, &[parts, from[..2].to_vec()].concat());
    assert!(*listed == from[..2].concat() && sid != batch.sid(listed));
    assert!(*ready.coordinator.sid() == sid && ready.signers.iter().all(|signer| *signer.sid() == sid));
    let count = |label: &str, part: usize, value: &[u8]| {
        all.iter().filter(|call| call.label == label && call.parts[part] == value[..16]).count()
    };
    assert_eq!([count("u/view", 0, &hash(VIEW, &[&sid, listed])), count("u/coins", 2, &sid)], [3, 6]);
    // The last three replies of the twenty rounds answer the loading and the check of the key.
    let mut digests =
        Vec::from_iter(all.iter().filter(|call| call.label == "u/view").map(|call| &call.parts[0]));
    let checked = digests.split_off(digests.len() - 3 * 3)[0];
    let dithers = 8 * 2 * ready.coordinator.left().len();
    let dither = |call: &&Call| call.label == "u/draw" && call.parts[1] == b"dither";
    assert!(all.iter().filter(dither).filter(|call| call.parts[3] == *checked).count() == dithers);
    assert_eq!(["u/load", "u/share", "u/nonce-pad"].map(|pad| count(pad, 3, checked)), [2; 3]);
}

/// Each name of an echo serves at one digest, and a ready block keeps the digest that takes in the last reply.
#[test]
fn echoes_have_names_of_their_own_and_requests_follow_the_last_reply() {
    let keyed = keyed::<Ten>(2, BLOCKS);
    let (base, _, all) = turned(&keyed, |_| false);
    let echoes = all.iter().filter(|call| call.label == "u/echo");
    let named = BTreeSet::from_iter(echoes.map(|call| (&call.parts[1][..], &call.parts[4])));
    let names: [&[u8]; 6] = [b"final", b"load-commit", b"load-open", b"toss-1", b"toss-2", b"toss-3"];
    assert!(named.iter().map(|echo| echo.0).eq(names));
    let kept = |ready: &Ready| {
        let digest = ready.coordinator.channel().digest;
        assert!(ready.signers.iter().all(|signer| signer.channel().digest == digest));
        digest
    };
    let last = all.iter().rfind(|call| call.label == "u/view").unwrap().input;
    assert!(kept(&base) != kept(&turned(&keyed, move |call| call.input == last).0));
    assert!(kept(&base) == kept(&turned(&keyed, |_| false).0));
}
