//! Faults and unequal builds in key generation for Glaze (section 4 of the specification, and the rules on the tag and on
//! one program in the proof). They lie outside the model. The crate as built has no fault. The files
//! variants/keygen-fault-*.toml add one that strikes on a thread of a certain name, some with a guard dropped.
//! Releases run with all proofs, on dealt coins that are moved into the window and on blocks of two attempts.
mod keygen_common;
use glaze::session::Key;
use glaze_keygen::Abort;
use keygen_common::*;

const FOUR: [usize; 4] = [3, 4, 5, 6];
const HIDDEN: u32 = 0b111;
/// The place of the seeds or entries in the stored string after the party's number.
const BODY: usize = NAMES + 6 * PACKED + 6 * 32;

/// A certified key, with what four cheaters hold and, for the judge, the hidden piece.
struct Live<'a> {
    g: &'a Rig,
    ring: Ring<'a>,
    cert: Vec<u8>,
    held: Held,
    hidden: Vec<Int>,
}

impl<'a> Live<'a> {
    fn new(g: &'a Rig, apart: Option<(usize, &'static str)>) -> Result<Live<'a>, Stop> {
        let mut ring = g.ring(1);
        ring.apart = apart;
        let names = ring.until(5)?.names();
        let hidden = g.plan.draw(&names, HIDDEN, &g.held(&[0], 1, &ring));
        Ok(Live { g, cert: listed(ring.sent(5)), held: g.held(&FOUR, 1, &ring), hidden, ring })
    }

    /// Load and Keys in a process of party i, on a thread of this name.
    fn key(&self, i: usize, set: &[usize], thread: &str) -> Result<Key, Abort> {
        let end = self.ring.end(i);
        as_thread(thread, || keys(&self.g.plan.load(&end.record, i, &end.string, &self.cert)?, 101, set))
    }

    /// One release of a set in which party i loads on a thread of this name: the challenge and the scaled sum.
    fn release(&self, set: &[usize], i: usize, thread: &str) -> Result<(Int, Vec<Int>), Abort> {
        let keys: Result<Vec<_>, _> =
            set.iter().map(|&j| self.key(j, set, if j == i { thread } else { "sound" })).collect();
        let made = release(self.g, &self.ring.end(0).record, &self.cert, keys?).expect("a pool");
        Ok((made.pick.c, made.scaled(6)))
    }
}

fn refused(e: Abort) -> String {
    format!("Keys refuses ({e:?})")
}

/// One bit of a loaded store changes in memory.
#[test]
fn changed_bit() {
    let set = [0, 1, 2, 3, 4];
    let places = [
        (&[][..], "the hidden seed", BODY),
        (&[], "sid", 64),
        (&[], "the salt", 192),
        (&[0b11111], "a kept share", BODY),
    ];
    for (sets, name, at) in places {
        let g = Rig::new(sets, false);
        let live = Live::new(&g, None).unwrap();
        let sound = live.key(0, &set, "sound").unwrap();
        let kept = |k: Key| format!("the share keeps {} of 2816 values", equal(&k.share, &sound.share));
        let outcome = live.key(0, &set, &format!("flip {at}")).map_or_else(refused, kept);
        report(&format!("a bit of {name}"), &outcome, "the share keeps 2816 of 2816 values");
    }
    let g = Rig::new(&[], false);
    let live = Live::new(&g, None).unwrap();
    // The judge forms the piece of the changed seed, which the cheaters cannot form.
    let mut seed = g.plan.stored(&live.ring.end(0).string)[&HIDDEN];
    seed[0] ^= 1;
    let mut apart = g.plan.draw(&live.ring.names(), HIDDEN, &Held::from([(HIDDEN, seed)]));
    add(&mut apart, -1, &live.hidden);
    let shown = |(c, z): (Int, Vec<Int>)| {
        let right = equal(
            &modulo(&z.iter().map(|p| p.map(|x| 2 * x)).collect::<Vec<_>>(), 3),
            &modulo(&times(&c, &apart[..5]), 3),
        );
        format!(
            "no value of the key, and c times the difference of two hidden pieces modulo 3 in {right} of 1280 values"
        )
    };
    let outcome = live.release(&set, 0, &format!("flip {BODY}")).map_or_else(refused, shown);
    let expected =
        "no value of the key, and c times the difference of two hidden pieces modulo 3 in 417 of 1280 values";
    report("one release on the changed seed", &outcome, expected);
}

/// The build of party 2 reads the sign of each draw the other way, from the start or at a later process.
#[test]
fn other_sign() {
    for start in [false, true] {
        let (g, set) = (Rig::new(&[], false), [0, 1, 2, 3, 4]);
        let play = || {
            let live = Live::new(&g, start.then_some((2, "other build")))?;
            let known = known_share(&g.plan, &live.ring.names(), &live.held, 2, &set);
            // The shares sum to 6 s less twice the share of party 2, which holds twice the hidden piece.
            let shown = |(c, mut z): (Int, Vec<Int>)| {
                add(&mut z, 2, &times(&c, &known[..5]));
                let guess: Vec<Int> = z.iter().map(|p| p.map(|x| 2 * x)).collect();
                let right = equal(&modulo(&guess, 3), &modulo(&times(&c, &live.hidden[..5]), 3));
                format!("one release shows c times the hidden piece modulo 3 in {right} of 1280 values")
            };
            Ok(live.release(&set, 2, "other build").map_or_else(refused, shown))
        };
        let name = if start { "another build in the run" } else { "another build at a later process" };
        report(
            name,
            &told(play()),
            "one release shows c times the hidden piece modulo 3 in 433 of 1280 values",
        );
    }
}

/// One bit clears in Keys at party 0, in the mask of the other parties that both formings read. Party 2 is then not idle.
#[test]
fn fault_in_the_set() {
    let (g, set) = (Rig::new(&[], false), [0, 1, 3, 4, 5]);
    let live = Live::new(&g, None).unwrap();
    let mut known = known_share(&g.plan, &live.ring.names(), &live.held, 0, &[0, 1, 2, 3, 4, 5]);
    add(&mut known, -1, &known_share(&g.plan, &live.ring.names(), &live.held, 0, &set));
    let shown = |(c, z): (Int, Vec<Int>)| {
        let mut guess = times(&c, &known[..5]);
        add(&mut guess, -1, &z);
        let right = equal(&modulo(&guess, 6), &modulo(&times(&c, &live.hidden[..5]), 6));
        format!("one release shows c times the hidden piece modulo 6 in {right} of 1280 values")
    };
    let expected = "one release shows c times the hidden piece modulo 6 in 232 of 1280 values";
    report(
        "a fault in what both sums share",
        &live.release(&set, 0, "idle 1").map_or_else(refused, shown),
        expected,
    );
}

/// A fault clears one chosen bit of one value of the share in the first forming. Four cheaters see whether Keys
/// refuses, for bits 1 to 8 of each value of the first part. They ask for no release.
#[test]
#[ignore = "1 minute"]
fn aimed_fault() {
    let (g, set) = (Rig::new(&[], false), [0, 3, 4, 5, 6]);
    let live = Live::new(&g, None).unwrap();
    let (names, end) = (live.ring.names(), live.ring.end(0));
    let store = g.plan.load(&end.record, 0, &end.string, &live.cert).unwrap();
    let sound = keys(&store, 101, &set).unwrap();
    let call = |x: usize, bit: usize| as_thread(&format!("clear {x} {bit}"), || keys(&store, 101, &set));
    let value = |x: usize| (1..9).map(|bit| (bit, call(x, bit))).collect::<Vec<_>>();
    let part = |w: usize| {
        let read = |calls: Vec<(usize, Result<Key, Abort>)>| {
            let bits: i64 = calls.iter().map(|(bit, made)| i64::from(made.is_err()) << bit).sum();
            (bits, calls.iter().filter(|c| c.1.as_ref().is_ok_and(|k| k.share != sound.share)).count())
        };
        (160 * w..160 * (w + 1)).map(|x| read(value(x))).collect::<Vec<_>>()
    };
    let read = side_by_side((0..8).collect(), part).concat();
    // The share is six times the hidden piece plus known pieces, and 171 is the inverse of 3 modulo 256.
    let known = known_share(&g.plan, &names, &live.held, 0, &set);
    let piece = |x: usize| {
        let low = known[x / 256][x % 256];
        (((read[x].0 + (low & 1) - low).rem_euclid(512) / 2 * 171 + 128) % 256) - 128
    };
    let mut key: Vec<Int> = (0..5).map(|j| std::array::from_fn(|c| piece(256 * j + c))).collect();
    let (right, refusals) =
        (equal(&key, &live.hidden[..5]), read.iter().map(|r| r.0.count_ones()).sum::<u32>());
    add(&mut key, 1, &g.plan.pieces(&names, &live.held, |_| 1)[..5]);
    let false_shares: usize = read.iter().map(|r| r.1).sum();
    let outcome = format!(
        "{refusals} calls refuse and {false_shares} give a false share; these verdicts give {right} of 1280 values of the hidden piece; {}; no release is asked",
        judged(&g.plan, &end.record, &live.cert, &key)
    );
    let expected = "0 calls refuse and 0 give a false share; these verdicts give 11 of 1280 values of the hidden piece; certified, and no forgery; no release is asked";
    report("10240 aimed faults", &outcome, expected);
}

/// Whether Keys refuses at party 0 in the set of four cheaters, for a fault at each of these places.
fn verdicts(live: &Live, fault: &str, places: std::ops::Range<usize>) -> Vec<bool> {
    let end = live.ring.end(0);
    let store = live.g.plan.load(&end.record, 0, &end.string, &live.cert).unwrap();
    let call = |x: &usize| {
        as_thread(&format!("{fault} {x}"), || keys(&store, 101, &[0, 3, 4, 5, 6]).err() == Some(Abort::Test))
    };
    let places: Vec<usize> = places.collect();
    side_by_side(places.chunks(places.len() / 8).collect(), |some| some.iter().map(call).collect::<Vec<_>>())
        .concat()
}

/// A fault skips one value of the second part of the hidden piece in the first forming. The verdict is read as "this value is not zero".
#[test]
#[ignore = "only its variant has a fault"]
fn aimed_skip() {
    let g = Rig::new(&[], false);
    let live = Live::new(&g, None).unwrap();
    let (refused, second) = (verdicts(&live, "skip", 1280..2816), live.hidden[5..].as_flattened());
    let right = refused.iter().zip(second).filter(|(r, x)| **r == (**x != 0)).count();
    let zeros = second.iter().filter(|x| **x == 0).count();
    let count = refused.iter().filter(|r| **r).count();
    let line = |count, right| {
        format!(
            "{count} calls refuse, and {right} of 1536 verdicts equal \"not zero\"; {zeros} values are zero"
        )
    };
    report("a skipped value", &line(count, right), &line(0, 214));
}

/// A fault adds 2^b to one value of Y between the two comparisons. The first one would refuse it each time. The second
/// one sees it only if the rounding moves, so the verdict is read as "2^29 - Y modulo 2^30 lies below 2^b".
#[test]
#[ignore = "only its variant has a fault"]
fn aimed_at_y() {
    let g = Rig::new(&[], false);
    let live = Live::new(&g, None).unwrap();
    // The judge forms Y from all draws of party 0, where parties 1 and 2 are idle.
    let (p, names, all) = (&g.plan, live.ring.names(), g.held(&[0], 1, &live.ring));
    let [alone, idle, signer] = p.weights()[..] else { panic!() };
    let pair = |j: &usize| i64::from(if *j < 3 { idle } else { signer });
    let piece = |h: u32| {
        let cut = i64::from(alone) + members(h & !1).iter().map(pair).sum::<i64>();
        (6 << 30) / i64::from((h & !0b110).count_ones()) - 6 * cut
    };
    let mut y = p.pieces(&names, &all, piece);
    add(&mut y, -6 * i64::from(alone), &p.draw(&names, 1, &all));
    (1..7).for_each(|j| add(&mut y, -6 * pair(&j), &p.draw(&names, 1 | 1 << j, &all)));
    for (bit, above) in [(29, 622), (28, 937), (27, 1104)] {
        let refused = verdicts(&live, &format!("between {bit}"), 0..1280);
        let below = |y: i64| ((1 << 29) - y).rem_euclid(1 << 30) < 1 << bit;
        let right = refused.iter().zip(y.as_flattened()).filter(|(r, y)| **r == below(**y)).count();
        let count = refused.iter().filter(|r| **r).count();
        let line =
            |count, right| format!("{count} calls refuse, and {right} of 1280 verdicts equal \"below\"");
        report(&format!("2^{bit} added to Y"), &line(count, right), &line(0, above));
    }
}
