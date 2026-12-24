//! Cheats and faults that need the state of a run. Each is refused beside the same run with no change.
#[allow(dead_code, clippy::duplicate_mod)]
#[path = "../../../tests/common/groups.rs"]
mod common;

use super::*;
use crate::Alone;
use common::steps::{SMALL, class};
use harness::seed::Seeds as Named;

const N: usize = 10;
const SEEDS: Named = Named::Fixed("rig of groups");
/// Party 0 sends a point to parties 7, 8 and 9, and the others derive theirs.
const POINT: usize = SHORT * 7;

/// What a change sees after the parties have sent in a round: the runs and their messages, and then the replies.
enum Seen<'a> {
    Sent(&'a mut [KeyGen], &'a mut [Vec<u8>]),
    Replies(&'a mut [KeyGen], &'a mut [Vec<u8>]),
}
use Seen::{Replies, Sent};

/// The round, the party and the refusal at the first stop.
type Stop = (usize, usize, Abort);

/// The stores and the kids.
fn play(
    run: u64,
    workers: &dyn Workers,
    mut change: impl FnMut(usize, Seen),
) -> Result<(Vec<Store>, Vec<Digest>), Stop> {
    let (own, description) = common::enrolled(&class(&[SMALL], &[]), SEEDS);
    let start = |i: usize| KeyGen::start(&own[i], i, &description, 1, &SEEDS.get("run", i, run)).unwrap();
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = (0..N).map(start).unzip();
    let (mut relay, mut disks) = (Relay::new(&description).unwrap(), Vec::new());
    for round in 1..5 {
        change(round, Sent(&mut runs, &mut sent));
        let mut replies = relay.round(&core::mem::take(&mut sent)).unwrap();
        change(round, Replies(&mut runs, &mut replies));
        for (i, k) in core::mem::take(&mut runs).into_iter().enumerate() {
            match k.reply(&replies[i], workers).map_err(|e| (round + 1, i, e))? {
                Next::Send(k, out) => (runs.push(*k), sent.push(out)).0,
                Next::Certify { record, stored, message } => {
                    (disks.push((store::kid(&record), stored)), sent.push(message)).0
                }
            }
        }
    }
    let certificate = &relay.round(&sent).unwrap()[0];
    let kids: Vec<_> = disks.iter().map(|d| d.0).collect();
    let load = |i: usize| load(&description, (&kids[i], i), &disks[i].1, certificate).map_err(|e| (6, i, e));
    Ok(((0..N).map(load).collect::<Result<_, _>>()?, kids))
}

fn stop(change: impl FnMut(usize, Seen)) -> Option<Stop> {
    play(0, &Alone, change).err()
}

/// The place of the point for party j, from 7 on, in the third message of party 0.
fn point(j: usize) -> usize {
    64 + 32 * 6 + (POINT + 32) * (j - 7)
}

/// Party 0 sends party 9 other bytes, under a tag that fits them.
fn send_other(runs: &[KeyGen], sent: &mut [Vec<u8>], change: impl Fn(&mut [u8])) {
    let at = point(9);
    change(&mut sent[0][at..at + POINT]);
    let tag = runs[0].agree([0, 9], 8, &sent[0][at..at + POINT]);
    sent[0][at + POINT..at + POINT + 32].copy_from_slice(&tag[..]);
}

#[test]
fn any_t_shares_give_the_first_part_of_the_key() {
    let (mut stores, kids) = play(0, &Alone, |_, _| ()).unwrap();
    assert!(kids.iter().all(|k| *k == kids[0]));
    let shares: Vec<Values> = stores.iter_mut().map(|s| Zeroizing::new(s.body().share.clone())).collect();
    let at = |from: usize, count: usize| {
        let places: Vec<i64> = (from as i64 + 1..).take(count).collect();
        through(&places, &shares[from..from + count], 0)
    };
    assert!(at(0, 7) == at(3, 7) && at(0, 7) == at(0, 10) && at(0, 6) != at(0, 7));
    // The rest of t is the short second part.
    let public = stores[0].record().public();
    let mut s: Vec<Int> = at(0, 7).iter().map(|p| p.map(prime::centre)).collect();
    assert!(s.iter().flatten().all(|x| x.abs() < 128));
    s.resize(15, [0; 256]);
    for (r, image) in public.image(&s).iter().enumerate() {
        let t = |c: usize| ring::reduce_signed(((public.t1[r][c] as i64) << 13) + public.t0[r][c]);
        assert!((0..256).all(|c| ring::centre(ring::sub(t(c), image[c])).abs() < 128));
    }
    // Pair keys are equal at both ends, and seeds stand in the order of glaze-groups.
    let pairs: Vec<_> = stores.iter_mut().map(|s| s.body().pairs.clone()).collect();
    assert!(
        (0..N).all(|i| (0..N).all(|j| pairs[i][j] == pairs[j][i] && (i == j || pairs[i][j] != pairs[i][i])))
    );
    let held: Vec<u32> = holdings(N, 3, 4).unwrap().iter().map(|x| x.0).collect();
    assert_eq!(held, glaze_groups::sets::holders(N, 3, 4));
}

#[test]
fn each_list_and_each_place_is_tested() {
    // A changed own entry, coin, value same, tag or opening, in the reply to party 2.
    let places = [
        (1, 64 * 2, Abort::Refused),
        (1, 64 * N + KEM + 5, Abort::Test),
        (2, 0, Abort::Test),
        (2, 64 * 2, Abort::Test),
        (2, 64 * N - 1, Abort::Test),
        (2, 64 * N, Abort::Test),
        (2, 64 * N + 32 * 9 - 1, Abort::Test),
        (3, 64 * 2, Abort::Refused),
        (3, 64 * N, Abort::Test),
        (4, 0, Abort::Test),
        (4, (PACKED * 8 + 32) * 3 - 1, Abort::Test),
        (4, (PACKED * 8 + 32) * N - 1, Abort::Test),
    ];
    for (when, at, why) in places {
        let change = |round, seen: Seen| match seen {
            Replies(_, replies) if round == when => replies[2][at] ^= 1,
            _ => {}
        };
        assert_eq!(stop(change), Some((when + 1, 2, why)), "{when} {at}");
    }
    for when in 1..5 {
        for more in [false, true] {
            let change = |round, seen: Seen| match seen {
                Replies(_, r) if round == when => r[0].resize(r[0].len() + 2 * more as usize - 1, 0),
                _ => {}
            };
            assert_eq!(stop(change), Some((when + 1, 0, Abort::Malformed)));
        }
    }
}

#[test]
fn unequal_seeds_sums_and_reflected_tags_are_seen() {
    let other_seed = |round, seen: Seen| match seen {
        Sent(runs, _) if round == 1 => {
            let x = dealt_by(&runs[0].held, 0)[0];
            runs[0].seeds.shared[x][0] ^= 1;
        }
        _ => {}
    };
    assert_eq!(stop(other_seed), Some((3, 0, Abort::Test)));
    let other_sum = |round, seen: Seen| match seen {
        Sent(runs, _) if round == 3 => *runs[4].sums.last_mut().unwrap() = [0; 256],
        _ => {}
    };
    assert_eq!(stop(other_sum), Some((4, 4, Abort::Test)));
    // Parties 0 and 5 derive each other's points, so only the direction parts their tags.
    for when in [2, 3] {
        let mut own = Vec::new();
        let reflect = |round, seen: Seen| match seen {
            Sent(_, sent) if round == when => own = sent[0][64 + 32 * 4..64 + 32 * 5].to_vec(),
            Replies(_, replies) if round == when => {
                let at = 64 * N + 32 * 4 + if when == 3 { 3 * POINT } else { 0 };
                replies[0][at..at + 32].copy_from_slice(&own);
            }
            _ => {}
        };
        assert_eq!(stop(reflect), Some((when + 1, 0, Abort::Test)));
    }
}

#[test]
fn a_point_is_bound_to_its_tag_and_lies_below_the_prime() {
    let moved = |round, seen: Seen| match seen {
        Sent(_, sent) if round == 3 => sent[0][point(9) + POINT - 1] ^= 1,
        _ => {}
    };
    assert_eq!(stop(moved), Some((4, 9, Abort::Test)));
    for (low, due) in [(0xfc, None), (0xfd, Some((4, 9, Abort::Malformed)))] {
        let edge = |round, seen: Seen| match seen {
            Sent(runs, sent) if round == 3 => send_other(runs, sent, |e| {
                e[..2].copy_from_slice(&[low, 0xff]);
                e[2] |= 15;
            }),
            _ => {}
        };
        assert_eq!(stop(edge), due);
    }
}

/// No test sees a point off the polynomial. The key is certified, and only sets without its receiver sign.
#[test]
fn limit_a_false_point_bars_its_receiver() {
    let off = |round, seen: Seen| match seen {
        Sent(runs, sent) if round == 3 => send_other(runs, sent, |e| e.fill(0)),
        _ => {}
    };
    let stores = play(0, &Alone, off).unwrap().0;
    assert!(common::sign(&stores, SMALL, &[0, 1, 2, 3, 4, 5, 6], 12, SEEDS).is_some());
    assert!(common::sign(&stores, SMALL, &[0, 1, 2, 3, 4, 5, 9], 6, SEEDS).is_none());
}

#[test]
fn two_lists_of_commitments_give_two_records() {
    let other = |round, seen: Seen| match seen {
        Replies(runs, replies) if round == 3 => {
            let mut op = runs[0].opening.to_vec();
            *op.last_mut().unwrap() ^= 1;
            let com = hash("glaze/key-commit", &[&runs[0].sid, &number(0), &op]).digest64();
            replies[5][..64].copy_from_slice(&com);
        }
        Replies(_, replies) if round == 4 => replies[5][PACKED * 8 + 31] ^= 1,
        _ => {}
    };
    assert_eq!(stop(other), Some((6, 0, Abort::Refused)));
}

#[test]
fn a_fault_before_the_store_is_seen() {
    for (when, fault) in (3..5).flat_map(|w| (0..6).map(move |f| (w, f))) {
        let change = |round, seen: Seen| match seen {
            Sent(runs, _) if round == when => match fault {
                0 => runs[1].share[6][255] ^= 1,
                1 => runs[1].seeds.own[31] ^= 1,
                2 => runs[1].seeds.shared[35][31] ^= 1,
                3 => runs[1].drawn[63] ^= 1,
                4 => runs[1].share[6][255] ^= 1 << 31,
                _ => runs[1].roots[8][63] ^= 1,
            },
            _ => {}
        };
        assert_eq!(stop(change), Some((when + 1, 1, Abort::Own)), "{when} {fault}");
    }
}

/// Step 13 takes no zero polynomial and no own seed of zeros, also under a true guard. It takes a seed of zeros from a
/// dealer, who may choose any value.
#[test]
fn values_left_at_zero_give_no_string() {
    for fault in 0..2 {
        let change = |round, seen: Seen| match seen {
            Sent(runs, _) if round == 4 => {
                match fault {
                    0 => runs[1].share[6] = [0; 256],
                    _ => *runs[1].seeds.own = [0; 32],
                }
                *runs[1].guard = runs[1].waiting();
            }
            _ => {}
        };
        assert_eq!(stop(change), Some((5, 1, Abort::Own)), "{fault}");
    }
    let dealt = |round, seen: Seen| match seen {
        Sent(runs, sent) if round == 1 => {
            let dealt = dealt_by(&runs[0].held, 0);
            runs[0].seeds.shared[dealt[0]] = [0; 32];
            sent[0].truncate(64);
            (0..N - 1).for_each(|a| drop(runs[0].seal(runs[0].other(a), &dealt, &mut sent[0]).unwrap()));
        }
        _ => {}
    };
    assert_eq!(stop(dealt), None);
}

/// A worker that drops its last job.
struct Idle;

impl Workers for Idle {
    fn count(&self) -> usize {
        2
    }

    fn run(&self, mut jobs: Vec<Job<'_>>) {
        jobs.pop();
        Alone.run(jobs);
    }
}

/// A worker that names a count, and runs in turn just so many jobs as the second number says.
struct Counts(usize, usize);

impl Workers for Counts {
    fn count(&self) -> usize {
        self.0
    }

    fn run(&self, jobs: Vec<Job<'_>>) {
        assert_eq!(jobs.len(), self.1);
        Alone.run(jobs);
    }
}

#[test]
fn the_count_of_parts_is_bounded() {
    assert!([Counts(0, 1), Counts(usize::MAX, 256)].iter().all(|w| play(0, w, |_, _| ()).is_ok()));
}

/// On these bytes a rest fails the key check.
const FAILS: u64 = 12;

#[test]
fn a_failed_check_or_a_dropped_job_sends_nothing() {
    assert_eq!(play(0, &Idle, |_, _| ()).err(), Some((3, 0, Abort::Refused)));
    assert!(matches!(play(FAILS, &Alone, |_, _| ()).err(), Some((3, _, Abort::Own))));
}

#[test]
fn a_run_drops_each_secret_after_its_last_use() {
    let watch = |round, seen: Seen| {
        if let Sent(runs, _) = seen {
            let k = &runs[3];
            assert_eq!((**k.kem == [0; 64], **k.run == [0; 64]), (round > 1, round > 2));
            assert_eq!((k.sent.is_empty(), k.sums.is_empty()), (round > 2, round > 3));
        }
    };
    assert_eq!(stop(watch), None);
}

/// Each polynomial of the image and of a point goes under its mask.
#[test]
fn images_and_points_are_covered() {
    let mut key = [0; 64];
    let watch = |round, seen: Seen| match seen {
        Sent(runs, _) if round == 2 => key = *runs[0].draw(5, 0),
        Sent(runs, sent) if round == 3 => {
            let k = &runs[0];
            let part = Source::new(&k.s.class, &k.sid, &k.salt).part(0, &k.seeds, &key).unwrap();
            let zero = vec![[0; 256]; 8];
            let plain = Public::from_parts(k.s.class.rows()[0].core.format, k.rho, &zero, &zero).image(&part);
            let opened = store::unpack(&k.opening[..PACKED * 8]).unwrap();
            assert!(plain.iter().zip(&opened).all(|(a, b)| (0..256).filter(|&c| a[c] == b[c]).count() < 2));
            // Both ends of a pair read one stream for each direction, and the two differ.
            assert!(
                k.stream([0, 5], 4) == runs[5].stream([0, 5], 0)
                    && k.stream([0, 5], 4) != k.stream([5, 0], 4)
            );
            let first = Zeroizing::new(part[..7].iter().map(|p| p.map(prime::reduce_signed)).collect());
            let values: Vec<Values> =
                [first].into_iter().chain((1..7).map(|j| k.stream([0, j], j - 1))).collect();
            for j in 7..N {
                let mut due = through(&[0, 2, 3, 4, 5, 6, 7], &values, j as i64 + 1);
                let sent = wire::unpack(&sent[0][point(j)..point(j) + POINT], 20, 256 * 7).unwrap();
                assert!(due.as_flattened().iter().zip(&sent).filter(|(a, b)| a == b).count() < 3);
                add_times(&mut due, 1, &k.stream([0, j], j - 1));
                assert!(due.as_flattened() == sent);
            }
        }
        _ => {}
    };
    assert_eq!(stop(watch), None);
}

/// A try of p' or more is drawn again, and the largest value below it is kept.
#[test]
fn values_below_the_prime_come_by_rejection() {
    let tries = |x: u32| {
        let mut stream = hash("test", &[&x.to_le_bytes()]).finish();
        (0..300).map(move |_| u32::from_le_bytes([stream.byte(), stream.byte(), stream.byte() & 15, 0]))
    };
    for edge in [PRIME - 1, PRIME] {
        let x = (0..).find(|&x| tries(x).take(256).any(|v| v == edge)).unwrap();
        let due: Vec<u32> = tries(x).filter(|&v| v < PRIME).take(256).collect();
        assert!(below(hash("test", &[&x.to_le_bytes()]), (1 << 20) - 1, PRIME, 1)[0][..] == due);
    }
}

/// A fault changes the second draw of the part (1) or of Drawn (2), or cuts the second (3) or the first (4) part short.
#[test]
fn a_draw_that_differs_is_seen() {
    for bend in 1..5 {
        let change = |round, seen: Seen| match seen {
            Sent(runs, _) if round == 2 => runs[6].bend = bend,
            _ => {}
        };
        assert_eq!(stop(change), Some((3, 6, Abort::Own)), "{bend}");
    }
}

type Part = Zeroizing<Vec<Int>>;

impl KeyGen {
    /// The two draws of the part after the bends 1, 3 and 4.
    pub fn bent(&self, mut part: Part, mut again: Part) -> (Part, Part) {
        again.iter_mut().flatten().for_each(|x| *x += (self.bend == 1) as i64);
        again.truncate(self.s.class.polys() - (self.bend == 3) as usize);
        part.truncate(self.s.class.polys() - (self.bend == 4) as usize);
        (part, again)
    }

    /// The slips 12 to 15 are 8 to 11 in the second forming.
    pub fn defer(&self, due: std::ops::Range<u8>) {
        self.slip.lock().unwrap().iter_mut().filter(|s| due.contains(s)).for_each(|s| *s -= 4);
    }

    /// One at the first call for the place that slips, and else zero.
    pub fn slips(&self, at: u8) -> u32 {
        self.slip.lock().unwrap().take_if(|s| *s == at).is_some() as u32
    }

    /// Changes the last value of a point that came (5) or of its cover (6).
    pub fn slipped(&self, mut came: Vec<u32>, mut cover: Values) -> (Vec<u32>, Values) {
        *came.last_mut().unwrap() ^= self.slips(5);
        cover.last_mut().unwrap()[255] ^= self.slips(6);
        (came, cover)
    }
}

/// A fault changes one value once: in the part (1), a derived point (2), the first (3) or the last (7) point that is
/// sent, the sum that is kept (4), a point that came (5) or its cover (6). Or it cuts a point (8), the sum (9),
/// the list of points (10) or the share (11) short. Each ends the run.
#[test]
fn a_sum_that_differs_is_seen() {
    // Party 1 sends a point at its first place, and party 9 at its last.
    for (i, slip) in (1..16).map(|slip| (6, slip)).chain([(1, 3), (9, 7)]) {
        let change = |round, seen: Seen| match seen {
            Sent(runs, _) if round == 2 => runs[i].slip = Some(slip).into(),
            _ => {}
        };
        assert_eq!(
            stop(change),
            Some((3 + usize::from([5, 6, 11, 15].contains(&slip)), i, Abort::Own)),
            "{i} {slip}"
        );
    }
}

#[test]
#[ignore = "finds the constant FAILS"]
fn find_a_run_that_fails() {
    println!("{:?}", (1..400).find(|&run| play(run, &Alone, |_, _| ()).is_err()));
}
