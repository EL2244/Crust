//! Another rho under the same kid. All three hosts join a false group to their vectors, and only the coordinator is
//! corrupt. Callers approve one message by kid alone, since a word that names the public key stops the move. Low, Band and
//! Release give V - m' + A' z, which holds c (A' s_1 + s_2) at each place that Band opens. A false group with a long t_0
//! makes Band open more often. The driver of runs reads only public facts of attempts from the parties.
mod kit;
#[path = "strangers/read.rs"]
mod read;

use harness::{Meter, seed::Seeds};
use kit::common::World;
use kit::common::hand::Ask;
use kit::common::replay::{columns, solve, started};
use kit::*;
use mldsa::{Q, ring};
use seed_engine::{Abort, Set, fq, hash, wire};
use yedoma::Party;
use yedoma::count::Count;
use yedoma::items::New;
use yedoma::key::{GROUP_BYTES, Group, Share};
use yedoma::profile::Profile;
use yedoma::sign::Stage;

/// The gates of a batch. Each run that reaches Low has spent one.
const GATES: usize = 17;

/// The group with this rho and, if size is above 0, with plus or minus size for each coefficient of t_0.
fn other(g: &Group, rho: &[u8], size: i32) -> Vec<u8> {
    let (mut b, mut signs) = (g.encode(), [0; 1536]);
    hash::oracle("signs", &[]).squeeze(&mut signs);
    let low = |(&t, s): (&u32, u8)| {
        ring::add((t + 4095) >> 13 << 13, ring::from_signed(size * (1 - 2 * (s & 1) as i32)))
    };
    b[read::RHO].copy_from_slice(rho);
    if size > 0 {
        b.truncate(read::RHO.end);
        wire::put_values(&mut b, &g.t.as_flattened().iter().zip(signs).map(low).collect::<Vec<_>>(), 23);
    }
    b
}

/// The share of holder j under this group. Share::forge stands for a host that binds it to its keys again.
fn under(m: &Made, j: usize, group: &[u8], bind: bool) -> Share {
    let mut b = m.shares[j].encode();
    b[..GROUP_BYTES].copy_from_slice(group);
    let mut share = Share::decode(&b).unwrap();
    if bind {
        share.forge(&m.keys[j]);
    }
    share
}

/// New processes run one batch of 60 attempts, and the coordinator starts each on the approved message. The attempts, the
/// releases after Band, and the equations on s_1.
fn batch(m: &Made, group: &[u8], gap: &[Vec<u32>], number: u64) -> ([usize; 2], Vec<Vec<u32>>) {
    let shares = (0..3).map(|j| under(m, j, group, true)).collect();
    let mut w = World::of(shares, m.keys.iter().map(started).collect(), Seeds::Run(0));
    let done = Done::new(&mut w, &order(60, GATES, New { turn: number as usize % 3, slot: 0 }, 0), number);
    let (a, (online, approvers)) = (Group::decode(group).unwrap().a, w.coordinator.sets());
    let (mut rows, mut counts, mut spent) = (Vec::new(), [0; 2], 0);
    for attempt in 0..60 {
        if spent == GATES {
            break;
        }
        let (message, attempts, gates) =
            (b"approved".to_vec(), vec![done.attempt(attempt)], vec![done.gate(spent)]);
        let (approved, approve, absent, late, rounds) = (None, Set::MAX, 0, (0, 0), usize::MAX);
        let ask =
            Ask { online, approvers, message, attempts, gates, approved, approve, absent, late, rounds };
        let seen = w.run(&ask, ALL, &mut honest);
        let opened = [Stage::Low, Stage::Band, Stage::Release].map(|x| seen.first(x));
        (counts[0], spent) = (counts[0] + 1, spent + opened[0].is_some() as usize);
        let ([Some(v), Some(masks), Some(z)], Some(s)) = (opened, &seen.script) else { continue };
        counts[1] += 1;
        let (Count::Band(_, places), c, mut az) = (&s.count, &s.tries[0].c, [[0; 256]; 6]) else { panic!() };
        a.times(z.as_chunks().0, &mut az);
        for (&n, &mask) in places.iter().zip(masks) {
            let (i, k, mut row) = (n / 256, n % 256, vec![0; 1281]);
            let top = ring::mul(ring::sub((Q - 1) / 2, s.tries[0].w1[i][k]), fq::inverse(16));
            row[1280] = ring::sub(ring::add(v[n], az[i][k]), ring::add(top, mask));
            for l in 0..256 {
                let y = if l <= k { c[k - l] } else { ring::sub(0, c[256 + k - l]) };
                if y != 0 {
                    row[1280] = ring::sub(row[1280], ring::mul(y, m.group.t[i][l]));
                    (0..1280).for_each(|x| row[x] = ring::add(row[x], ring::mul(y, gap[256 * i + l][x])));
                }
            }
            rows.push(row);
        }
    }
    (counts, rows)
}

/// Batches, four at a time, up to this many or until there are 1,290 equations. The attempts, the releases after Band,
/// the equations and those whose right side is not zero, and whether they give a key that signs under the true public key.
fn play(m: &Made, rho: &[u8], size: i32, most: u64) -> ([usize; 4], bool) {
    let group = other(&m.group, rho, size);
    let both = [&Group::decode(&group).unwrap().a, &m.group.a].map(|a| columns(a));
    let row = |n| (0..1280).map(|x: usize| ring::sub(both[0][x][n], both[1][x][n])).collect();
    let gap: Vec<Vec<_>> = (0..1536).map(row).collect();
    let (mut sums, mut rows) = ([0; 2], Vec::new());
    for first in (0..most).step_by(4) {
        let (group, gap) = (&group, &gap);
        let ends: Vec<_> = std::thread::scope(|s| {
            let all: Vec<_> = (0..4).map(|i| s.spawn(move || batch(m, group, gap, first + i))).collect();
            all.into_iter().map(|x| x.join().unwrap()).collect()
        });
        for (counts, more) in ends {
            sums = [sums[0] + counts[0], sums[1] + counts[1]];
            rows.extend(more);
        }
        if rows.len() >= 1290 {
            break;
        }
    }
    let counts = [sums[0], sums[1], rows.len(), rows.iter().filter(|r| r[1280] != 0).count()];
    (counts, solve(rows, 1280, Q as u64).is_some_and(|s1| signs(&m.group, &s1)))
}

const COUNTS: &str = "attempts, releases after Band, equations, those that are not void, key";

#[test]
fn a_share_refuses_another_group() {
    let m = Made::new(&Profile::least(1), 1).1;
    let (rho, group) = (&m.group.pk[..32], other(&m.group, &[9; 32], 0));
    let start = |bind| Party::new(under(&m, 0, &group, bind), started(&m.keys[0])).err();
    report(
        "refusals of a start, as stored and bound again",
        [false, true].map(start),
        [Some(Abort::Order), None],
    );
    let shares = vec![under(&m, 0, &group, true), under(&m, 1, &group, true), read::copy(&m.shares[2])];
    let mut w = World::of(shares, m.keys.iter().map(started).collect(), Seeds::Run(0));
    let end = w.batch(&mut Meter::new(3), 8).map_err(read::why);
    report("control, holder 2 keeps the true group: the batch", end, Err(Abort::Test));
    report(
        &format!("control, the true rho, a long t_0: {COUNTS}"),
        play(&m, rho, 3200, 8),
        ([480, 21, 139, 0], false),
    );
    report(
        &format!("another rho, a long t_0: {COUNTS}"),
        play(&m, &[9; 32], 3200, 8),
        ([480, 15, 103, 103], false),
    );
}

#[test]
#[ignore = "it takes a minute on four cores"]
fn another_rho_and_a_long_t0_give_the_key() {
    let m = Made::new(&Profile::least(1), 1).1;
    report(COUNTS, play(&m, &[9; 32], 3200, 400), ([6887, 188, 1357, 1357], true));
}

#[test]
#[ignore = "it takes eight minutes on four cores"]
fn another_rho_alone_gives_the_key() {
    let m = Made::new(&Profile::least(1), 1).1;
    report(COUNTS, play(&m, &[9; 32], 0, 2000), ([53673, 151, 1294, 1294], true));
}
