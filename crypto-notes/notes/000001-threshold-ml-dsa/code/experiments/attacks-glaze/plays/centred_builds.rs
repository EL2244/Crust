//! Two builds that differ (proofs/glaze-centred.md, section 5): one wraps g in step 3 of Centre, as the rule asks, and
//! one saturates it. A maker rewrites rows of the true file whose Y is zero. It runs through tools/variants.py.
use attacks_glaze::centred::*;
use attacks_glaze::honest::{Listed, REDUCED};
use attacks_glaze::plain;
use glaze::centred::{self, File, Passed, SATURATES};
use glaze::draw::Draw;
use glaze::fips::Public;
use glaze::list;
use glaze::params::{self, Q, Row};
use glaze::session::{self, Group, Signer};
use glaze::steer::{self, Table};
use glaze_proof::Fp;
use std::sync::Arc;

const Y: usize = 225_088;

/// What f gives on the build that wraps and on the one that saturates.
fn builds<T>(f: impl Fn() -> T) -> [T; 2] {
    [false, true].map(|second| {
        SATURATES.set(second);
        let out = f();
        SATURATES.set(false);
        out
    })
}

/// work(0), work(1), ... on eight threads.
fn spread<T: Send>(count: usize, work: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let work = &work;
    let part = |first| move || (first..count).step_by(8).map(|i| (i, work(i))).collect::<Vec<_>>();
    let mut all: Vec<(usize, T)> = std::thread::scope(|s| {
        let runs: Vec<_> = (0..8).map(|first| s.spawn(part(first))).collect();
        runs.into_iter().flat_map(|run| run.join().unwrap()).collect()
    });
    all.sort_by_key(|x| x.0);
    all.into_iter().map(|x| x.1).collect()
}

/// Sets Mu[j][i].
fn set_mu(file: &mut [u8], j: usize, i: usize, value: i16) {
    let at = 65_536 + 2 * ((0..j).map(|t| 511 - t).sum::<usize>() + i - j - 1);
    file[at..at + 2].copy_from_slice(&value.to_le_bytes());
}

/// Clears the row of Dual and of Mu.
fn clear(file: &mut [u8], j: usize) {
    assert!(file[Y + 768 * j..Y + 768 * (j + 1)].iter().all(|&b| b == 0));
    file[128 * j..128 * (j + 1)].fill(0);
    (j + 1..512).for_each(|i| set_mu(file, j, i, 0));
}

/// Twelve rows rewritten. Each of the rows 3 to 11 gives -16 on one target in 16, and rows 1 and 2 scale their sum, so
/// that g_0 is a multiple of 2^16. It wraps to 0, or it saturates at 32,767 and adds the short vector X^128 v0.
fn two_faced() -> Vec<u8> {
    let mut file = REDUCED.to_vec();
    (0..12).for_each(|j| clear(&mut file, j));
    for j in 3..12 {
        set_mu(&mut file, j, 200 + j, -512);
        (1..3).for_each(|i| set_mu(&mut file, i, j, 16_384));
    }
    (1..3).for_each(|i| set_mu(&mut file, 0, i, -32_768));
    let v0 = *File::read(REDUCED).unwrap().v0();
    let inverse = (0..6).fold(1i32, |x, _| x.wrapping_mul(2i32.wrapping_sub(x.wrapping_mul(32_767))));
    for p in 0..256 {
        let turned = if p < 128 { -v0[p + 128] } else { v0[p - 128] };
        file[Y + 3 * p..Y + 3 * p + 3]
            .copy_from_slice(&(16 * turned).wrapping_mul(inverse).to_le_bytes()[..3]);
    }
    file
}

/// Row 0 rewritten: g_0 is a multiple of 16 that rarely passes 32,767, and Y[0][0] = 2^20 turns a multiple of 16 into
/// zero. Four bytes of Dual[1], which now reach no offset, draw new trials.
fn rarely_split(spare: u32) -> Vec<u8> {
    let mut file = REDUCED.to_vec();
    clear(&mut file, 0);
    (60..63).for_each(|i| set_mu(&mut file, 0, i, 26_500));
    file[Y + 2] = 0x10;
    file[128..132].copy_from_slice(&spare.to_le_bytes());
    file
}

fn tables(public: &Public, row: &Row, file: &[u8]) -> [Table; 2] {
    builds(|| Table::centred(public, row.dev2, params::derive(row).cell, File::read(file).unwrap()))
}

/// The counts of Rate on both builds, and the trials with two picks.
fn rate(public: &Public, row: &Row, file: &[u8]) -> String {
    let bd = centred::digest(&public.rho, file);
    let part = |first: usize| {
        let mut both = tables(public, row, file);
        let trial = |r| both.each_mut().map(|t| centred::trial(t, row, &bd, r as u16));
        (512 * first..512 * (first + 1)).map(trial).collect::<Vec<_>>()
    };
    let all = spread(8, part).concat();
    let count = |build: usize| all.iter().filter(|x| x[build].0).count();
    let split = all.iter().filter(|x| x[0].1 != x[1].1).count();
    format!(
        "counts {} and {} for a bar of {}, two picks in {split} of 4096 trials",
        count(0),
        count(1),
        row.bar
    )
}

/// The first trial with two picks, or 4,096. A trial runs whole only if the builds form two values of g.
fn first_split(public: &Public, row: &Row, file: &[u8]) -> usize {
    let (bd, read) = (centred::digest(&public.rho, file), builds(|| File::read(file).unwrap()));
    let (mut both, mut a) = (tables(public, row, file), public.a.rows[0][1]);
    mldsa::ring::intt(&mut a);
    let mut split = |&r: &usize| {
        let mut bytes = [0u8; 576];
        Draw::new("glaze/rate", &[&bd, &list::name(row), &(r as u16).to_le_bytes()]).fill(&mut bytes);
        let cells =
            std::array::from_fn(|i| u16::from_le_bytes([bytes[64 + 2 * i], bytes[65 + 2 * i]]) & 2047);
        let w = steer::summed(params::derive(row).cell, &[cells], row.signers)[0];
        let two = (0..8).any(|b| {
            let turned = |i: usize| if i >= b { a[i - b] as i64 } else { -(a[i + 256 - b] as i64) };
            let start =
                read[0].start(&std::array::from_fn(|i| (w[i] as i64 + turned(i)).rem_euclid(Q) as u32));
            let [mut x, mut y] = [start; 2];
            read[0].planes(&mut x);
            read[1].planes(&mut y);
            x != y
        });
        two && centred::trial(&mut both[0], row, &bd, r as u16).1
            != centred::trial(&mut both[1], row, &bd, r as u16).1
    };
    (0..4096).find(|r| split(r)).unwrap_or(4096)
}

#[test]
fn files_with_twelve_rows_rewritten() {
    let (public, row) = (deal().public(), list::row(12).unwrap());
    say("row 12, twelve rows rewritten", &rate(&public, &row, &two_faced()));
    say("row 12, the true file", &rate(&public, &row, REDUCED));
    say("row 17, twelve rows rewritten", &rate(&public, &list::row(17).unwrap(), &two_faced()));
}

/// The search for spare bytes under which no trial has two picks.
#[test]
fn files_with_one_row_rewritten() {
    let public = deal().public();
    for row in [12, 17].map(|number| list::row(number).unwrap()) {
        let mut ends = Vec::new();
        while !ends.contains(&4096) {
            let from = ends.len();
            ends.extend(spread(32, |i| first_split(&public, &row, &rarely_split((from + i) as u32))));
        }
        let found = ends.iter().position(|&r| r == 4096).unwrap();
        let trials = ends[..found].iter().map(|r| r + 1).sum::<usize>();
        let share = 100.0 * found as f64 / trials as f64;
        let search = format!(
            "spare bytes {found} pass; before them {found} of {trials} trials, {share:.2}%, had two picks"
        );
        say(&format!("row {}, the search", row.number), &search);
        let counts = rate(&public, &row, &rarely_split(found as u32));
        say(&format!("row {}, the file found", row.number), &counts);
    }
}

/// The groups after Install on each build, with its test or on a kept pass. Party 3 runs the build that saturates.
fn groups(key: &Listed, file: &[u8], kept: Option<Passed>) -> Vec<Arc<Group>> {
    let made = spread(2, |second| {
        SATURATES.set(second == 1);
        Arc::new(key.group(17, Some((file, kept))).expect("the file passes"))
    });
    (0..8).map(|place| made[(place == 3) as usize].clone()).collect()
}

/// All parties are honest, and the coordinator calls the first attempt that passes. Each party gets dealt coins with the
/// name that it installed, so two names show as two seeds of the toss. In the second case all stores hold one false pass.
#[test]
fn a_large_split() {
    let (key, file) = (deal(), two_faced());
    for (kept, text) in [(None, "tested on each build"), (key.assumed(17, &file), "on a false pass")] {
        let groups = groups(&key, &file, kept);
        let run = || {
            let (mut s, mut b, mut ends) = (Session::start(&groups, || key.keys(17), 0, 60)?, 0, Vec::new());
            for _ in 0..12 {
                let (_, called) = s.next(&mut b)?;
                ends.push(if s.signed(&called) { "signed".to_string() } else { verdicts(&called) });
            }
            let count = |word: &str| ends.iter().filter(|x| *x == word).count();
            let (signed, long, lost) =
                (count("signed"), count("each party answers"), count("each party names nobody"));
            let text = format!(
                "{signed} sign, {long} end with all answers and no signature, and in {lost} each party names nobody"
            );
            Ok::<_, session::Abort>(format!("of 12 calls {text}"))
        };
        let outcome = run().unwrap_or_else(|why| format!("the pool ends, {why:?}"));
        say(&format!("row 17, twelve rows rewritten, {text}"), &outcome);
    }
}

/// Party 7 and the coordinator cheat. They look for an attempt with two picks among the opened sums, and list a score
/// of party 7 that puts it in the window. Party 7 sends the right view and no proof. In the control they do the same on
/// an attempt with one pick.
#[test]
fn a_small_split() {
    let key = deal();
    let groups = groups(&key, &rarely_split(SMALL), None);
    say("row 17, one name on both builds", &(groups[3].name() == groups[0].name()).to_string());
    let (mut s, g) = (Session::start(&groups, || key.keys(17), 0, 500).unwrap(), groups[0].clone());
    let (mu, mut b) = (glaze::fips::mu(g.public(), APPROVED), 0);
    for (wanted, text) in [(true, "two picks"), (false, "one pick")] {
        let (block, k) = loop {
            let block = s.scored(b).unwrap();
            b += 1;
            let pads: Vec<[u8; 32]> = block.pads.iter().map(|p| p[..].try_into().unwrap()).collect();
            let opened =
                session::open_sums(&g, &block.id, &s.world.set, block.b, &block.sums, &pads).unwrap();
            let pick =
                |g: &Group, k: usize| steer::steer(g.steering(), &mu, &opened[k], 8).map(|p| p.c_tilde);
            match spread(8, |k| (pick(&g, k) != pick(&groups[3], k)) == wanted).iter().position(|&x| x) {
                Some(k) => break (block, k),
                None => drop(plain::each(&mut s.signers, |_, x| x.retire(block.b)).unwrap()),
            }
        };
        let mut listed: Vec<Fp> = block.scores.iter().map(|r| plain::fp(&r[6 * k..])).collect();
        let middle = Fp::from_i64(g.derived().level + g.derived().window / 2);
        listed[7] = listed[..7].iter().fold(middle, |rest, &x| rest - x);
        let request = plain::prove(&block.id, block.b, k, &listed);
        let mut proofs = plain::each(&mut s.signers[..7], |_, x| x.prove(&request)).unwrap();
        proofs.push([&proofs[0][..66], &request[36 + 42..]].concat());
        let answer = |i, x: &mut Signer| Ok(x.answer(&plain::answer(&request[..34], &proofs, i)));
        let answers = plain::each(&mut s.signers[..7], answer).unwrap();
        let called = Called { k, pick: s.world.pick(&block, k).unwrap(), answers };
        say(&format!("{text}, in block {}", block.b), &verdicts(&called));
    }
}

/// The spare bytes that the search gives on row 17.
const SMALL: u32 = 69;
