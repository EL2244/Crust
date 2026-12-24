//! The time of Commit, Open and Expire at a party, for one attempt, and the years in which one core or a hundred pass
//! 2^44 attempts at this rate. It serves the first limit in section 8 of proofs/rime-earned.md. Each row of the
//! benchmark takes one key on the matrix of the stored file, from the short key check where the row has a check. The
//! hosts of one set answer in turn on one thread. A first session, in which each party forms its rest, is left out.
//! Each of five runs then opens about 600 attempts at each party. Arguments name rows, and the default is all nine,
//! in about twenty minutes on four cores. The times follow the flags of the build, and runs/step-times.txt takes those
//! of bench.sh.
#[path = "../tests/common/mod.rs"]
mod common;

use common::Keys;
use common::world::{LEAD, NOW, World, ids};
use harness::Meter;
use harness::seed::Seeds;
use rime_earned::{Parties, Row};
use std::time::Instant;

const YEAR: f64 = 365.25 * 86_400.0;

/// The replies of the parties of a set, with the seconds that they took together.
fn round(w: &mut World, set: Parties, requests: &[Vec<u8>]) -> (Vec<Vec<u8>>, f64) {
    let (seeds, count, mut seconds) = (w.seeds, w.begun, 0.0);
    let one = |(i, request): (usize, &Vec<u8>)| {
        let (fresh, start) = (seeds.get("fresh", i, count), Instant::now());
        let reply = w.host(i).request(&LEAD, &fresh, NOW + count, request).expect("a reply");
        seconds += start.elapsed().as_secs_f64();
        reply
    };
    let replies = ids(set).into_iter().zip(requests).map(one).collect();
    (replies, seconds)
}
/// One session up to Open, which then expires: the seconds of the three calls over all parties.
fn session(w: &mut World, set: Parties) -> [f64; 3] {
    w.begun += 1;
    let (session, requests) = w.lead().begin(set, &w.seeds.get("session", 0, w.begun)).expect("a session");
    let (replies, commit) = round(w, set, &requests);
    let (session, requests) = session.committed(w.lead(), &replies).expect("good replies");
    let (replies, open) = round(w, set, &requests);
    assert!((0..replies.len()).all(|place| session.answers(place, &replies[place])), "each party opens");
    let start = Instant::now();
    w.expire(set, &session);
    [commit, open, start.elapsed().as_secs_f64()]
}
fn median(mut x: Vec<f64>) -> [f64; 3] {
    x.sort_by(f64::total_cmp);
    [x[x.len() / 2], x[0], x[x.len() - 1]]
}

fn main() {
    let named: Vec<u8> = std::env::args().skip(1).map(|a| a.parse().expect("a row")).collect();
    let rows = if named.is_empty() { vec![1, 2, 5, 9, 10, 12, 13, 14, 17] } else { named };
    println!(
        "row, T of N, K | attempts of a party in a run | ms for an attempt, medians of five runs: Commit, Open,"
    );
    println!(
        "Expire | Commit and Open: median, least, most | years to 2^44 attempts on one core; on a hundred"
    );
    for number in rows {
        let row = Row::find(96 + number).expect("a row");
        let (t, n, k, cores) = (row.threshold(), row.parties(), row.attempts(), common::cores());
        let keys = Keys::passing(|| Meter::new(n), 96 + number, Seeds::Run(0), 1).expect("a key").0;
        let (mut w, set) = (World::new(&keys, &keys.file(cores), Seeds::Run(0), 0), (1 << t) - 1);
        w.meet(set);
        session(&mut w, set);
        let count = 600usize.div_ceil(k);
        let run = |_| {
            let sum = (0..count).fold([0.0; 3], |sum, _| {
                let x = session(&mut w, set);
                std::array::from_fn(|a| sum[a] + x[a])
            });
            sum.map(|x| 1e3 * x / (count * k * t) as f64)
        };
        let runs: Vec<[f64; 3]> = (0..5).map(run).collect();
        let [commit, open, expire] = [0, 1, 2].map(|a| median(runs.iter().map(|x| x[a]).collect())[0]);
        let [both, low, high] = median(runs.iter().map(|x| x[0] + x[1]).collect());
        let years = both / 1e3 * 2f64.powi(44) / YEAR;
        println!(
            "{number}, {t} of {n}, {k} | {} | {commit:.3}, {open:.3}, {expire:.3} | {both:.3}, {low:.3}, {high:.3} | \
             {years:.0}; {:.1}",
            count * k,
            years / 100.0
        );
    }
}
