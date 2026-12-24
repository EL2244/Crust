//! Costs at the common cells, the life of a key under the metered budget, and the first signature of a new key.
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Live, Stop, World};
use harness::seed::Seeds;
use harness::{Meter, Phase, Row, Setting, bench};
use nilas::certificate::check;
use nilas::suite::{L, SET};

const DESIGN: &str = env!("CARGO_PKG_NAME");

/// Signs until the count is reached or the key retires, and gives the number of signatures and the last one.
fn run(world: &mut World, meter: &mut Meter, t: usize, most: u64) -> (Live, u64, Vec<u8>) {
    let mut live = world.keygen(meter, &(0..t).collect::<Vec<_>>()).unwrap();
    // In memory: s1 and one nonce at four bytes a value, the ledger, six values of 64 bytes, the matrix seed, an
    // opening, the signers, two places and three counts.
    meter.store(world.lasting() + 2 * 1024 * L + 1024 + 6 * 64 + 32 + 48 + t + 2 * 8 + 3 * 4);
    let (mut count, mut last) = (0, Vec::new());
    while count < most {
        match world.sign(meter, &mut live, b"", &[0; 32]) {
            Ok(signature) => (last, count) = (signature, count + 1),
            Err(stop) => {
                assert_eq!(stop, Stop::Retired);
                break;
            }
        }
    }
    (live, count, last)
}

/// Prints the rows.
pub fn main() {
    let (repeats, signatures) = if bench::quick() { (1, 4) } else { (5, 200) };
    for (t, n) in bench::cells(&bench::CELLS) {
        let setting = Setting::new(t, n, t - 1);
        let world = |r| World::new(SET, t, n, Seeds::Run(r));
        let mut meters: Vec<_> = (0..repeats).map(|_| Meter::new(n)).collect();
        let mut runs: Vec<_> =
            (0..repeats).map(|r| run(&mut world(r), &mut meters[r as usize], t, signatures)).collect();
        bench::report(DESIGN, &setting, &meters);

        let ((live, _, signature), group) = (runs.pop().unwrap(), world(repeats - 1).group);
        let (list, key) = (group.list(), check(group.list(), &live.certificate).unwrap());
        Row::exact(DESIGN, &setting, "verify-bytes", signature.len(), "B").print();
        Row::exact(DESIGN, &setting, "verify-bytes-first", live.certificate.len() + signature.len(), "B")
            .print();
        Row::time(DESIGN, &setting, "verify-time", || key.verify(100, b"", &[0; 32], &signature)).print();
        Row::time(DESIGN, &setting, "verify-time-first", || {
            check(list, &live.certificate).unwrap().verify(100, b"", &[0; 32], &signature)
        })
        .print();

        let mut meters: Vec<_> = (0..repeats).map(|_| Meter::new(n)).collect();
        for (r, meter) in meters.iter_mut().enumerate() {
            let mut world = world(r as u64);
            let (mut live, made) = world.first(meter, &(0..t).collect::<Vec<_>>(), &[0; 32]).unwrap();
            if made.is_none() {
                world.again(meter, &mut live, b"", &[0; 32]).unwrap();
            }
        }
        bench::report(DESIGN, &setting.clone().with_text("case", "new key, offers made ahead"), &meters);

        if !bench::quick() {
            let lives = if t < 7 { 1 } else { 3 };
            let mut meters: Vec<_> = (0..lives).map(|_| Meter::new(n)).collect();
            let counts: Vec<_> =
                (0..lives).map(|r| run(&mut world(r), &mut meters[r as usize], t, u64::MAX).1).collect();
            let whole = setting.clone().with_text("case", "whole life of a key");
            let each: Vec<_> = counts.iter().map(|&c| (c as f64, 1)).collect();
            Row::mean(DESIGN, &whole, "signatures-per-key", "count", &each).print();
            let sent = |m: &Meter| {
                [Phase::Keygen, Phase::Offline, Phase::Online].map(|p| m.of(p).sent[0]).iter().sum::<u64>()
            };
            let each: Vec<_> = meters.iter().zip(&counts).map(|(m, &c)| (sent(m) as f64, c)).collect();
            Row::mean(DESIGN, &whole, "bytes-with-keygen", "B", &each).print();
            bench::rows(DESIGN, &whole, &meters)
                .iter()
                .filter(|r| ["accept", "rounds-online", "bytes-later"].contains(&r.what.as_str()))
                .for_each(Row::print);
        }
    }
}
