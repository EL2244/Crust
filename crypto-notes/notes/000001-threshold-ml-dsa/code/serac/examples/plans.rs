//! Costs of a later signature, computed with no run: the bytes and rounds of the built programs at the usual sizes of
//! batches, times the mean use that the constants give. Challenges are admitted and responses fit the format with
//! chance 0.985 each. With one stage the rows of the first kind are left out, since their pools run dry.
//! cargo run --release -p serac --features lab --example plans [-- STAGES] [ahead=no] [sealed, under this feature]
use seed_engine::keys::{Long, Terms};
use seed_engine::program::Plan;
use serac::deposits::Places;
use serac::order::Name;
use serac::profile::{Kind, Profile};
use serac::view::{FIRST, Limits};
use serac::{answer, attempts, kits, nonces};

/// Bytes that holder j sends and receives in a batch with a body of this length.
fn bytes(plan: &Plan, n: usize, j: usize, body: usize) -> [f64; 2] {
    let last: usize = plan.rings().iter().map(|r| r.bytes(1)).sum();
    let sent: usize = (1..=plan.rounds()).map(|r| plan.sent(r, j)).sum();
    let got: usize = (1..=plan.rounds()).map(|r| plan.replied(r, j)).sum();
    [(sent + 64 + (32 + last) * (n - 1)) as f64, (got + 138 + body + 64 * n + 32 + last) as f64]
}

fn plans(p: &Profile, sizes: [usize; 3], ahead: bool) {
    let (c, t, first) = (&p.cores, p.t, p.kind == Kind::First);
    let terms = Terms { n: c.n, f: c.f, holders: [0; 64], long: Long::Aes, slots: c.slots };
    let (all, signers) = ((1u32 << c.n) - 1, ((1u32 << t) - 1) << (c.n - t));
    let lost = |r: &nunatak_cores::profile::Range| (r.block.0 + r.block.1 + 32 * 196) as f64 / 8380417.0;
    let stage: f64 = c.places().1[..c.block()].iter().map(|r| 1.0 - lost(r)).product();
    let (step, format) = (p.scale as f64 * 8380417.0 / 131072.0, 0.985);
    let circle = 131072.0 / (9.0 * step) / 64.0;
    let test = (-9.05 * 843.0 / (3.0 * step)).exp() * (1.0 - (-circle).exp()) / circle;
    let tried = 1.0 / (0.985 * stage.powi(c.stages as i32) * test * format);
    let opened: Vec<f64> = (0..c.stages).map(|s| tried * 0.985 * stage.powi(s as i32)).collect();
    let void = t as f64 * 1536.0 / 8380417.0;
    let (used, calls) = ((tried + ahead as u8 as f64) / (1.0 - void), 1.0 / (test * format));
    let served = opened[c.stages - 1].max(if first { calls * 2.0 } else { 0.0 });
    let old = |k: usize, part: usize| Some(Name { batch: [0; 64], index: 4 * k + part });
    let new = |s: usize| ((opened[s] / used + void) * sizes[0] as f64).round() as usize;
    let names: Vec<Vec<_>> = (0..sizes[0])
        .map(|k| (0..=c.stages).map(|i| old(k, i).filter(|_| i == 0 || k >= new(i - 1))).collect())
        .collect();
    let made = [
        attempts::Layout::new(p, &terms, (signers, all, 0), &names).unwrap().1,
        nonces::plan(p, &terms, signers, all, sizes[1]).unwrap(),
        kits::plan(p, &terms, signers, all, sizes[2]).unwrap(),
    ];
    let share = [used / sizes[0] as f64, calls / sizes[1] as f64, served / sizes[2] as f64];
    let bodies = [8 + 64 * 6 + 3 * (1 + c.stages) * sizes[0], 7 + 64 * first as usize, 7];
    let limits = Limits::new(p);
    let parts = p.parts(signers);
    let batch = |i: usize, j: usize, side: usize| {
        // The signers deal attempts in turns.
        let turns: Vec<_> = if i == 0 && signers >> j & 1 == 1 { (c.n - t..c.n).collect() } else { vec![j] };
        let all = turns.iter().map(|&l| bytes(&made[i], c.n, l, bodies[i])[side]).sum::<f64>();
        share[i] * all / turns.len() as f64
    };
    let total = |j: usize, side: usize| {
        let mut sum = (0..3).map(|i| batch(i, j, side)).sum::<f64>();
        // How often step s is sent. Only an attempt that goes on gets the reply, and each call has a head.
        let sends =
            |s: usize| if s == 0 { used * (1.0 - void) } else { *opened.get(s - 1).unwrap_or(&calls) };
        let step = |s| match side {
            0 => sends(s) * limits.sent_bytes(&parts, s, j) as f64,
            _ => {
                sends(s) * (20.0 + 10.0 * (s == c.stages) as u8 as f64)
                    + sends(s + 1) * limits.reply_bytes(&parts, s) as f64
            }
        };
        if signers >> j & 1 == 1 {
            sum += (0..=c.stages).map(step).sum::<f64>();
            let last =
                if first { answer::OPEN + answer::answer_bytes(t) } else { (FIRST + 32) * (c.f + 1) + 3680 };
            sum += calls * if side == 0 { last } else { 20 + first as usize * 153 } as f64;
        } else if first && side == 0 {
            sum +=
                calls * Places::Nonce([0; 64], 0).bytes(t) as f64 + served * Places::Kit(0).bytes(t) as f64;
            sum += share[2] * Places::Pool.bytes(t) as f64;
        } else if side == 1 {
            sum += 10.0 * opened.iter().sum::<f64>();
        }
        sum
    };
    // Rounds with a top alone. With look-ahead one more comes if a top is refused and nothing stands ahead.
    let ends = |s: usize| (opened[s - 1] - opened.get(s).unwrap_or(&1.0)) * 0.015f64.powi(s as i32);
    let tops = if ahead { (1.0 + (1..=c.stages).map(ends).sum::<f64>()) / 0.985 } else { tried };
    let rounds = tops + opened.iter().sum::<f64>() + calls * (1 + first as usize) as f64;
    let kb = |from: std::ops::Range<usize>, side| from.map(|j| total(j, side)).fold(0.0, f64::max) / 1e3;
    print!("{t} of {} | {:.1}; {:.1}; {:.1}", c.n, kb(0..c.n, 0), kb(0..c.n, 1), kb(0..c.n - t, 0));
    print!(" | {rounds:.1}");
    for i in 0..3 {
        // Salts, Join and Verdict, and in the first kind the deposits.
        let rounds = made[i].rounds() + 3 + (first && i > 0) as usize;
        print!(" | {rounds}; {:.1}", batch(i, c.n - 1, 0) / 1e3);
    }
    println!();
}

fn main() {
    let (stages, ahead) =
        (std::env::args().find_map(|a| a.parse().ok()), !std::env::args().any(|a| a == "ahead=no"));
    println!(
        "T of N | kB sent; received; sent by a helper | rounds online | attempts, nonces, kits: rounds; kB sent"
    );
    for (t, n, f) in
        [(2, 3, 1), (3, 5, 2), (5, 5, 2), (5, 9, 4), (5, 7, 2), (7, 10, 3), (9, 13, 4), (17, 25, 8)]
    {
        let p = Profile::row(t, n, f, stages.unwrap_or(2)).expect("1, 2 or 3 stages");
        #[cfg(feature = "sealed")]
        let p = if std::env::args().any(|a| a == "sealed") { p.sealed() } else { p };
        if p.kind == Kind::First && p.cores.stages == 1 {
            continue;
        }
        plans(
            &p,
            [128, if p.cores.slots == 1 { 32 } else { 36 / p.cores.slots * p.cores.slots }, 256],
            ahead,
        );
    }
}
