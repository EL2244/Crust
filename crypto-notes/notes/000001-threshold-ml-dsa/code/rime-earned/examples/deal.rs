//! Times of a deal at 17 of 25, on one thread: the calls of the dealer, and Take, Load and a new set at a party.
//! The argument is the number of deals on each row, five by default. Times that stand beside the benchmark rows take
//! the flags of bench.sh.
#[path = "../tests/common/mod.rs"]
mod common;

use common::groups::Committee;
use harness::meter::thread_time;
use harness::seed::Seeds;
use rime_earned::groups::{self, Deal};
use rime_earned::{Row, plays};

/// The parties at which Take, Load and a new set are timed. The set holds the first T parties.
const TIMED: [usize; 3] = [0, 8, 16];

fn print(name: &str, mut seconds: Vec<f64>) {
    seconds.sort_by(f64::total_cmp);
    let (n, least, most) = (seconds.len(), seconds[0], seconds[seconds.len() - 1]);
    let median = (seconds[(n - 1) / 2] + seconds[n / 2]) / 2.0;
    println!("  {name}: median {median:.3} s, from {least:.3} to {most:.3}, {n} calls");
}

fn main() {
    let deals = std::env::args().nth(1).map_or(5, |a| a.parse().expect("a number of deals"));
    for number in [14, 17] {
        let row = Row::find(number).expect("a row");
        let (n, set, mut times) = (row.parties(), (1 << row.threshold()) - 1, [const { Vec::new() }; 7]);
        for run in 0..deals {
            let seeds = Seeds::Run(run);
            let c = Committee::new(&row, seeds, 1);
            let (receivers, asks): (Vec<_>, Vec<_>) = (0..n).map(|i| c.receiver(i, 7)).unzip();
            let fresh = seeds.get("deal", 0, 0);
            let (deal, new) =
                thread_time(|| Deal::new(&c.dealer, &c.description, &asks, &fresh).expect("a deal"));
            let (drawn, each): (Vec<_>, Vec<_>) =
                (0..n).map(|i| thread_time(|| deal.drawn(i).expect("a digest"))).unzip();
            let (dealt, finish) = thread_time(|| deal.finish(drawn).expect("parcels"));
            times[3].push(new + each.iter().sum::<f64>() + finish);
            times[0].push(new);
            times[1].extend(each);
            times[2].push(finish);
            for (i, receiver) in receivers.into_iter().enumerate().filter(|x| TIMED.contains(&x.0)) {
                let host = seeds.get("guard", i, 0);
                let (taken, take) =
                    thread_time(|| receiver.take(&dealt.parcels[i], &host).ok().expect("a string"));
                let (key, load) =
                    thread_time(|| groups::load(&c.description, &dealt.kid, i as u16, taken.string(), &host));
                let key = key.expect("a key");
                let (formed, form) = thread_time(|| plays::forms(&key, set));
                assert!(formed);
                times[4].push(take);
                times[5].push(load);
                times[6].push(form);
            }
        }
        println!("row {number}, {} of {n}, {deals} deals", row.threshold());
        let names = [
            "Deal::new (step 3 of the deal and steps 1 to 5 of K4)",
            "Deal::drawn, for one party",
            "Deal::finish, all parcels",
            "the dealer in all",
            "Take",
            "Load",
            "a new set",
        ];
        names.iter().zip(times).for_each(|(name, x)| print(name, x));
    }
}
