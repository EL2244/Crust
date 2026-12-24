//! T - 1 curious signers of T take the key, and sign alone: by default 66 of 67, in a group of N = 100.
//! Arguments: T, N, no or reject, seed.
mod farm;

use leak_demo::attack::forge;
use leak_demo::run::{Group, Reading, Tally, proved_count};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let number = |i: usize, or: u64| args.get(i).map_or(or, |a| a.parse().expect("a number"));
    let (t, n) = (number(0, 67) as usize, number(1, 100) as usize);
    assert!((1..=n).contains(&t), "T must lie between 1 and N");
    let reject = args.get(2).is_some_and(|a| a == "reject");
    let seed =
        if args.len() > 3 { harness::seed::fixed("leak-demo", number(3, 0)) } else { harness::seed::fresh() };
    let group = Group::new(t, n, reject, seed);
    let pk = &group.public.pk;
    let (i, sig) =
        (0..).find_map(|i| Some((i, group.attempt(i, true, &mut Tally::default())?))).expect("one passes");
    harness::stock::assert_verifies(pk, b"", &Group::message(i), &sig);
    println!("{t} of {n}, rejection {reject}: the group's signature verifies");
    println!("log2(responses)  error s1  error s2  predicted  slope  wrong");
    let show = |r: Reading| {
        let log = (r.count as f64).log2();
        let (one, two, predicted) = (r.error_one, r.error_two, r.predicted_two);
        println!("{log:15.3} {one:9.3} {two:9.3} {predicted:10.3} {:6.3} {:6}", r.slope, r.wrong);
    };
    // The estimate is read at steps of an eighth of a bit. Every fourth reading is shown, and the last.
    let mut step = 0;
    let (tally, key) = farm::attack(&group, proved_count(t) as u64, |r| {
        step += 1;
        if step % 4 == 1 {
            show(r);
        }
    });
    if step % 4 != 1 {
        show(group.read(&tally.sums));
    }
    let seen = tally.sums.count as f64;
    println!(
        "attempts {}, responses seen {seen}, valid {} of {}, inexact tests {}",
        tally.attempts, tally.valid, tally.finished, tally.capped
    );
    println!("proved count 2^{:.2}", proved_count(t).log2());
    assert!(!reject || key.is_none(), "the control gave the key away");
    match key {
        Some(sk) => {
            let message = b"a message that the honest party never saw";
            harness::stock::assert_verifies(pk, b"", message, &forge(&sk, message, &harness::seed::fresh()));
            println!("key found after 2^{:.2} responses; the forgery verifies", seen.log2());
        }
        None => println!("no key after 2^{:.2} responses", seen.log2()),
    }
}
