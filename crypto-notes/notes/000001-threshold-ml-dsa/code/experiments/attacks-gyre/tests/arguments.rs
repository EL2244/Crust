//! A dealer that the corrupt coordinator names twice in the test of B.2, step 4.
use attacks_gyre::Kind;
use attacks_gyre::check::END_VALUES;
use attacks_gyre::desk::{Batch, Side, key_from_dealings};
use attacks_gyre::finish::RESPONSE_VALUES;
use attacks_gyre::outcome::{dropped, event};
use attacks_gyre::switch::Switch;
use attacks_gyre::wire::numbers;
use attacks_gyre::world::World;

const FILE: &str = "arguments";

/// All N = 3f + 1 parties are listed, and the last f are corrupt. The list of dealers leaves out honest party f + 2 and
/// names the last party twice. So f + 1 of the N dealings are known, each row of N - f values has one known
/// relation, and the opened squares fix the bits of the nonce. One approved message follows.
fn play(f: usize, twice: bool) -> String {
    let (n, all) = (3 * f + 1, numbers(3 * f + 1));
    let (mut world, record, sharing) = World::keyed(2 * f + 1, n, f, &all[n - f..], "dealer twice");
    let task = record.task(Kind::Sign, Some(&sharing), 1, 1);
    let mut processes = world.join_all(&record, &task);
    let batch = Batch::start(&mut world, &task, &mut processes).unwrap();
    let seeds: Vec<_> = processes[n - f..].iter_mut().map(|p| (p.party, *world.inside(p).seed)).collect();
    let mut dealers = all.clone();
    if twice {
        dealers.remove(f + 1);
        dealers.push(n as u32);
        processes.remove(f + 1);
    }
    let mut side = Side::test(&mut world, &batch, &dealers, &dealers[..2 * f + 1], processes);
    if side.replies.iter().all(|reply| reply.0 as usize > n - f) {
        return world.outcome("each honest member refuses the list");
    }
    // The desk reads one tag for each other place of the list, and a party at two places sends one fewer.
    let fill = |side: &mut Side| side.replies.last_mut().unwrap().1.extend(vec![0; 32 * usize::from(twice)]);
    side.multiply(&mut world, |_, _| {});
    fill(&mut side);
    side.echo(&mut world);
    fill(&mut side);
    side.relay(&mut world, END_VALUES);
    side.ask_to_sign(&mut world, b"", b"approved");
    fill(&mut side);
    side.echo(&mut world);
    fill(&mut side);
    let c = side.challenges(&mut world).unwrap()[0].c;
    fill(&mut side);
    let psi = side.relay(&mut world, RESPONSE_VALUES).unwrap();
    let known = dealers.iter().filter_map(|&dealer| seeds.iter().find(|seed| seed.0 == dealer));
    let mut dealt: Vec<_> = known.map(|(dealer, seed)| (*dealer, batch.dealt(*dealer, seed, 0))).collect();
    if !twice {
        // The same reading, with zeros for the dealing of party f + 2.
        dealt.push((f as u32 + 2, vec![0; dealt[0].1.len()]));
    }
    match key_from_dealings(&side, &dealt, &psi, &c) {
        Some(s1) => world.judge(&sharing.key, &s1),
        None => world.outcome("no guess of the nonce gives a short key"),
    }
}

#[test]
fn a_dealer_named_twice() {
    for f in [1, 2] {
        let size = format!("{} of {}", 2 * f + 1, 3 * f + 1);
        dropped(FILE, &format!("dealer-twice, {size}"), &[Switch::DealerTwice], "forgery", || play(f, true));
        let on = [(Switch::DealerTwice, 1)];
        event(
            FILE,
            &format!("dealer-twice, {size}, on a list with and without the repeat"),
            &on,
            "forgery",
            |twice| play(f, twice),
        );
    }
}
