//! Majority and helped Moulin, without the sealed layer and with it.
#[path = "../../../../moulin/helped/support/run.rs"]
mod helped_run;
#[path = "../../../../moulin/majority/support/run.rs"]
mod majority_run;
mod online;
mod routes;
mod world;

use harness::seed::Seeds;
use harness::{Meter, stock};
use moulin_core::field::Fp;
use moulin_majority::Abort;
use moulin_majority::committee::Task;
use moulin_majority::sealed::Prepare;
use online::{Third, from_pairs, six};
use resets::{Forgery, NEVER};
use routes::{Running, disclosure, early_coin, shifted_entry, shifted_sum};
use world::{Helped, Party, Record, World, each};

fn accepted(f: Option<Forgery>) {
    let f = f.expect("a forgery");
    stock::assert_verifies(&f.pk, b"", NEVER, &f.sig);
}

/// A key of majority Moulin, and a batch on all parties that packs k values for T holders.
fn majority(t: usize, n: usize, attempts: usize, k: usize) -> (World, Task) {
    let mut run = majority_run::World::new(n, Seeds::Fixed("resets"));
    let on = run.keygen(&mut Meter::new(n), &run.committee(t, 0, n), 0).ok().unwrap();
    let task = Task::batch(&on, &Vec::from_iter(1..=n as u8), attempts, k, t).unwrap();
    let shares = run.nodes.into_iter().map(|node| node.share.unwrap()).collect();
    (World { on, shares, sealed: false, old_list: false }, task)
}

/// A key of helped Moulin at 3 of 5 with f = 2, and a batch in which parties 4 and 5 help.
fn helped(attempts: usize) -> (World, Task) {
    let mut run = helped_run::World::new(5, Seeds::Fixed("resets"));
    let on = run.keygen(&mut Meter::new(5), &run.committee(3, 2, 0, 5), 0).ok().unwrap();
    let task = moulin_helped::committee::batch(&on, &[1, 2, 3, 4, 5], &[1, 2, 3], attempts, 0, 0).unwrap();
    let shares = run.nodes.into_iter().map(|node| node.share.unwrap()).collect();
    (World { on, shares, sealed: false, old_list: false }, task)
}

type Route = fn(&World, &Record, usize, Running) -> Option<Vec<Fp>>;

/// A route on place 0, whose source repeats. Without the layer it gives the key beside f corrupt places, though all
/// others are good, and f + 1 repeats give it to the coordinator alone. In the controls the party draws anew, or only f
/// places are read. With the layer one good place stops the route, and it gives the key once no place is good.
fn route<P: Party>((mut w, task): (World, Task), corrupt: &[usize], good: usize, play: Route) {
    let record = w.honest::<P>(&task, &[]).record;
    let read = |i| (i, play(&w, &record, i, &[(i, 0)]).expect("a share"));
    assert!(read(0).1[..1_280] == w.shares[0].mod_p[..1_280]);
    accepted(w.forge(&[read(0)], corrupt));
    let hits = Vec::from_iter((0..=corrupt.len()).map(read));
    accepted(w.forge(&hits, &[]));
    assert!(w.forge(&hits[1..], &[]).is_none() && play(&w, &record, 0, &[(0, 1)]).is_none());
    w.sealed = true;
    let (record, mut running) =
        (w.honest::<P>(&task, &[]).record, Vec::from_iter((0..w.shares.len()).map(|i| (i, 0))));
    accepted(w.forge(&[(0, play(&w, &record, 0, &running).expect("a share"))], corrupt));
    running.remove(good);
    for old_list in [false, true] {
        w.old_list = old_list;
        assert!(play(&w, &record, 0, &running).is_none());
    }
}

#[test]
fn route_a() {
    route::<Prepare>(majority(3, 3, 4, 0), &[1], 2, disclosure::<Prepare>);
    route::<Prepare>(majority(5, 5, 4, 0), &[1, 2], 4, disclosure::<Prepare>);
    route::<Prepare>(majority(3, 5, 4, 2), &[1], 2, disclosure::<Prepare>);
    route::<Helped>(helped(4), &[1, 3], 2, disclosure::<Helped>);
}

#[test]
fn route_b() {
    route::<Prepare>(majority(3, 3, 8, 0), &[1], 2, shifted_sum::<Prepare>);
    route::<Helped>(helped(8), &[1, 3], 2, shifted_sum::<Helped>);
}

#[test]
fn route_e() {
    route::<Prepare>(majority(5, 5, 8, 0), &[1, 2], 4, shifted_entry::<Prepare>);
    route::<Helped>(helped(8), &[1, 3], 2, shifted_entry::<Helped>);
}

#[test]
fn route_g() {
    let (mut w, task) = majority(3, 3, 16, 0);
    for (sealed, passes, fails) in
        [(false, &[(0, 0)][..], &[(1, 0)][..]), (true, &[(0, 0), (1, 0), (2, 0)], &[(0, 0), (1, 0)])]
    {
        w.sealed = sealed;
        let honest = six(&mut w.honest(&task, &[]), b"one").signatures;
        let cheated = six(&mut early_coin(&w, &task, passes).expect("false values pass"), b"one").signatures;
        let left = cheated.iter().filter(|sig| !honest.contains(sig)).count();
        println!(
            "route G, sealed {sealed}: {} of 16 sign, then {} with {left} rejected",
            honest.len(),
            cheated.len()
        );
        assert!(left > 0 && early_coin::<Prepare>(&w, &task, fails).is_none());
    }
}

/// Place 0 repeats and place 1 is corrupt. All others are good.
fn single_lies<P: Party>((mut w, task): (World, Task)) {
    let bare = routes::sweep::<P>(&w, &w.honest::<P>(&task, &[]).record, &[(0, 0)]);
    w.sealed = true;
    let record = w.honest::<P>(&task, &[]).record;
    let sealed = routes::sweep::<P>(&w, &record, &[(0, 0), (1, 0)]);
    w.old_list = true;
    let [lies, refused, _] = routes::sweep::<P>(&w, &record, &[(0, 0)]);
    assert!(lies > 0 && refused == lies, "the party tests the hash of its private part");
    println!("batch of {}: lies, refused, read: {bare:?}, and sealed {sealed:?}", w.shares.len());
    assert!(4 * bare[2] >= bare[0] && sealed[2] == 0 && sealed[1] < sealed[0]);
}

#[test]
fn single_lies_in_a_batch() {
    single_lies::<Prepare>(majority(3, 3, 4, 0));
    single_lies::<Prepare>(majority(3, 5, 4, 2));
}

#[test]
#[ignore = "half a minute on twelve cores"]
fn single_lies_at_f_2() {
    single_lies::<Prepare>(majority(5, 5, 4, 0));
    single_lies::<Helped>(helped(4));
}

#[test]
fn six_rounds_on_copies_of_a_ready_batch() {
    let (mut w, task) = majority(3, 3, 8, 0);
    for sealed in [false, true] {
        w.sealed = sealed;
        let mut made = w.honest(&task, &[]);
        let one = six(&mut made, b"one");
        accepted(from_pairs(&w, &one, &six(&mut w.honest(&task, &[]), b"two")));
        assert!(from_pairs(&w, &one, &six(&mut w.honest(&task, &[2]), b"two")).is_none());
        assert_eq!(
            online::sweep_six(&w, &made.record, &one, 0, 1),
            [1, 1, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6]
        );
    }
}

/// The good signer is at place 2. It draws anew in a second batch, or its messages on the first message are replayed.
#[test]
fn four_rounds_on_copies_of_a_ready_batch() {
    let (mut w, task) = helped(8);
    w.sealed = true;
    let one = online::four(&w, &task, b"one", &[]).1;
    accepted(from_pairs(&w, &one, &online::four(&w, &task, b"two", &[]).1));
    assert!(from_pairs(&w, &one, &online::four(&w, &task, b"two", &[2]).1).is_none());
    let plays = [Third::Good, Third::Known, Third::Copied].map(|third| [(third, b"one"), (third, b"two")]);
    let mut got = each(plays.as_flattened(), |x| online::other_challenges(&w, &task, &one, x.1, x.0));
    let controls = got.split_off(2);
    let beside_good = Vec::from_iter(got.iter().map(|(withheld, forgery)| (*withheld, forgery.is_some())));
    assert_eq!(beside_good, [(true, false); 2], "withheld, and no forgery");
    controls.into_iter().for_each(|control| accepted(control.1));
}

#[test]
fn other_requests_to_a_copy_of_a_ready_batch() {
    let (mut w, task) = helped(4);
    w.sealed = true;
    let record = w.honest::<Helped>(&task, &[]).record;
    let ([count, sent, bare], alone) =
        (online::fewer_attempts(&w, &record, &[1]), online::fewer_attempts(&w, &record, &[1, 2]));
    assert!(count > 0 && sent < 2 && bare < 2, "other attempts get another pad");
    assert_eq!(alone[2], count, "with no good signer the old values return");
    let got =
        each(&[None, Some(1), Some(2), Some(3), Some(4)], |&good| online::six_round_form(&w, &record, good));
    let refused = |index| Err(Abort::Complaint(index));
    assert_eq!(got, [Ok(()), refused(2), refused(3), refused(4), refused(5)], "a new tag of each holder");
}

#[test]
fn single_lies_in_the_four_rounds() {
    let (mut w, task) = helped(4);
    w.sealed = true;
    let (beside_good, alone) = (online::sweep_four(&w, &task, &[1]), online::sweep_four(&w, &task, &[1, 2]));
    println!(
        "four rounds: lies, messages, withheld, returned: {beside_good:?}, and with no good signer {alone:?}"
    );
    assert!(beside_good[3] == 0 && alone[3] + alone[2] == alone[1]);
}
