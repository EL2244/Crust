//! What is particular to packed batches: errors that touch single slots, spare places, and holders at any places.
mod common;
use common::*;
use harness::{Meter, Phase, stock};
use moulin_core::field::Fp;
use moulin_core::pack::{Vector, read_values, write_values};
use moulin_core::shamir::{Fit, lagrange, numbers};
use moulin_majority::Step;
use moulin_majority::committee::{Shared, Task};
use moulin_majority::coordinator::{Online, Preparing, Turn};
use moulin_majority::extension::K;
use moulin_majority::prepare::Prepare;
use moulin_majority::suite::D;

/// A batch at 3 of 5 with two slots, where value j of a round gets these errors in its slots, at the points 0 and 129.
/// All messages change, as if the coordinator had read and shared a false value. It gives the rounds of a batch that fails.
fn fails(world: &mut run::World, shared: &Shared, round: usize, j: usize, errors: [i64; 2]) -> Option<u64> {
    let mut meter = Meter::new(10);
    meter.tamper(move |hop, mut message| {
        if hop.phase == Phase::Offline && hop.from_party && hop.step == round - 1 {
            let (x, [a, b]) = (Fp::from_i64(hop.party as i64 + 1), errors.map(Fp::from_i64));
            let pair = &mut message[11 * (j / 2)..11 * (j / 2 + 1)];
            let mut values: Vec<Fp> = read_values(pair);
            values[j % 2] = values[j % 2] + a + (b - a) * x * Fp::from_i64(129).inv();
            pair.copy_from_slice(&write_values(&values));
        }
        Some(message)
    });
    let task = Task::batch(shared, &[1, 2, 3, 4, 5], 4, 2, 3).unwrap();
    world.prepare(&mut meter, shared, 0, task).is_err().then(|| meter.of(Phase::Offline).rounds)
}

#[test]
fn an_error_in_single_slots_fails_the_check() {
    // A square, a sum of signs, a mixed value, a nonce, a product of a coin, and a tied value.
    let places = [(3, 0), (4, 0), (5, 0), (5, 5_632), (6, 1), (6, 5_632), (8, 0), (10, 1), (11, 4)];
    let sweep = |errors: [i64; 2]| {
        let (mut world, shared) = keyed("slots", 3, 5);
        assert_eq!(fails(&mut world, &shared, 5, 0, [0, 0]), None);
        for (round, j) in places {
            // A shifted square that is no square ends the batch at once, so the batch runs again until it has roots.
            let mut runs = (0..40).map(|_| fails(&mut world, &shared, round, j, errors));
            let late = runs.find(|rounds| *rounds > Some(4) || rounds.is_none()).flatten();
            assert!(late >= Some(12), "round {round}, value {j}, errors {errors:?}: {late:?}");
        }
    };
    std::thread::scope(|scope| {
        [[1, 0], [0, 1], [1, -1]]
            .map(|errors| scope.spawn(move || sweep(errors)))
            .map(|run| run.join().unwrap())
    });
}

/// Three slots leave two spare places in each unit of 258, and the holders are not the least parties.
#[test]
fn any_places_may_hold_the_outputs_and_further_values() {
    let (world, shared) = keyed("holders", 3, 7);
    let set = [1, 2, 3, 4, 5, 6, 7];
    let mut task = Task::batch(&shared, &set, 8, 3, 4).unwrap();
    (task.group.holders, task.extra) = (vec![1, 3, 4, 6], [10, 20]);
    let (mut desk, _): (Preparing, _) = Preparing::start_on(&shared, task.clone(), [[1; 64], [2; 64]]);
    let start =
        |i: usize| Prepare::start_on(world.nodes[i].share.as_ref().unwrap(), task.clone(), &[i as u8; 64]);
    let (mut parties, mut messages): (Vec<Prepare>, Vec<Vec<u8>>) = (0..7).map(|i| start(i).unwrap()).unzip();
    let mut batches = Vec::new();
    let mut public = loop {
        let heard: Vec<_> = messages.drain(..).map(Some).collect();
        let (reply, done) = match desk.round(&heard).ok().expect("an honest round passes") {
            Turn::Reply(reply) => (reply, None),
            Turn::Done(batch, reply) => (reply, Some(batch)),
        };
        let mut places = 0..reply.private.len();
        let skips = reply.private.len() > parties.len();
        parties.retain_mut(|party| {
            let place = places.find(|p| !skips || task.group.holders.contains(p)).unwrap();
            match party.round(&reply.to(place)).unwrap() {
                Step::Send(message) => messages.push(message),
                Step::Done(None, message) => {
                    return {
                        messages.push(message);
                        false
                    };
                }
                Step::Done(Some(batch), _) => batches.push(batch),
            }
            true
        });
        if let Some(batch) = done {
            break batch;
        }
    };
    let holders = [2, 4, 5, 7];
    let p = opened(&holders, 1, &batches.iter().map(|b| &b.extra.0[..]).collect::<Vec<_>>());
    let q = opened(&holders, 1, &batches.iter().map(|b| &b.extra.1[..]).collect::<Vec<_>>());
    assert!(p.len() == 10 && q.len() == 20 && p[0] != p[1] && q[0] != q[1]);
    let (numbers, message) = (public.left(), run::framed(b"", b"packed"));
    let (mut online, request) = Online::start(&mut public, &set, &numbers, &message).unwrap();
    let (mut signing, mut messages): (Vec<_>, Vec<Vec<u8>>) =
        batches.iter_mut().map(|b| b.sign(&request, &message).unwrap()).unzip();
    let signatures = loop {
        let heard: Vec<_> = messages.drain(..).map(Some).collect();
        match online.round(&public, &heard).ok().expect("an honest round passes") {
            Turn::Done(signatures, _) => break signatures,
            Turn::Reply(reply) => {
                for j in 0..4 {
                    let (Step::Send(m) | Step::Done((), m)) =
                        signing[j].round(&batches[j], &reply.to(j)).unwrap();
                    messages.push(m);
                }
            }
        }
    };
    assert!(!signatures.is_empty());
    signatures.iter().for_each(|s| stock::assert_verifies(shared.key.bytes(), b"", b"packed", s));
}

/// Among nine parties with two slots, the bare terms of the six that hold no output, over their public weights, would
/// lie on a curve of degree 4.
#[test]
fn terms_of_the_check_leave_under_pads() {
    let ((mut world, shared), mut meter, set) =
        (keyed("check pads", 3, 9), Meter::new(18), Vec::from_iter(1..=9u8));
    let (size, log) = (Vector::values(D).len(), std::rc::Rc::new(std::cell::RefCell::new(Vec::new())));
    let kept = log.clone();
    meter.tamper(move |hop, message| {
        if hop.step == 12 && (hop.from_party || hop.party == 0) {
            kept.borrow_mut().push(message.clone());
        }
        Some(message)
    });
    world.prepare(&mut meter, &shared, 0, Task::batch(&shared, &set, 4, 2, 3).unwrap()).ok().unwrap();
    let log = log.take();
    let coins = Vec::from_iter(
        log[0][4..].chunks((log[0].len() - 4) / 3).map(|e| read_values::<Fp>(&e[size..2 * size])),
    );
    let sigma = K::at(&opened(&[1, 2, 3], 1, &Vec::from_iter(coins.iter().map(|c| &c[..]))), 0);
    let slot = |x: i64| lagrange(&numbers::<Fp>(&set), Fp::from_i64(x));
    let weight = |i: usize| sigma.scale(slot(0)[i]) + (sigma * sigma).scale(slot(129)[i]);
    let rows = (3..9).flat_map(|i| (K::at(&read_values(&log[1 + i][..size]), 0) * weight(i).inv()).0);
    assert!(Fit::at_zero(&set[3..], 4).open(&Vec::from_iter(rows)).is_none());
}
