//! The sorting as a program on the engine, with folds, without them and on slots.
use seed_engine::hash;
use seed_engine::keys::{Long, Terms, deal};
use seed_engine::name::{Request, Salt};
use seed_engine::program::{Parties, Plan, Ring, Wire};
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use yedoma::gates::Builder;
use yedoma::profile::Kind;
use yedoma::sort::{Sorted, lane, sort};

/// The parts of one kind in one slot: the inputs of party 0 with their values, and the results.
struct Parts {
    kind: Kind,
    slot: usize,
    near: Vec<Vec<usize>>,
    inputs: Vec<(Wire, Vec<u64>)>,
    out: Sorted<Builder>,
}

/// The payload of a place, which lies in the zone. A borrow comes with side 0 only.
fn payload(kind: Kind, n: usize, a: usize) -> u64 {
    let top = if kind == Kind::Low { n % 3 } else { n % 2 };
    ((n * 37 + a * 11) % 500 + 5 + 512 * top) as u64
}

fn parts(c: &mut Builder, kind: Kind, slot: usize, count: usize) -> Parts {
    let (s, width) = (kind.shape(), if kind == Kind::Low { 11 } else { 10 });
    let mut coins = hash::oracle("test/sorting", &[&[slot as u8, s.slots as u8]]);
    let mut place = || (coins.byte() as usize * 256 + coins.byte() as usize) % s.places;
    let mut near: Vec<Vec<usize>> = (0..count).map(|a| (0..(a + 3) % 9).map(|_| place()).collect()).collect();
    near[count - 1] = (0..s.slots + 1).map(|i| i * 31).collect();
    let mut planes = vec![vec![0u64; (s.places * count).div_ceil(64)]; 1 + width];
    for a in 0..count {
        near[a].sort();
        near[a].dedup();
        let mut set =
            |plane: usize, n| planes[plane][lane(&s, count, n, a) / 64] |= 1 << (lane(&s, count, n, a) % 64);
        near[a].iter().for_each(|&n| set(0, n));
        (0..s.places * width)
            .filter(|i| payload(kind, i / width, a) >> (i % width) & 1 == 1)
            .for_each(|i| set(1 + i % width, i / width));
    }
    c.program.turn_to(slot);
    let wires: Vec<_> = (0..1 + width).map(|_| c.program.input(0, Ring::Bit, s.places * count, 1)).collect();
    let out = sort(c, kind, count, wires[0], &wires[1..]);
    out.place.iter().chain(&out.payload).chain([&out.live, &out.lambda]).for_each(|&w| c.program.output(w));
    Parts { kind, slot, near, inputs: wires.into_iter().zip(planes).collect(), out }
}

/// A batch, where the coordinator flips one bit of all replies of a round. It gives the runs that passed.
fn batch(t: &Terms, plan: &Plan, all: &[Parts], flip: Option<usize>) -> Vec<Run> {
    let keys = deal(t, &[5; 64], &[5; 64]).unwrap();
    let salts: Vec<_> = keys.iter().map(|k| Salt::draw(k, &[1; 64], &[k.me as u8 + 1; 64])).collect();
    let (preparers, listed) = (plan.parties().preparers, salts.iter().map(Salt::bytes).collect());
    let request =
        Request { kid: [1; 64], setup: keys[0].name, preparers, outsiders: 0, body: vec![], salts: listed };
    let start = |(k, salt)| Run::start(k, salt, &request, b"", plan.clone()).unwrap();
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = keys.iter().zip(salts).map(start).unzip();
    let mut relay = Relay::new(plan.clone(), &request.name(b""));
    for step in 0..=plan.rounds() {
        let mut replies = relay.round(&sent).unwrap();
        replies.iter_mut().filter(|_| flip == Some(step)).for_each(|r| *r.last_mut().unwrap() ^= 1);
        for (j, run) in runs.iter_mut().enumerate() {
            run.take(&keys[j], &replies[j]).unwrap();
            let own = all.iter().flat_map(|p| &p.inputs).filter(|_| step + j == 0);
            own.for_each(|(w, bits)| run.enter_bits(*w, bits.clone()));
            sent[j] = run.send(&keys[j]).unwrap();
        }
    }
    let replies = relay.round(&sent).unwrap();
    let ends: Vec<_> = runs.iter_mut().zip(&replies).map(|(run, r)| run.finish(r).is_ok()).collect();
    runs.into_iter().zip(ends).filter(|x| x.1).map(|x| x.0).collect()
}

/// The numbers on these wires, from the points of the first f + 1 parties.
fn read(t: &Terms, runs: &[Run], slot: usize, wires: &[Wire], lane: usize) -> u64 {
    let (e, panel) = (t.small(), (1 << (t.f + 1)) - 1);
    let bit = |w: Wire| {
        let point = |j: usize| {
            let (planes, words) = (runs[j].bits(w), runs[j].bits(w).len() / e.m);
            (0..e.m).fold(0, |x, c| x | ((planes[c * words + lane / 64] >> (lane % 64)) as u8 & 1) << c)
        };
        (0..=t.f).fold(0, |x, j| x ^ e.mul(e.lagrange_at(panel, j, t.slot(slot)), point(j)))
    };
    wires.iter().enumerate().map(|(i, &w)| (bit(w) as u64) << i).sum()
}

fn program(n: usize, f: usize, slots: usize, counts: [usize; 3]) -> (Terms, Plan, Vec<Parts>) {
    let t = Terms { n, f, holders: [3; 64], long: Long::Aes, slots };
    let (all, narrow) = ((1 << n) - 1, (1 << (f + 1)) - 1);
    let parties = Parties { preparers: all, outsiders: 0, wide: all, narrow, folds: n <= 3 * f };
    let mut c = Builder::new(&t, parties);
    let kinds = [Kind::Low, Kind::Kept, Kind::Fresh];
    let made = (0..3 * slots).map(|i| parts(&mut c, kinds[i % 3], i / 3, counts[i % 3])).collect();
    assert!(c.lists.is_empty());
    (t, c.program.finish().unwrap(), made)
}

fn sorts(n: usize, f: usize, slots: usize, counts: [usize; 3]) {
    let (t, plan, all) = program(n, f, slots, counts);
    let runs = batch(&t, &plan, &all, None);
    assert_eq!(runs.len(), n);
    for p in &all {
        let (count, slots) = (p.near.len(), p.kind.shape().slots);
        for (a, j) in (0..count).flat_map(|a| (0..slots).map(move |j| (a, j))) {
            let get = |wires: &[Wire]| read(&t, &runs, p.slot, wires, j * count + a);
            let marks = get(&[p.out.live, p.out.lambda]);
            match p.near[a].get(j) {
                _ if a + 1 == count => assert_eq!(marks, 2 * (j == 0) as u64),
                Some(&at) => assert_eq!(
                    (get(&p.out.place), get(&p.out.payload), marks),
                    (at as u64, payload(p.kind, at, a), 1)
                ),
                None => assert_eq!((get(&p.out.place), get(&p.out.payload), marks), (0, 0, 0)),
            }
        }
    }
}

#[test]
fn parts_are_sorted_on_points() {
    sorts(3, 1, 1, [5, 3, 4]);
    sorts(5, 2, 1, [2, 2, 2]);
    sorts(4, 1, 1, [2, 2, 2]);
    sorts(4, 1, 2, [3, 2, 3]);
    sorts(7, 2, 3, [2, 2, 2]);
}

#[test]
fn a_false_reply_in_any_round_fails() {
    for (n, slots) in [(3, 1), (4, 2)] {
        let (t, plan, all) = program(n, 1, slots, [2, 2, 2]);
        assert_eq!(batch(&t, &plan, &all, None).len(), n);
        (2..=32).for_each(|round| assert!(batch(&t, &plan, &all, Some(round)).is_empty(), "round {round}"));
    }
}
