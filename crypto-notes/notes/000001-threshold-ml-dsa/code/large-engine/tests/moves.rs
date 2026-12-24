//! Moves of the coordinator on echoes, notes and lists. Each fails under all rules, and works with one rule left out.
use large_engine::base::{Base, Data, Planes, Q, Ring};
use large_engine::keys::{self, Keys, Request, Salt};
use large_engine::list::{self, Part};
use large_engine::points::{self, Terms};
use large_engine::program::{Form, Plan, Program, Shape, Wire};
use large_engine::relay::{Lie, Relay};
use large_engine::run::Run;
use large_engine::{Abort, groups, hash, rule};
use seed_engine::fq::F;

const T: Terms = Terms::new(7, 2, 2);
const LAST: [Part; 1] = [Part { ring: Ring::Q, count: 11, degree: 2 }];

/// A batch with one gate on eleven residues and a whole single source, which the test plays by hand.
struct Hand {
    keys: Vec<Keys>,
    runs: Vec<Run>,
    relay: Relay,
    sent: Vec<Vec<u8>>,
    rid: [u8; 64],
    rounds: usize,
}

fn plan() -> (Plan, Wire) {
    let mut p = Program::new(&T);
    let x = p.source(Ring::Q, Shape::Lanes, 11);
    p.keep(Form { products: vec![(x, x)], ..Form::default() });
    p.source(Ring::Q, Shape::OneWhole, 1);
    (p.finish().unwrap(), x)
}

impl Hand {
    fn new(rules: u64) -> Hand {
        let (keys, plan) = (keys::deal(&T, &[5; 64]), plan().0);
        let salts: Vec<_> = keys.iter().map(|k| Salt::draw(k, &[1; 64], &[1 + k.me() as u8; 64])).collect();
        let bytes = salts.iter().map(|s| s.bytes()).collect();
        let request = Request { kid: [1; 64], setup: keys[0].name(), body: vec![], salts: bytes };
        let start = |(k, salt): (&Keys, Salt)| {
            Run::start_without(
                k,
                plan.clone(),
                (&request, salt),
                (vec![], vec![]),
                &[1 + k.me() as u8; 32],
                rules,
            )
            .unwrap()
        };
        let (runs, sent) = keys.iter().zip(salts).map(start).unzip();
        let relay = Relay::new(plan.clone(), &request).unwrap().without(rules);
        Hand { keys, runs, relay, sent, rid: request.name(&plan), rounds: plan.rounds() }
    }

    fn step(&mut self, j: usize, reply: &[u8]) -> Result<Option<Vec<u8>>, Abort> {
        self.runs[j].step(&self.keys[j], reply, &[9 + j as u8; 32])
    }

    /// Plays rounds from..=to with a change of the replies. It gives the holders that took the last reply.
    fn play(&mut self, from: usize, to: usize, bend: impl Fn(usize, &mut Vec<Vec<u8>>)) -> usize {
        let mut good = T.n;
        for r in from..=to {
            let Ok(mut replies) = self.relay.round(&self.sent) else { return 0 };
            bend(r, &mut replies);
            let next: Vec<_> = (0..T.n).map(|j| self.step(j, &replies[j])).collect();
            good = next.iter().flatten().count();
            if good < T.n {
                return if r == to { good } else { 0 };
            }
            self.sent = next.into_iter().map(|x| x.unwrap().unwrap_or_default()).collect();
        }
        good
    }
}

fn twins(rule: u64, what: usize, play: impl Fn(u64) -> usize) {
    assert_eq!((play(0), play(rule)), (0, what));
}

/// Adds errors to the values of the gate.
fn errors(by: [[u32; 11]; 2]) -> Option<Lie> {
    Some(Box::new(move |_, _, x: &mut Data| {
        let Data::Q(x) = x else { return };
        (0..22).for_each(|i| Q::put(x.plane_mut(i / 11), i % 11, by[i / 11][i % 11] as u64));
    }))
}

fn residues(b: &[u8]) -> Planes<Q> {
    Planes::decode(&b[..32], 1, 11, 23).unwrap()
}

fn minus(x: &Planes<Q>) -> Vec<u8> {
    let (mut out, mut bytes) = (Planes::<Q>::new(1, 11), Vec::new());
    out.add_scaled(x, Q::neg(1));
    out.encode(&mut bytes, 23);
    bytes
}

#[test]
fn weights_come_after_the_notes() {
    twins(rule::NOTES, T.n, |rules| {
        let mut h = Hand::new(rules);
        let chain = |g: [u8; 64], r: u16| hash::digest("large-engine/chain", &[&r.to_le_bytes(), &g]);
        let mut s = hash::oracle("large-engine/weights", &[&(1..4).fold(h.rid, chain), &[3]]);
        let (a, b) = (F::draw(&mut s), F::draw(&mut s));
        h.relay.lie = errors([b.0, F::ZERO.minus(&a).0]);
        h.play(1, h.rounds, |_, _| ())
    });
}

#[test]
fn a_point_off_its_degree_meets_the_test_of_form() {
    twins(rule::FORM, T.n, |rules| {
        let mut h = Hand::new(rules);
        let lengths: Vec<_> =
            Hand::new(rules).relay.round(&h.sent).unwrap().iter().map(|x| x.len()).collect();
        let passed = (32..lengths[6]).step_by(3).map(|at| {
            h = Hand::new(rules);
            h.play(1, h.rounds, |r, x| x[6][at * (r == 1) as usize] ^= (r == 1) as u8)
        });
        passed.max().unwrap()
    });
}

#[test]
fn nobody_lists_after_a_split_level() {
    twins(rule::SECOND, T.n, |rules| {
        let mut h = Hand::new(rules);
        let echo = h.rounds - 3;
        h.play(1, echo, |r, x| x[0][0] ^= (r == echo - 1) as u8)
    });
}

#[test]
fn a_party_goes_on_only_after_join_and_the_first_echo() {
    for (round, rule) in [(1, rule::JOIN), (2, rule::FIRST)] {
        twins(rule, T.n, |rules| {
            Hand::new(rules).play(1, round, |r, x| x.iter_mut().for_each(|y| y[0] ^= (r == round) as u8))
        });
    }
}

/// A false gate, played up to the messages of Blind.
fn false_gate(rules: u64) -> Hand {
    let mut h = Hand::new(rules);
    h.relay.lie = errors([[1; 11], [0; 11]]);
    assert_eq!(h.play(1, h.rounds - 2, |_, _| ()), T.n);
    h
}

#[test]
fn a_bent_last_list_is_refused() {
    twins(rule::LIST_MACS, T.n, |rules| {
        let mut h = false_gate(rules | rule::LIST_OWN);
        let (last, e) = (h.rounds, std::cell::RefCell::new(Vec::new()));
        h.play(last - 1, last, |r, x| {
            if r < last {
                e.replace(minus(&residues(&x[0])));
            }
            for y in x.iter_mut().filter(|_| r == last) {
                (0..3).for_each(|j| y[32 * j..32 * (j + 1)].copy_from_slice(&e.borrow()));
            }
        })
    });
}

/// At the greatest degree the other honest holders do not fix a list, so two cheaters bend the point of the receiver alone.
#[test]
fn a_list_holds_the_own_point() {
    twins(rule::LIST_OWN, 1, |rules| {
        let (keys, parts) = (keys::deal(&T, &[5; 64]), [Part { ring: Ring::Q, count: 1, degree: 4 }]);
        let bent = |j: usize| (1..5).fold(1, |x, h| Q::mul(x, Q::add(j as u64, Q::neg(h))));
        let point = |x: u64| [Data::Q(Planes { planes: 1, count: 1, data: vec![x as u32] })];
        let sent: Vec<_> = (0..T.n).map(|j| list::send(&keys[j], &[1; 64], &point(bent(j)), rules)).collect();
        let replies = list::relay(&T, &parts, &sent).unwrap().0;
        list::take(&keys[0], &[1; 64], (&parts, &point(0)), &replies[0], rules).is_ok() as usize
    });
}

#[test]
fn the_last_list_names_the_last_sum() {
    twins(rule::LAST_SUM, 4, |rules| {
        let mut h = false_gate(rules);
        let replies = h.relay.round(&h.sent).unwrap();
        let mut lists: Vec<_> = (0..3).map(|j| h.step(j, &replies[j]).unwrap().unwrap()).collect();
        let nodes: Vec<_> = (0..3).map(|j| T.point::<Q>(j)).collect();
        let (weights, mut mask) = (points::lagrange::<Q>(&nodes, &[T.slot::<Q>(0)]), Planes::<Q>::new(1, 11));
        (0..3).for_each(|j| mask.add_scaled(&residues(&lists[j]), weights[j][0]));
        lists.extend((3..T.n).map(|j| h.step(j, &minus(&mask)).unwrap().unwrap()));
        let replies = list::relay(&T, &LAST, &lists).unwrap().0;
        (0..T.n).filter(|j| h.step(*j, &replies[*j]).is_ok()).count()
    });
}

/// The xor of the MACs that end or start the message of a holder.
fn reflected(macs: &[u8]) -> Vec<u8> {
    (0..32).map(|k| macs.iter().skip(k).step_by(32).fold(0, |s, b| s ^ b)).collect()
}

#[test]
fn an_echo_names_its_ends() {
    twins(rule::ECHO_ENDS, T.n, |rules| {
        let mut h = Hand::new(rules);
        let echo = h.rounds - 3;
        h.play(1, echo - 1, |r, x| x[0][0] ^= (r == echo - 1) as u8);
        let own: Vec<_> = h.sent.iter().map(|x| reflected(x)).collect();
        h.play(echo, echo, |_, x| x.clone_from(&own))
    });
}

/// Two cheaters and one honest list give all points of the last mask. Each other holder is shown its own point as a
/// constant list.
#[test]
fn a_list_names_its_ends() {
    twins(rule::LIST_ENDS, 4, |rules| {
        let mut h = false_gate(rules);
        let replies = h.relay.round(&h.sent).unwrap();
        let lists: Vec<_> = (0..3).map(|j| h.step(j, &replies[j]).unwrap().unwrap()).collect();
        let nodes: Vec<_> = (0..3).map(|j| T.point::<Q>(j)).collect();
        let passes = |v: &usize| {
            let (weights, mut point) =
                (points::lagrange::<Q>(&nodes, &[T.point::<Q>(*v)]), Planes::<Q>::new(1, 11));
            (0..3).for_each(|j| point.add_scaled(&residues(&lists[j]), weights[j][0]));
            let own = h.step(*v, &minus(&point)).unwrap().unwrap();
            h.step(*v, &[own[..32].repeat(3), reflected(&own[32..])].concat()).is_ok()
        };
        (3..T.n).filter(passes).count()
    });
}

/// The digests after the notes and after each level, whose blocks are 3, 3 and 4, up to the messages of Open.
fn to_open(h: &mut Hand) -> Vec<[u8; 64]> {
    let last = h.rounds - 2;
    let round = |r| (assert_eq!(h.play(r, r, |_, _| ()), T.n), h.relay.digest()).1;
    (1..last).map(round).collect::<Vec<_>>()[2..6].to_vec()
}

fn coin(g: &[u8; 64], nodes: usize) -> Vec<F> {
    F::basis(nodes, &F::draw(&mut hash::oracle("large-engine/coin", &[g, &[3]])))
}

#[test]
fn the_last_error_is_blinded() {
    twins(rule::BLIND, T.n, |rules| {
        let mut h = Hand::new(rules);
        h.relay.lie = errors([[1; 11], [0; 11]]);
        let (g, last) = (to_open(&mut h), h.rounds);
        let mut s = hash::oracle("large-engine/weights", &[&g[0], &[3]]);
        let (value, _, family) = (F::draw(&mut s), F::draw(&mut s), F::draw(&mut s));
        let first = value.times(&family).times(&F([1; 11]));
        let error = [5, 5, 7].iter().zip(&g[1..]).fold(first, |d, (n, g)| d.times(&coin(g, *n)[0]));
        h.play(last - 2, last, |r, x| {
            for y in x.iter_mut().filter(|_| r == last - 1) {
                let mut e = residues(y);
                e.data.iter_mut().zip(error.0).for_each(|(a, b)| *a = Q::add(*a as u64, b as u64) as u32);
                y.clear();
                e.encode(y, 23);
            }
        })
    });
}

/// Open shows in each slot a sum of the eleven hidden factors, under weights that all know.
#[test]
fn open_hides_the_factors() {
    twins(rule::Y0, 2, |rules| {
        let mut h = Hand::new(rules);
        let (g, x) = (to_open(&mut h), plan().1);
        let (by, shown) = ([coin(&g[1], 3), coin(&g[2], 3), coin(&g[3], 4)], h.relay.round(&h.sent).unwrap());
        let nodes: Vec<_> = (0..T.n).map(|j| T.point::<Q>(j)).collect();
        let slots = Planes::<Q>::decode(&shown[0][160..], 1, 22, 23).unwrap();
        let agrees = |s: &usize| {
            let (weights, mut factors) =
                (points::lagrange::<Q>(&nodes, &[T.slot::<Q>(*s)]), Planes::<Q>::new(1, 11));
            for (run, weight) in h.runs.iter().zip(weights) {
                let Data::Q(points) = run.peek(x) else { unreachable!() };
                factors.add_scaled(points, weight[0]);
            }
            let entry = |i: usize| if i == 0 { 1 } else { factors.data[i - 1] };
            let sum =
                (0..12).fold(F::ZERO, |y, i| y.plus(&by[1][i / 4].times(&by[2][i % 4]).scale(entry(i))));
            sum.times(&by[0][0]).0[..] == slots.data[11 * s..11 * (s + 1)]
        };
        (0..2).filter(agrees).count()
    });
}

#[test]
fn keys_of_three_agree_or_are_not_stored() {
    twins(rule::GROUP_ECHO, T.n, |rules| {
        let start = |k: &Keys| {
            groups::Setup::new(k, &[1 + k.me() as u8; 64]).map(|x| (x.0.without(rules), x.1)).unwrap()
        };
        let (mut states, mut sent): (Vec<_>, Vec<_>) = keys::deal(&T, &[5; 64]).iter().map(start).unzip();
        for round in 1..groups::ROUNDS {
            let mut replies = groups::relay(&T, round, &sent).unwrap();
            replies.iter_mut().flatten().for_each(|b| *b ^= (round == 2) as u8);
            (states, sent) = states.into_iter().zip(&replies).map(|(s, r)| s.step(r).unwrap()).unzip();
        }
        let replies = groups::relay(&T, groups::ROUNDS, &sent).unwrap();
        states.into_iter().zip(&replies).filter_map(|(s, r)| s.finish(r).ok()).count()
    });
}
