//! The ML-KEM keys of a committee whose resharing failed. They are read later, and take the pads off step 1. Beside the
//! points of f cheaters among 2f + 1 new parties they give the MAC keys from one run at f = 3 and from two at f = 2. At
//! f = 1 a run gives one equation. Here f is the bound f' of the new committee.
use crate::driver::{Move, side};
use crate::run::World;
use crate::stored::{Form, block, key, sizes, tag};
use crate::{keyed, layer, to_the_key, true_keys};
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::hash::prf;
use moulin_core::pack::{Vector, read_values};
use moulin_core::secret::Secret;
use moulin_majority::channel::Channel;
use moulin_majority::committee::{KEM_KEY, KEY};
use moulin_majority::extension::Ext;
use moulin_majority::pairs::decapsulate;
use moulin_majority::suite::{D, DQ, PAIR};
use moulin_majority::wire::Cut;

/// The ciphertext from new place i to place j in round 1.
fn ciphertext(run: &Move, i: usize, j: usize) -> Vec<u8> {
    let cut = Cut::message(&run.rounds[0].fields, i, run.rounds[0].inner[i].as_ref().unwrap()).unwrap();
    cut.at(4)[KEM_KEY * (j - usize::from(j > i))..][..KEM_KEY].to_vec()
}

/// The pair keys of the honest new place i: those with cheaters, and the others if the seeds by place are read.
fn pair_keys(run: &Move, i: usize, seeds: Option<&[&[u8]]>) -> Vec<u8> {
    let (group, context) = (&run.task.group, run.task.context());
    let mut keys = vec![0; KEY * group.size()];
    for j in group.news().into_iter().filter(|&j| j != i) {
        let own = &mut keys[KEY * j..KEY * (j + 1)];
        if let Some(c) = run.cheaters.iter().find(|c| c.ch.me == j) {
            own.copy_from_slice(&c.ch.pair_keys[KEY * i..KEY * (i + 1)]);
        } else if let Some(seeds) = seeds {
            let (low, high) = (ciphertext(run, i.min(j), i.max(j)), ciphertext(run, i.max(j), i.min(j)));
            for (from, to) in [(i, j), (j, i)] {
                let secret = decapsulate(seeds[to].try_into().unwrap(), &ciphertext(run, from, to));
                let half =
                    prf(&secret[..], PAIR, &[&group.part(from), &group.part(to), &context, &low, &high]);
                own.iter_mut().zip({ half }.bytes::<KEY>()).for_each(|(x, y)| *x ^= y);
            }
        }
    }
    keys
}

/// The coefficients of the polynomial of least degree through these points.
fn coefficients<F: Scalar, const N: usize>(points: &[(u8, Ext<F, N>)]) -> Vec<Ext<F, N>> {
    let mut out = vec![Ext::ZERO; points.len()];
    for &(x, y) in points {
        let (mut basis, mut below) = (vec![F::ONE], F::ONE);
        for &(other, _) in points.iter().filter(|p| p.0 != x) {
            let root = F::small(other.into());
            basis.push(F::ZERO);
            (1..basis.len()).rev().for_each(|k| basis[k] = basis[k - 1] - root * basis[k]);
            basis[0] = -root * basis[0];
            below = below * (F::small(x.into()) - root);
        }
        out.iter_mut().zip(basis).for_each(|(sum, b)| *sum = *sum + y.scale(b * below.inv()));
    }
    out
}

fn value<F: Scalar, const N: usize>(coefficients: &[Ext<F, N>], x: u8) -> Ext<F, N> {
    coefficients.iter().rev().fold(Ext::ZERO, |sum, &c| sum.scale(F::small(x.into())) + c)
}

/// What one run shows. With V the polynomial that vanishes at the f cheaters, a1 = A + aV and b1 = B + bV for unknown a
/// and b. The terms give ab, and mixed[k] = a B_k + b A_k for k from 1 to f - 1.
struct Shown<F, const N: usize> {
    a: Vec<Ext<F, N>>,
    b: Vec<Ext<F, N>>,
    product: Ext<F, N>,
    mixed: Vec<Ext<F, N>>,
    /// V(0), the coin, and o1 + A(0) and o2 + B(0). The MAC key is near[0] + aV(0), and the sum of blocks near[1] + bV(0).
    v: Ext<F, N>,
    r: Ext<F, N>,
    near: [Ext<F, N>; 2],
}

fn shown<F: Scalar, const N: usize>(run: &Move, seeds: Option<&[&[u8]]>) -> Shown<F, N> {
    let (group, all, f) = (&run.task.group, sizes::<N>()[0], run.cheaters.len());
    let point = |e| {
        Vec::from_iter(run.cheaters.iter().map(|c| (group.point(c.ch.me), Ext::at(&c.dealt()[all..], e))))
    };
    let [a, b, m] = [0, 1, 2].map(|e| coefficients::<F, N>(&point(e)));
    let vanishing = |x: u8| point(0).iter().fold(F::ONE, |v, c| v * F::small(i64::from(x) - i64::from(c.0)));
    let quotient = |&i: &usize| {
        let cut = Cut::message(&run.rounds[3].fields, i, run.rounds[3].inner[i].as_ref().unwrap()).unwrap();
        let term = read_values::<F>(
            &cut.at(2)[side::<F>() * Vector::values(2 * D).len()..][..Vector::of::<F>(N).len()],
        );
        let (mut ch, mut pad) =
            (Channel::new(group.clone(), i, Secret::new(pair_keys(run, i, seeds))), [F::ZERO; N]);
        ch.session = run.session();
        ch.pad("", 0, &group.news(), &mut pad);
        let (x, bare) =
            (group.point(i), (Ext::at(&term, 0) - Ext(pad)).scale(group.weight::<F>(&group.news(), i).inv()));
        (x, (bare - value(&a, x) * value(&b, x) + value(&m, x)).scale(vanishing(x).inv()))
    };
    let h = coefficients(&Vec::from_iter(group.news()[..f + 1].iter().map(quotient)));
    let v = coefficients(&Vec::from_iter((0..f as u8 + 1).map(|x| (x, Ext::<F, N>::of(vanishing(x))))));
    let by = Vec::from_iter(1..f as u8 + 2);
    let near = [run.opened(6, &by, 0) + a[0], run.opened(6, &by, 1) + b[0]];
    let mixed = (0..f).map(|k| h[k] - h[f] * v[k]).collect();
    Shown { a, b, product: h[f], mixed, v: v[0], r: run.opened(5, &by, 0), near }
}

/// The coordinator withholds the reply to the last list, so nobody stores.
fn failed(run: &mut Move) {
    let last = run.until(8, |_| ()).unwrap();
    run.withhold(last);
}

/// The seeds of the honest new parties, by place.
fn seeds<'a>(w: &'a World, run: &Move) -> Vec<&'a [u8]> {
    let honest = 2..run.task.group.size() - run.cheaters.len();
    (0..honest.end).map(|i| if honest.contains(&i) { &w.nodes[i + 1].kem[..] } else { &[] }).collect()
}

/// From f = 3 on, one run holds two linear equations in a and b.
fn from_one<F: Scalar, const N: usize>(run: &Move, seeds: Option<&[&[u8]]>) -> Ext<F, N> {
    let x = shown::<F, N>(run, seeds);
    let a = (x.mixed[1] * x.a[2] - x.mixed[2] * x.a[1]) * (x.b[1] * x.a[2] - x.b[2] * x.a[1]).inv();
    x.near[0] + a * x.v
}

/// At f = 2 a run gives a quadratic equation in the MAC key, and two runs give a linear one.
fn from_two<F: Scalar, const N: usize>(runs: &[Move; 2], seeds: Option<&[&[u8]]>) -> Ext<F, N> {
    let [(p, q), (r, s)] = runs.each_ref().map(|run| {
        let x = shown::<F, N>(run, seeds);
        let (k, c, u) =
            (x.mixed[1] * x.v * x.b[1].inv(), x.product * x.a[1] * x.v * x.v * x.b[1].inv(), x.near[0]);
        (Ext::ZERO - u - u - k, u * u + k * u + c)
    });
    (s - q) * (p - r).inv()
}

/// The MAC keys from a failed run toward 4 of 7 with f = 3, with or without the read of the seeds.
pub fn mac_keys(w: &World, on: &moulin_majority::committee::Shared, read: bool) -> (Ext<Fp, D>, Ext<Fq, DQ>) {
    let mut run = Move::start(w, on, &w.committee(4, 3, 3, 7), 3, 3, 0);
    failed(&mut run);
    let seeds = seeds(w, &run);
    (from_one(&run, read.then_some(&seeds)), from_one(&run, read.then_some(&seeds)))
}

#[test]
fn keys_of_a_failed_committee() {
    for (sealed, read) in [(false, true), (true, true), (false, false), (true, false)] {
        let due = if read { "MAC key mod P yes, mod q yes" } else { "MAC key mod P no, mod q no" };
        let (w, on) = keyed(sealed, 7);
        let found = true_keys(&w, mac_keys(&w, &on, read));
        println!("play: f' = 3, one run, {}, keys read {read}: {found}", layer(sealed));
        assert_eq!(found, due);
        let (w, on) = keyed(sealed, 5);
        let mut runs = [0, 1].map(|draw| Move::start(&w, &on, &w.committee(3, 2, 3, 5), 3, 2, draw));
        runs.iter_mut().for_each(failed);
        let seeds = seeds(&w, &runs[0]);
        let found =
            true_keys(&w, (from_two(&runs, read.then_some(&seeds)), from_two(&runs, read.then_some(&seeds))));
        println!("play: f' = 2, two runs, {}, keys read {read}: {found}", layer(sealed));
        assert_eq!(found, due);
    }
}

/// At f = 1 a run shows the product alone, which is linear in the stored values and their tags.
#[test]
#[ignore = "forty seconds"]
fn keys_of_a_failed_committee_at_f_1() {
    for (read, due) in [(true, "yes"), (false, "no")] {
        let outcome = to_the_key("f' = 1", [2, 1, 3, 1], |w, run| {
            failed(run);
            let x = shown::<Fq, DQ>(run, read.then_some(&seeds(w, run)));
            let mut form = Form::new(x.product * x.v * x.v - x.near[0] * x.near[1]);
            form.on_sum(x.r, tag, |y| y);
            form.on_sum(x.r, block, |y| Ext::ZERO - x.near[0] * y);
            form.on(key(), |y| Ext::ZERO - x.near[1] * y);
            form
        });
        println!("play: keys read {read}, {outcome}");
        assert_eq!(outcome, format!("f' = 1: the equations are solved after 163 runs, forgery {due}"));
    }
}
