//! Bits sent and received for one value, in the mean over all holders, against Table 1 of the proof.
use large_engine::base::{Data, Planes, Ring};
use large_engine::keys::{self, Request, Salt};
use large_engine::points::Terms;
use large_engine::program::{Form, Program, Shape};
use large_engine::relay::Relay;
use large_engine::run::Run;

/// The bits of Deal and of round 2, for count wires of a kind.
fn bits(t: &Terms, groups: bool, kind: usize, count: usize) -> [f64; 2] {
    let (mut p, keys) = (Program::new(t), keys::deal_groups(t, &[6; 64]));
    if groups {
        p.on_groups();
    }
    let ring = if kind == 3 { Ring::Q } else { Ring::Bit };
    let square = |x| Form { products: vec![(x, x)], ..Form::default() };
    let x = p.given(ring, Shape::Lanes, count);
    match kind {
        1 => _ = p.source(ring, Shape::Lanes, count),
        2 => _ = p.lift(Ring::Small, 17, Some(square(x)), count),
        _ => _ = p.keep(square(x)),
    }
    let one = p.part(x, 0, 1);
    p.keep(square(one));
    let plan = p.finish().unwrap();
    let salt = |j: usize| Salt::draw(&keys[j], &[1; 64], &[1; 64]);
    let salts = (0..t.n).map(|j| salt(j).bytes()).collect();
    let request = Request { kid: [1; 64], setup: keys[0].name(), body: vec![], salts };
    let zeros = || if kind == 3 { Data::Q(Planes::new(1, count)) } else { Data::Bit(Planes::new(8, count)) };
    let start =
        |j: usize| Run::start(&keys[j], plan.clone(), &request, salt(j), (vec![zeros()], vec![]), &[2; 32]);
    let (mut runs, first): (Vec<_>, Vec<_>) = (0..t.n).map(|j| start(j).unwrap()).unzip();
    let mut relay = Relay::new(plan.clone(), &request).unwrap();
    let slices = relay.round(&first).unwrap();
    let step = |j: usize| runs[j].step(&keys[j], &slices[j], &[3; 32]).unwrap().unwrap();
    let second: Vec<_> = (0..t.n).map(step).collect();
    let mean = |x: &[Vec<u8>]| 8.0 * x.iter().map(|y| y.len()).sum::<usize>() as f64 / t.n as f64;
    [mean(&first) + mean(&second), mean(&slices) + mean(&relay.round(&second).unwrap())]
}

#[test]
fn values_cost_what_the_proof_prints() {
    let printed = [
        (50, 16, [[0.43, 0.15], [0.19, 0.13], [7.6, 7.4], [5.0, 1.7]]),
        (100, 33, [[0.23, 0.08], [0.10, 0.07], [4.1, 3.9], [2.7, 0.9]]),
    ];
    for (n, f, rows) in printed {
        let t = Terms::most(n, f);
        for (kind, want) in rows.iter().enumerate() {
            let (count, values) = (64 * (n - f), if kind == 3 { t.slots } else { 4 * t.slots });
            let (less, more) = (bits(&t, false, kind, count - 1), bits(&t, false, kind, 2 * count - 1));
            let got = [0, 1].map(|i| (more[i] - less[i]) / (count * values) as f64);
            assert!((0..2).all(|i| (got[i] - want[i]).abs() < 0.006 + 0.03 * want[i]), "{n} {kind} {got:?}");
        }
    }
}

/// The wedge on points, as printed below Table 1.
#[test]
fn a_gate_on_keys_of_three_costs_what_the_proof_prints() {
    for (n, f, want) in [(50, 16, 0.35), (100, 33, 0.19)] {
        let t = Terms::most(n, f);
        let count = 8 * (n - f) * (n - t.degree() - 2);
        let got = (bits(&t, true, 0, 2 * count - 1)[0] - bits(&t, true, 0, count - 1)[0])
            / (4 * t.slots * count) as f64;
        assert!((got - want).abs() < 0.006, "{got}");
    }
}
