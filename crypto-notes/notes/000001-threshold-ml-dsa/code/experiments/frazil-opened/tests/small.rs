//! Small groups in both forms, each beside a twin with a planted fault.
use frazil::profile::{Form, Profile};
use frazil_opened::{clear::Model, play::play, report::EXACT, tally::Tally};

fn run(form: Form, (t, n, f): (usize, usize, usize), nats: f64) -> (Model, Tally) {
    let p = Profile::row(form, t, n, f).unwrap();
    (Model::new(&p), play(&p, 7, 2, nats, &mut |_| {}))
}

fn missed(t: &Tally) -> Vec<&'static str> {
    EXACT.into_iter().filter(|x| t.of(x).count() == 0 || t.of(x).ones() != t.of(x).count()).collect()
}

#[test]
fn opened_values_meet_the_model() {
    for form in [Form::Three, Form::Two] {
        for cell in [(3, 4, 1), (5, 5, 2), (5, 7, 2)] {
            let (model, t) = run(form, cell, 0.0);
            let deviation = t.of("number-model").mean().sqrt();
            assert!(missed(&t).is_empty(), "{:?}", missed(&t));
            assert!(t.of("number").largest() < 6.0 * deviation && t.of("known").largest() < model.margin);
            assert!(t.of("number-turned").mean() > 100.0 * deviation);
            for (name, variance) in [("noise-1", model.noise[0]), ("noise-2", model.noise[1])] {
                assert!(
                    t.of(name).z_squares(variance).abs() < 4.0 && t.of(name).z_squares(1.1 * variance) < -4.0
                );
            }
        }
    }
}

#[test]
fn a_false_gamma_signs_and_shows_in_the_numbers() {
    for form in [Form::Three, Form::Two] {
        let (model, t) = run(form, (5, 7, 2), 0.06);
        assert_eq!(missed(&t), ["key-gamma"]);
        assert!(t.of("number").variance().sqrt() > 0.03 && t.of("known").largest() > model.margin);
    }
}

#[test]
fn sums_add_up() {
    let (mut one, mut two) = (Tally::default(), Tally::default());
    [0.5, -1e-11, 3.0].iter().for_each(|x| one.add("x", *x));
    two.read(&(one.lines() + "a line of the report\n" + &one.lines()));
    let [n, sum, squares, low, high] = one.of("x").0;
    assert_eq!(two.of("x").0, [2.0 * n, 2.0 * sum, 2.0 * squares, low, high]);
}
