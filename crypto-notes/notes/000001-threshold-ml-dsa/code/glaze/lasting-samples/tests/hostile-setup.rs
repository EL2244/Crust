//! Altered messages in a set-up cause no panic, and a run that still ends leaves tied shares and true keys.
#[allow(dead_code)]
#[path = "common/setup.rs"]
mod common;
use common::{Stop, fit, run};
use glaze_lasting_samples::deal;
use glaze_lasting_samples::params::Form;
use glaze_lasting_samples::setup::{Request, view};
use glaze_lasting_samples::store::Store;
use glaze_lasting_samples::zq::{Zq, lagrange};
use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::meter::Phase;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Plain;

#[global_allocator]
static WATCH: Watch = Watch;

/// The shares of sk lie on a polynomial of degree below 3 with a ternary value at 0, and each key fits its tag.
fn tied(form: Form, stores: &[Box<Store>]) {
    let share = |j: usize| &view(&stores[j]).0[..form.keyed()];
    let weights = [0, 4].map(|x| [0, 1, 2].map(|j| lagrange(&[0, 1, 2], j, x)));
    let at = |x: usize, i: usize| (0..3).fold(Zq::ZERO, |s, j| s + weights[x][j] * share(j)[i]);
    for i in 0..form.keyed() {
        assert!(at(1, i) == share(3)[i] && [-Zq::ONE, Zq::ZERO, Zq::ONE].contains(&at(0, i)));
    }
    fit(form, stores);
}

#[test]
fn each_change_in_a_set_up_is_refused_or_borne() {
    let (form, members, mut crs) = (Form::small(1, 1, [1, 1]), deal::members(3, 4, &[3; 32]), Crs::new());
    let request = Request::new(members[0].key(), 3, 4, form).expect("a request");
    request.expand(&mut crs);
    let play = |meter: &mut Meter, seeds| {
        meter.begin(Phase::Keygen);
        let (stores, name) = run::<Plain>(meter, &crs, &members, &request, seeds, 0)?;
        assert!(stores.iter().all(|s| *s.name() == *stores[0].name()));
        tied(form, &stores);
        Ok::<_, Stop>(name)
    };
    campaign(|| Meter::new(4), play).assert_clean();
}
