//! One session and one Check for the check of secrets: CT_EXAMPLE=ct-session bash code/ct.sh glaze-lasting.
#[allow(dead_code)]
#[path = "../tests/common/session.rs"]
mod common;
use glaze_lasting::params::Form;

fn main() {
    let mut w = common::World::on(Form::small(2, 3), 3, 4, ct::secret([1; 32]), ct::secret([2; 32]));
    let plan = common::plan(256, 1, 3);
    let mut x = common::run(&mut w, &[0, 1, 3], &plan, 0, 6, &mut common::Honest).expect("a session");
    let mut claims = x.claims(4);
    claims.iter_mut().for_each(|c| c.value = ct::open(c.value));
    assert!(x.check(&mut w, 0, &|_| claims.clone(), &mut |_| ()).iter().all(Result::is_ok));
    println!("a session and a Check ran");
}
