//! Every lie is refused by its check, and passes without it.
use prime_device::lies::*;
use prime_ledger::check::Refusal;

#[test]
fn each_check_stops_its_lie() {
    let scenes = [Scene::new(false), Scene::new(true)];
    for lie in lies() {
        let (with, without) = run(&lie, &scenes[lie.folded as usize]);
        match lie.rule {
            "" => assert!(with.unwrap().starts_with("not mined"), "{}", lie.what),
            rule => assert!(with == Err(Refusal(rule)) && without.is_ok(), "{}", lie.what),
        }
    }
}
