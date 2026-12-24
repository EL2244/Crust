//! Altered messages cause no panic and no false signature. Four campaigns run by default, and six more with the
//! option --include-ignored. The campaign on the five rounds stands in tests/runs.rs.
mod common;

use common::Keys;
use common::world::{Halt, World};
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;
use harness::{Meter, Phase};
use rime_earned::Row;

#[global_allocator]
static WATCH: Watch = Watch;

fn parties(row: u8) -> usize {
    Row::find(row).unwrap().parties()
}
/// Sessions through hosts up to a signature, with no stock, so that most runs meet a wait.
fn sessions(row: u8, lies: bool) {
    let keys = Keys::make(&mut Meter::new(parties(row)), row, Seeds::Run(0), 1).unwrap();
    let file = common::files::stored();
    let run = |meter: &mut Meter, seeds| {
        let mut w = World::new(&keys, &file, seeds, 0);
        w.lies = lies;
        w.sign(meter, w.last_set(), b"c", b"a message")
    };
    campaign(|| Meter::new(parties(row)), run).assert_clean();
}
/// One session under a hostile file. Changed requests are carried on, but not at an ask that meets a wait.
fn under(row: u8, file: usize) {
    let keys = Keys::make(&mut Meter::new(parties(row)), row, Seeds::Run(0), 1).unwrap();
    let file = rime_earned::units::file::named(&common::files::stored()).remove(file).1;
    let run = |meter: &mut Meter, seeds| {
        let mut w = World::new(&keys, &file, seeds, 0);
        let (set, gid) = (w.last_set(), w.gid());
        w.lies = true;
        w.meet(set);
        common::world::ids(set).into_iter().for_each(|i| w.host(i).approve_message(&gid, b"c", b"a message"));
        w.open(meter, set, Phase::Offline)?;
        let sig = w.finish(meter, set, b"c", b"a message")?;
        let key = w.coordinator.group().public_key();
        sig.iter().for_each(|x| harness::stock::assert_verifies(key, b"c", b"a message", x));
        Ok::<_, Halt>(())
    };
    campaign(|| Meter::new(parties(row)), run).assert_clean();
}
fn runs(row: u8) {
    let file = common::files::stored();
    let run = |meter: &mut Meter, seeds| {
        let keys = Keys::make(meter, row, seeds, 1)?;
        let mut w = World::new(&keys, &file, seeds, 0);
        w.sign(&mut Meter::new(parties(row)), w.last_set(), b"", b"a message").map_err(|e| format!("{e:?}"))
    };
    campaign(|| Meter::new(parties(row)), run).assert_clean();
}

#[test]
#[ignore = "a further campaign"]
fn in_a_long_run_each_change_in_a_session_of_a_fixed_set_is_refused_or_borne() {
    sessions(201, false);
}
#[test]
fn in_a_long_run_each_change_that_a_coordinator_carries_on_to_a_fixed_set_is_refused_or_borne() {
    sessions(202, true);
}
#[test]
#[ignore = "a further campaign"]
fn in_a_long_run_each_change_under_a_hostile_file_is_refused_or_borne() {
    under(202, 3);
}
#[test]
#[ignore = "a further campaign"]
fn in_a_long_run_each_change_in_key_generation_of_a_fixed_set_is_refused_or_borne() {
    runs(202);
}
#[test]
#[ignore = "a further campaign"]
fn in_a_long_run_each_change_in_a_session_on_pieces_is_refused_or_borne() {
    sessions(203, false);
}
#[test]
#[ignore = "a further campaign"]
fn in_a_long_run_each_change_that_a_coordinator_carries_on_to_holders_of_pieces_is_refused_or_borne() {
    sessions(204, true);
}
#[test]
fn in_a_long_run_each_change_in_key_generation_on_pieces_is_refused_or_borne() {
    runs(203);
}
#[test]
#[ignore = "a further campaign"]
fn in_a_long_run_each_change_in_key_generation_with_no_check_is_refused_or_borne() {
    runs(204);
}
#[test]
fn in_a_long_run_each_change_that_a_coordinator_carries_on_to_groups_is_refused_or_borne() {
    sessions(205, true);
}
#[test]
fn in_a_long_run_each_change_in_a_deal_is_refused_or_borne() {
    runs(205);
}
