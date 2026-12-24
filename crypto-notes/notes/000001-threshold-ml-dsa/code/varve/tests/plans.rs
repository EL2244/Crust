//! Each number of a plan at its bounds.
mod common;
use common::*;
use varve::{Plan, Setup};

#[test]
fn a_plan_holds_up_to_its_bounds() {
    let world = small(4);
    let holds = |plan| Setup::new(&[0; 32], plan, &world.listings).is_some();
    let (plain, wide) = (Plan::plain(1), Plan::plain(1 << 20));
    type Edit = fn(Plan, usize) -> Plan;
    let cases: [(Plan, Edit, usize, usize); 5] = [
        (plain, |p, views| Plan { views, ..p }, 1, 1 << 20),
        (plain, |p, spare| Plan { spare, ..p }, 0, 960),
        (plain, |p, first| Plan { first, ..p }, 1, 1 << 20),
        (plain, |p, every| Plan { every, ..p }, 1, 1 << 16),
        (wide, |p, count| Plan { count, ..p }, 0, 1 << 14),
    ];
    for (k, (plan, edit, least, most)) in cases.into_iter().enumerate() {
        assert!(holds(edit(plan, least)) && holds(edit(plan, most)) && !holds(edit(plan, most + 1)), "{k}");
        assert!(least == 0 || !holds(edit(plan, 0)), "{k}");
    }
    // The last keyed view has a row of its own.
    let keyed = |views| Plan { views, first: 2, every: 3, count: 2, ..plain };
    assert!(holds(keyed(5)) && !holds(keyed(4)));
}
