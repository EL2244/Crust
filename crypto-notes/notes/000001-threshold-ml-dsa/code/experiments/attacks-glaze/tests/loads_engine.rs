//! The start of the engine beside the plays on dealt coins in tests/loads_groups.rs, loads_keys.rs and loads_shares.rs.
use attacks_glaze::loads::stored;
use attacks_glaze::loads_many::Eight;
use attacks_glaze::plain::load;
use glaze::session::{Group, Key};
use glaze_engine::{Pool, Request};
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Lattice;
use std::sync::Arc;

/// Whether party 0 starts, with its key and on its own group, on the task that a coordinator forms from another group.
fn starts(crs: &Crs, key: &Key, own: &Group, named: &Group, set: &[usize], bytes: u8) -> bool {
    let task = Pool::<Lattice>::coordinator(&Request::new(named, set, 1)).expect("a task").1;
    Pool::<Lattice>::party(crs, key, &Request::new(own, set, 1), &task, &[bytes; 64]).is_ok()
}

#[test]
fn the_start_of_the_engine() {
    let e = Eight::new("attacks-glaze/loads-test");
    let (truth, key, set, mut crs) = (&e.w.group, e.honest(), &e.w.set, Crs::new());
    Request::new(truth, set, 1).expand(&mut crs).expect("a request");
    let words = |x| if x { "starts" } else { "refuses" };
    stored("the engine on true values", words(starts(&crs, key, truth, truth, set, 0)));
    // The task names far, which a coordinator finds by trying each flipped bit of level and then of window. A bit of the
    // level gives the far of the next bit of the window. Cheaters skip their own test, so far is all that they need.
    let flip = |g: &mut Group, x: u8| {
        let d = g.parts().derived;
        if x < 48 { d.level ^= 1 << x } else { d.window ^= 1 << (x - 48) }
    };
    for (name, fault) in [("bit 40 of the level", 40), ("bit 44 of the window", 92)] {
        let (bent, mut guess) =
            (e.by_hand(*truth.row(), &|g| flip(g, fault)), e.by_hand(*truth.row(), &|_| {}));
        let guess = Arc::get_mut(&mut guess).expect("one owner");
        let first = words(starts(&crs, key, &bent, truth, set, 255));
        let found = (0..96).find(|&x| {
            flip(guess, x);
            let passes = starts(&crs, key, &bent, guess, set, x);
            flip(guess, x);
            passes
        });
        let bit = found.expect("a task fits");
        stored(
            &format!("{name}, the engine"),
            &format!("{first} the task of the row, and starts on the far of bit {bit} of the level"),
        );
    }
    let (mut zero, mut other) = (load(truth, key), load(truth, key));
    zero.pairs[1..].fill([0; 32]);
    other.set[7] = 8;
    stored("zero pair keys, the engine", words(starts(&crs, &zero, truth, truth, set, 1)));
    stored("key of another set, the engine", words(starts(&crs, &other, truth, truth, set, 2)));
}
