//! The run for ct.sh: key generation, stored shares, batches on both circuits, Commit and all steps of signing, in
//! both forms, on slots, on one slot and on coverings, with late approval in two runs, and a false showing. CT_CELL=K
//! runs number K alone. Cells from number 7 on run keys with levers, and with CT_FEATURES=whitened the cells on AES
//! take whitened streams.
#[path = "../tests/common/mod.rs"]
mod common;

use common::{World, keys, listed};
use frazil::Abort;
use frazil::key::Share;
use frazil::profile::{Form, Profile};
use harness::{Meter, seed::Seeds};
use seed_engine::keys::Long;

/// Plays lists up to a Respond, and changes its key.
#[cfg(feature = "levers")]
fn false_respond(w: &mut World, m: &mut Meter) {
    use frazil::{Approval, coordinator::Turn, view};
    let (group, signers) = (w.parties[0].group().clone(), w.signers(0));
    let mut turn = w.coordinator.begin(signers, b"", b"m");
    loop {
        let mut out = match turn.unwrap() {
            Turn::Empty => {
                w.fill(m).unwrap();
                turn = w.coordinator.resume();
                continue;
            }
            Turn::List(out) | Turn::Step(out) => out,
            Turn::Signed(_) => unreachable!(),
        };
        if out[0][0] == view::RESPOND {
            out[0][12] ^= 1;
            assert_eq!(w.parties[0].sign(None, &out[0]), Err(Abort::Test));
            return w.coordinator.abandon();
        }
        let answer =
            |j: usize| w.parties[j].sign(Approval::new(&group, signers, b"", b"m"), &out[j]).unwrap();
        let sent: Vec<_> = (0..out.len()).map(answer).collect();
        turn = w.coordinator.round(&sent);
    }
}

fn main() {
    let only = std::env::var("CT_CELL").ok().map(|k| k.parse::<usize>().expect("a number"));
    let cells = [
        (Form::Three, (3, 4, 1), Long::Aes, false, false),
        (Form::Two, (3, 4, 1), Long::Keccak, true, true),
        (Form::Three, (3, 3, 1), Long::Keccak, true, true),
        (Form::Two, (3, 3, 1), Long::Aes, false, false),
        (Form::Three, (5, 7, 2), Long::Aes, true, false),
        (Form::Three, (5, 9, 3), Long::Aes, true, false),
        (Form::Two, (5, 9, 3), Long::Keccak, true, false),
    ];
    let on = |(form, (t, n, f), long, short, late)| {
        (Profile::row(form, t, n, f).unwrap().with_late_approval(late), long, short)
    };
    #[allow(unused_mut)]
    let mut cells = cells.map(on).to_vec();
    #[cfg(feature = "levers")]
    for (k, short, levers) in
        [(0, false, 31), (3, false, 31), (2, true, 31), (4, false, 27), (2, false, 5), (1, false, 4)]
    {
        cells.push((cells[k].0.with_late_approval(false).with_levers(levers), cells[k].1, short));
    }
    for (p, long, short) in only.map_or(&cells[..], |k| &cells[k..=k]).iter().copied() {
        #[cfg(feature = "whitened")]
        let long = if long == Long::Aes { Long::Whitened } else { long };
        let (mut m, seeds) = (Meter::new(p.n), Seeds::Run(1));
        let set_up = listed(&p, long, seeds);
        let shares = keys::generate(&mut m, &p, &set_up, seeds).unwrap();
        let stored = shares.iter().map(|s| Share::decode(&s.encode()).unwrap()).collect();
        let mut w = World::of(stored, set_up.0, seeds, (0, 0)).small(2);
        w.short = short;
        #[cfg(feature = "levers")]
        if w.coordinator.index_first(true).is_ok() {
            w.sign(&mut m, w.signers(0), b"", b"m").unwrap();
            false_respond(&mut w, &mut m);
            w.discard();
            w.coordinator.index_first(false).unwrap();
        }
        (0..2).for_each(|i| drop(w.sign(&mut m, w.signers(i), b"", b"m").unwrap()));
        // The first byte of the key follows the kind, the short name of the coin and the position.
        let mut owed = w.coordinator.ask().remove(2);
        owed[12] ^= 1;
        assert_eq!(w.parties[2].sign(None, &owed), Err(Abort::Test));
    }
}
