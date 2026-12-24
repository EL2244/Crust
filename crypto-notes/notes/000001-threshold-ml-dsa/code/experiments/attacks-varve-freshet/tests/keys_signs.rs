//! Varve keys beside f exposed parties and one relation too many. All parties run session and batch by the calls of the
//! crates. The thief reads the log and the seeds of the exposed parties, and what each play names. The judge seals a
//! message to the key of a view on which nobody has voted.
#[path = "../../../varve/tests/common/mod.rs"]
mod common;
#[path = "shared/memory.rs"]
mod memory;
#[path = "shared/varve.rs"]
mod shared;
#[path = "shared/signs.rs"]
mod signs;

use attacks_varve_freshet::outcome;
use harness::seed::Seeds;
use shared::{Committee, session};
use signs::{Batch, Thief, batch, batch_seed};
use varve::session::process_seed;
use varve::source::Source;
use varve::{Plan, Setup, hash};

type Process = (u16, [u8; 32]);

/// A batch among the first parties, of which the last f are exposed. "more" adds to what the thief knows. The move by
/// values has one equation mod 3,329 for all signs of a place, so it ends near 12 signs.
fn play(
    n: usize,
    active: usize,
    views: usize,
    more: impl FnOnce(&Setup, &Batch, &[Process], &mut Thief),
) -> String {
    let c = Committee::new(n, Seeds::Fixed("signs"));
    let s = c.setup(1, 1, 1, Plan { views, spare: 0, first: 1, every: 1, count: views, timely: true });
    let processes = c.fresh(&c.all()[..active], 0);
    let mut ran = session(&c, &s, &processes, |_| ()).unwrap();
    let made = batch(&c, &s, &mut ran);
    let seed = |(j, fresh): &Process| batch_seed(&s, &process_seed(c.of(*j), *j, fresh, &s.sid), &made.name);
    let mut thief = Thief::new(&s, &made, &processes[active - s.f..].iter().map(seed).collect::<Vec<_>>());
    more(&s, &made, &processes, &mut thief);
    memory::release();

    let verdict = |(signs, [one, many, none]): (Vec<Option<bool>>, [usize; 3])| {
        let read = |&rank: &usize| {
            let key = made.keys.keys[rank].as_ref().unwrap();
            let sealed = key.seal(&s, b"label", &[7; 32], 0, &c.seeds.get("coins", rank, 0)).unwrap();
            let opened = thief.secret(rank, key, &signs).and_then(|y| key.open(&y));
            opened.and_then(|o| o.unseal(b"label", &sealed)) == Some([7; 32])
        };
        let (open, read) = (signs.iter().filter(|x| x.is_none()).count(), (0..views).filter(read).count());
        format!(
            "places with one, more, no solution {one}, {many}, {none}, signs open {open}, read {read} of {views}"
        )
    };
    let values = if active - s.f <= 12 { verdict(thief.by_values()) } else { "not tried".into() };
    format!("N = {n}, {active} dealers; by values: {values}; by zeros: {}", verdict(thief.by_zeros()))
}

/// The thief knows nothing more.
#[test]
fn f_exposed_parties_and_the_outputs() {
    outcome("keys-outputs", &[4, 7, 10, 13, 16, 31].map(|n| play(n, n, 1, |_, _, _, _| ())));
}

/// After all have erased, the thief reads the heap of party 1, and tries each key on the parts of its dealing. The head
/// of shared/memory.rs says how this heap differs from a real one.
#[test]
fn one_read_after_erasure() {
    let read = |n| {
        play(n, n, 2, |_, made, _, thief| {
            let keys = memory::keys(&memory::read(1));
            for &j in &made.active[1..] {
                thief.take(1, j, &keys);
            }
        })
    };
    outcome("keys-freed-copies", &[4, 5, 7, 10, 16, 31].map(read));
}

/// The source of party 1 is known, and its lasting secret is not. The thief forms the coins of its dealing from the
/// fresh bytes, and uses no other draw. With 17 dealers of 25, eight honest parties are left out beside eight exposed
/// ones, which is outside the premise on parties that are left out.
#[test]
fn a_known_source_at_one_dealer() {
    let known = |(n, active)| {
        let mut parts = 0;
        let line = play(n, active, 1, |s, made, processes, thief| {
            let process = Source::new(&hash::process(1, &[0; 64], &processes[0].1, &s.sid), 1, &s.sid);
            parts = thief.draws(&batch_seed(s, &process, &made.name));
        });
        format!("{parts} parts opened, {line}")
    };
    outcome("keys-known-dealer", &[(7, 7), (13, 13), (25, 17), (25, 25)].map(known));
}
