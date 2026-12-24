//! Restarts, processes side by side, and the stamp in the token.
mod common;

use common::steps::*;
use common::world::{Halt, World, ids};
use harness::seed::Seeds;
use harness::{Meter, Silence};
use rime_earned::{Abort, Process, plays};

/// The digest cm and the nonce of the first Commit after skip others, on fixed bytes.
fn drawn(d: &Desk, mut p: Process, skip: usize, fresh: u8) -> ([u8; 64], Vec<i32>) {
    let r = d.c.begin(d.set, &[1; 32]).unwrap().1.remove(0);
    (0..skip).for_each(|_| drop(p.commit(&OTHER, &[9; 48], &r).unwrap()));
    let s = p.commit(&LEAD, &[fresh; 48], &r).unwrap().0;
    (*s.handle(), plays::nonce(&s, 0))
}
#[test]
fn equal_fresh_bytes_give_other_nonces_under_another_count_date_machine_or_process() {
    for at in ALL {
        let d = &Desk::sized(at, 0, 1, (2, 1, 16));
        let (i, next) = (ids(d.set)[0], ids(d.set)[1]);
        let base = drawn(d, d.process(i, 1, 1, DATE), 0, 1);
        // The limit of the guard: equal bytes, count, date and names repeat the nonce.
        assert_eq!(drawn(d, d.process(i, 1, 1, DATE), 0, 1), base);
        let others = [
            drawn(d, d.process(i, 1, 1, DATE), 0, 2),
            drawn(d, d.process(i, 1, 1, DATE), 1, 1),
            drawn(d, d.process(i, 1, 1, DATE), 2, 1),
            drawn(d, d.process(i, 1, 1, DATE + 1), 0, 1),
            drawn(d, d.process(i, 1, 1, DATE + (1 << 40)), 0, 1),
            drawn(d, d.process(i, 2, 1, DATE), 0, 1),
            drawn(d, d.process(i, 1, 2, DATE), 0, 1),
            drawn(d, d.process(next, 1, 1, DATE), 0, 1),
        ];
        let mut all: Vec<_> = others.iter().chain([&base]).collect();
        all.sort();
        assert!(all.windows(2).all(|x| x[0].0 != x[1].0));
        assert!(others.iter().all(|x| x.1 != base.1));
    }
}

#[test]
fn the_count_runs_over_all_keys_and_the_date_is_that_of_the_key() {
    let size = (1, 1, 16);
    let (a, b) = (&Desk::sized(ALL[0], 0, 2, size), &Desk::sized(ALL[0], 1, 2, size));
    let both = |date: u64| {
        let mut p = b.process(0, 1, 1, date);
        assert!(p.take_up(a.signer(0), DATE));
        p
    };
    assert_eq!(drawn(a, both(DATE + 5), 0, 1), drawn(a, a.process(0, 1, 1, DATE), 0, 1));
    let mut p = both(DATE);
    let r = b.c.begin(b.set, &[1; 32]).unwrap().1.remove(0);
    p.commit(&LEAD, &[1; 48], &r).unwrap();
    assert_eq!(drawn(a, p, 0, 1), drawn(a, a.process(0, 1, 1, DATE), 1, 1));
    // A refused Commit does not count, and the attempts of one session have nonces of their own.
    let mut p = a.process(0, 1, 1, DATE);
    assert!(
        p.commit(&LEAD, &[1; 48], &r).is_err()
            && p.commit(&STRANGER, &[1; 48], &with(&r, 1, &a.gid())).is_err()
    );
    assert_eq!(drawn(a, p, 0, 1), drawn(a, a.process(0, 1, 1, DATE), 0, 1));
    let d = &mut Desk::new(ALL[0], 2);
    let s = commits(d).0.remove(0);
    assert!(plays::nonce(&s, 0) != plays::nonce(&s, 1) && plays::nonce(&s, 1) != plays::nonce(&s, 2));
}

#[test]
fn a_restart_loses_states_and_credit_and_the_store_signs_again() {
    for at in ALL {
        let mut w = World::new(&keys(at.0, 0), &common::files::stored(), Seeds::Run(3), 2);
        let (set, mut meter, gid) = (at.1, Meter::new(w.hosts.len()), w.gid());
        let one = ids(set)[1];
        w.sign(&mut meter, set, b"", b"a").unwrap();
        // The coordinator does not see the restart, and its spare sessions meet no state.
        w.fill(&mut meter, set).unwrap();
        w.hosts[one] = None;
        w.meet(set);
        assert_eq!(w.host(one).process().credit(&gid, &LEAD), 0);
        let lost = w.sign(&mut meter, set, b"", b"b");
        assert_eq!(lost, Err(Halt::Party(one, Silence::Aborted(Abort::Refused))));
        w.crash(1 << one);
        w.sign(&mut meter, set, b"", b"b").unwrap();
        w.crash(set);
        w.sign(&mut meter, set, b"", b"c").unwrap();
    }
}

#[test]
fn processes_side_by_side_sign_each_on_its_own_credit() {
    for at in ALL {
        let (keys, file) = (keys(at.0, 0), common::files::stored());
        let (mut a, mut b) =
            (World::new(&keys, &file, Seeds::Run(4), 2), World::new(&keys, &file, Seeds::Run(5), 0));
        b.started = 100;
        let (set, mut meter, gid, i) = (at.1, Meter::new(a.hosts.len()), a.gid(), ids(at.1)[0]);
        for count in 0..3u8 {
            a.sign(&mut meter, set, b"", &[count]).unwrap();
            let credit = a.host(i).process().credit(&gid, &LEAD);
            b.sign(&mut meter, set, b"", &[count]).unwrap();
            assert_eq!(a.host(i).process().credit(&gid, &LEAD), credit);
        }
        for w in [&a, &b] {
            assert!(4 * w.asks <= 3 * w.begun);
        }
    }
}
