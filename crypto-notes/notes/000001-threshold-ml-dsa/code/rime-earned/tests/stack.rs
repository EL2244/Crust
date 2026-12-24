//! The calls run on the stack that the README names. A shorter stack ends the process.
mod common;

use common::Keys;
use common::world::{LEAD, NOW, World, ids};
use harness::Meter;
use harness::seed::Seeds;
use rime_earned::{Answer, Row};

const SEEDS: Seeds = Seeds::Run(1);

/// A thread with this many KiB of stack, unless the named variable gives another number.
fn stack(name: &str, kib: usize) -> std::thread::Builder {
    let kib = std::env::var(name).map_or(kib, |x| x.parse().expect("a number"));
    std::thread::Builder::new().stack_size(kib << 10)
}
/// One round on this thread.
fn round(w: &mut World, r: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let (n, set) = (w.begun, w.last_set());
    let ask =
        |(i, r): (usize, &Vec<u8>)| w.host(i).request(&LEAD, &SEEDS.get("fresh", i, n), NOW + n, r).unwrap();
    ids(set).into_iter().zip(r).map(ask).collect()
}
/// Sessions on this thread, up to a signature.
fn sign(w: &mut World) {
    loop {
        w.begun += 1;
        assert!(w.begun < 16);
        let (s, r) = w.coordinator.begin(w.last_set(), &SEEDS.get("session", 0, w.begun)).unwrap();
        let replies = round(w, &r);
        let (s, r) = s.committed(&w.coordinator, &replies).unwrap();
        let replies = round(w, &r);
        let (s, r) = s.opened(&w.coordinator, &replies).unwrap();
        let replies = round(w, &r);
        let s = s.refined(&w.coordinator, &replies).unwrap();
        let (s, r) = s.reveal(&w.coordinator, b"", b"m").unwrap();
        let replies = round(w, &r);
        let (s, r) = s.revealed(&w.coordinator, &replies).unwrap();
        let replies = round(w, &r);
        if let Some((s, r)) = s.flagged(&w.coordinator, &replies).unwrap().ask(&w.coordinator) {
            let replies = round(w, &r);
            if let Answer::Signed(_) = s.responded(&w.coordinator, &replies).unwrap().1 {
                return;
            }
        }
    }
}

#[test]
fn the_calls_fit_their_stack() {
    // A new thread may get the larger stack of one that has ended, so both threads start before any other ends.
    let (send, receive) = std::sync::mpsc::channel::<Box<World>>();
    let sessions = stack("SESSION_KIB", 1024).spawn(move || receive.iter().for_each(|mut w| sign(&mut w)));
    let keys = stack("KEYS_KIB", 1024).spawn(move || {
        for &row in common::SMALL {
            // This meter runs all parties on the calling thread. Row 205 takes a deal, and row 206 a run.
            let meter = &mut Meter::new(Row::find(row).unwrap().parties()).with_threaded_parties();
            let make = if row == 205 { Keys::make } else { Keys::with_no_dealer };
            let keys = make(meter, row, SEEDS, 1).unwrap();
            let mut w = Box::new(World::new(&keys, &common::files::stored(), SEEDS, 0));
            let (set, gid) = (w.last_set(), w.gid());
            for i in ids(set) {
                let mut host = w.process(i, 0);
                host.approve_set(&gid, set);
                host.approve_message(&gid, b"", b"m");
                w.hosts[i] = Some(host);
            }
            send.send(w).unwrap();
        }
    });
    keys.unwrap().join().unwrap();
    sessions.unwrap().join().unwrap();
}
