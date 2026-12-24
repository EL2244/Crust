//! The counts on which the benchmark rows rest.
mod common;

use common::Keys;
use common::world::{LEAD, World, ids};
use harness::seed::Seeds;
use harness::{Meter, Phase};
use rime_earned::Row;
use std::cell::RefCell;
use std::rc::Rc;

fn world(spare: usize) -> World {
    World::on(201, Seeds::Run(1), spare)
}

/// What a meter has carried to parties: the deliveries of 64 bytes, and the phase of each other message.
#[derive(Default)]
struct Seen {
    expired: u64,
    phases: Vec<Phase>,
}
fn counting(n: usize) -> (Meter, Rc<RefCell<Seen>>) {
    let (mut meter, seen) = (Meter::new(n), Rc::new(RefCell::new(Seen::default())));
    let log = seen.clone();
    meter.tamper(move |hop, b| {
        match (hop.from_party, b.len()) {
            (true, _) => (),
            (false, 64) => log.borrow_mut().expired += 1,
            _ => log.borrow_mut().phases.push(hop.phase),
        }
        Some(b)
    });
    (meter, seen)
}
/// A meter that drops each message, so that a run ends after its first round.
fn cut(n: usize) -> Meter {
    let mut meter = Meter::new(n);
    meter.tamper(|_, _| None);
    meter
}

#[test]
fn each_used_session_expires_through_the_meter_and_no_other_is_counted() {
    let mut w = world(0);
    let (set, mut longer) = (w.last_set(), 0);
    for _ in 0..8 {
        // New processes earn less from one session than a response costs.
        w.crash(set);
        let ((mut meter, seen), begun, used) = (counting(w.hosts.len()), w.begun, w.used);
        let made = w.steady(&mut meter, set, 1, 2).unwrap().made;
        let left = w.begun - begun - (w.used - used);
        assert!(left == 0 || made == 2);
        assert_eq!(seen.borrow().expired, (w.used - used) * ids(set).len() as u64);
        assert!(ids(set).into_iter().all(|i| w.host(i).sessions(&LEAD) as u64 == left));
        longer += u64::from(made == 2 && left == 0);
    }
    assert!(longer > 0, "a further signature used what a late wait left");
}
#[test]
fn the_delivery_of_a_handle_ends_its_session() {
    let mut w = world(2);
    let (set, mut meter) = (w.last_set(), Meter::new(w.hosts.len()));
    w.meet(set);
    w.ready(&mut meter, set).unwrap();
    let (to, session) = (ids(set), w.take(set));
    let handles: Vec<_> = (0..to.len()).map(|place| session.handle(place).unwrap().to_vec()).collect();
    assert!(to.iter().all(|&i| w.host(i).sessions(&LEAD) == 2));
    w.end(&mut meter, &to, &handles);
    assert!(to.iter().all(|&i| w.host(i).sessions(&LEAD) == 1));
}
#[test]
fn a_run_notes_the_stock_before_each_message() {
    let (mut surplus, mut mixed) = (false, false);
    for (spare, seeds) in [(0, 1), (0, 2), (0, 3), (1, 1)].map(|x| (x.0, Seeds::Run(x.1))) {
        let (mut w, mut twin) = (World::on(201, seeds, spare), World::on(201, seeds, spare));
        let (set, n) = (w.last_set(), w.hosts.len());
        let run = w.steady(&mut Meter::new(n), set, 12, 24).unwrap();
        let (mut held, mut past) = (Vec::new(), 0);
        twin.meet(set);
        for a in 0..run.made {
            twin.ready(&mut Meter::new(n), set).unwrap();
            let (now, used) = (twin.in_stock(set) as u64, twin.used);
            twin.counted(&mut Meter::new(n), set, &a.to_le_bytes()).unwrap();
            past += u64::from(twin.used - used > now);
            held.push(now);
        }
        assert_eq!((run.held, run.most, run.past), (held.iter().sum(), *held.iter().max().unwrap(), past));
        surplus |= run.most > held[held.len() - 1];
        mixed |= spare == 1 && 0 < past && past < run.made;
    }
    assert!(surplus && mixed);
}
#[test]
fn a_refill_opens_side_by_side() {
    let mut w = world(0);
    let (set, mut meter) = (w.last_set(), Meter::new(w.hosts.len()));
    for a in 0..6 {
        w.crash(set);
        w.counted(&mut meter, set, &[a]).unwrap();
    }
    let alone = w.begun - w.waits * w.lead().refill() as u64;
    assert!(w.waits > 1 && meter.of(Phase::Online).rounds == 3 * alone + 2 * w.used + w.asks + 3 * w.waits);
}
#[test]
fn a_session_past_the_stock_opens_online_beside_the_one_in_use() {
    let mut w = world(1);
    let (set, mut past) = (w.last_set(), 0);
    for a in 0..8 {
        let ((mut meter, seen), used, asks, waits) = (counting(w.hosts.len()), w.used, w.asks, w.waits);
        w.counted(&mut meter, set, &[a]).unwrap();
        let phases = &seen.borrow().phases;
        assert!(phases.iter().skip_while(|&&x| x == Phase::Offline).all(|&x| x == Phase::Online));
        // A session that fails in two rounds leaves one round to the next.
        let own = 2 * (w.used - used) + w.asks - asks + 3 * (w.waits - waits);
        let alone = meter.of(Phase::Online).rounds - own;
        assert!(alone < w.used - used);
        past += alone;
    }
    assert!(past > 0, "the stock ran out");
}
#[test]
fn the_file_reaches_each_party_on_the_meter() {
    let w = world(0);
    let mut meter = Meter::new(w.hosts.len());
    w.hand_file(&mut meter);
    assert!(meter.of(Phase::Keygen).received.iter().all(|&x| x == 619_072));
}
#[test]
fn the_coordinator_reads_description_and_key_on_the_meter() {
    for number in [201, 203, 205] {
        let n = Row::find(number).unwrap().parties();
        let mut meter = cut(n);
        assert!(Keys::with_no_dealer(&mut meter, number, Seeds::Run(1), 1).is_err());
        assert!(meter.of(Phase::Keygen).coordinator_cpu > 0.0, "row {number}");
        let (keys, mut meter) =
            (Keys::with_no_dealer(&mut Meter::new(n), number, Seeds::Run(1), 1).unwrap(), cut(n));
        World::metered(&mut meter, &keys, &keys.file(1), Seeds::Run(1), 0);
        assert!(meter.of(Phase::Keygen).coordinator_cpu > 0.0, "row {number}");
    }
}
#[test]
fn a_run_that_fails_its_check_is_on_another_meter() {
    let run = |meter: &mut Meter, count| {
        meter.begin(Phase::Keygen);
        if count < 2 { Err("Check".to_string()) } else { Ok(()) }
    };
    let ((), meter, runs) = common::pieces::passing(|| Meter::new(1), run).unwrap();
    assert_eq!((meter.of(Phase::Keygen).begun, runs), (1, 3));
    for number in [201, 203, 205] {
        let n = Row::find(number).unwrap().parties();
        let (keys, meter, runs) = Keys::passing(|| Meter::new(n), number, Seeds::Run(1), 1).unwrap();
        let twin = Keys::with_no_dealer(&mut Meter::new(n), number, Seeds::Run(1), 1).unwrap();
        assert!(keys.group().gid() == twin.group().gid() && meter.of(Phase::Keygen).rounds > 0 && runs == 1);
    }
    // On these seeds the first run fails the short check of row 5.
    let n = Row::find(101).unwrap().parties();
    let (keys, meter, runs) = Keys::passing(|| Meter::new(n), 101, Seeds::Run(3), 1).unwrap();
    let twin = Keys::make(&mut Meter::new(n), 101, Seeds::Run(3), 1).unwrap();
    assert!(keys.group().gid() == twin.group().gid() && meter.of(Phase::Keygen).begun == 1 && runs == 2);
}
#[test]
fn a_store_counts_marks_and_names() {
    let keys = |make: fn(&mut Meter, u8, Seeds, u64) -> Result<Keys, String>, number| {
        make(&mut Meter::new(Row::find(number).unwrap().parties()), number, Seeds::Run(1), 1).unwrap()
    };
    let all = [
        keys(Keys::make, 201),
        keys(Keys::make, 203),
        keys(Keys::make, 205),
        keys(Keys::with_no_dealer, 205),
    ];
    assert_eq!(all.map(|k| k.stored()), [36_522, 49_991, 55_779, 99_485]);
}
#[test]
fn only_counted_rows_bear_the_setting_of_a_real_row() {
    let all = [(1, false), (10, false), (10, true), (203, false)];
    assert_eq!([1, 64 + 10, 96 + 10, 203].map(common::shown), all);
}
