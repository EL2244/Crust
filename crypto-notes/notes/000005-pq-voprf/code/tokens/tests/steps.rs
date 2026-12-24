//! Single steps of the token client, at the bounds of its rules.
use sylvanite_core::error::ApiError;
use sylvanite_core::params::{DIGEST_BYTES, REF_LEN};
use sylvanite_core::scheme::Plain;
use sylvanite_tokens::accept::{Cell, Config};
use sylvanite_tokens::auth::{Offer, write_offer};
use sylvanite_tokens::desk::{self, Clerk, Heard, Io};
use sylvanite_tokens::directory::{Directory, Entry};
use sylvanite_tokens::engine::{self, Client, Engine};
use sylvanite_tokens::error::TokenError::{self as Error, Empty, Malformed, Network, Store};
use sylvanite_tokens::machine::*;
use sylvanite_tokens::message::{Challenge, Token};
use sylvanite_tokens::record::{Held, Wallet, write_times, write_wallet};
use sylvanite_tokens::{host, json::write_directory, kind::kind, lists::dated};

/// The period is odd so that periods start at both odd and even times.
const PERIOD: u64 = 86401;

fn config() -> Config {
    Config {
        kind: kind(0x5303).unwrap(),
        issuer: b"i".to_vec(),
        base: b"https://i".to_vec(),
        request_url: vec![],
        key_base: vec![],
        origins: None,
        cells: vec![Cell { info: vec![], extensions: vec![] }],
        batch: 1,
        window: 100,
        period: PERIOD,
        failures: 8,
        sealed: false,
    }
}

fn key() -> Entry {
    Entry { kind: 0x5303, key: vec![3; REF_LEN], not_before: 0, not_after: 100 }
}

fn plan(now: u64) -> Plan {
    Plan { op: REFILL, now, cell: 0, till: 0, key: Some(key()), url: vec![], digest: [0; 32], extensions: vec![] }
}

fn held() -> Held {
    Held {
        token: Token { kind: 0x5303, nonce: [1; 32], digest: [0; 32], key_id: [2; 32], auth: [3; DIGEST_BYTES] },
        extensions: vec![],
        ends: 9,
    }
}

fn next(at: At, ev: Event) -> Action {
    step(&config(), &mut memory(), at, ev).1
}

fn failure(a: Action) -> Option<Error> {
    if let Action::Fail(e) = a { Some(e) } else { None }
}

fn zeros(n: usize) -> Event {
    Event::Bytes(vec![0; n])
}

fn offer() -> Vec<u8> {
    let challenge = Challenge { kind: 0x5303, issuer: b"i".to_vec(), context: vec![], origin_info: vec![] };
    write_offer(&Offer { challenge, token_key: None, max_age: None, extensions: vec![] })
}

#[test]
fn starts_and_ends() {
    for (now, till) in [(PERIOD - 1, 2 * PERIOD), (PERIOD, 3 * PERIOD), (2 * PERIOD - 1, 3 * PERIOD), (2 * PERIOD, 4 * PERIOD)] {
        let begin = |op, field: &[u8]| start(&config(), &mut memory(), op, field, b"o", now).0;
        assert!(matches!(begin(REFILL, &[0]), At::DueRead(p) if (p.op, p.now, p.till) == (REFILL, now, till)));
        assert!(matches!(begin(SHOW, &offer()), At::TakeRead(p) if (p.op, p.now, p.till) == (SHOW, now, till)));
    }
    for (op, field) in [(2, &[0][..]), (REFILL, &[0, 0]), (REFILL, &[1]), (REFILL, &[])] {
        assert_eq!(failure(start(&config(), &mut memory(), op, field, b"o", 0).1), Some(Malformed));
    }
    assert!(matches!(step(&config(), &mut memory(), At::TakeSwap(held()), Event::Flag(true)), (At::Idle, Action::Header(_))));
    assert!(matches!(step(&config(), &mut memory(), At::DueRead(plan(5)), Event::Bytes(write_times(&[1]))), (At::Idle, Action::Count(0))));
}

#[test]
fn a_list_serves_for_a_window() {
    let list = |date, now, e| {
        next(
            At::List(plan(now), vec![], vec![]),
            Event::Bytes(dated(date, &write_directory(&Directory { uri: b"/r".to_vec(), keys: vec![e] }))),
        )
    };
    for date in [10, 11] {
        assert_eq!((failure(list(date, date + 100, key())), failure(list(date, date + 101, key()))), (None, Some(Error::Directory)));
    }
    assert_eq!(failure(list(0, 0, Entry { not_before: 1, ..key() })), Some(Error::Directory));
}

#[test]
fn longest_results() {
    let k = config().kind;
    let states: [(fn() -> At, usize, Option<Error>); 6] = [
        (|| At::TakeRead(plan(0)), 1 << 24, Some(Store)),
        (|| At::DueRead(plan(0)), 1 << 24, Some(Store)),
        (|| At::ForgetRead, 1 << 24, None),
        (|| At::KeyRead(plan(0), key()), 1 << 24, None),
        (|| At::KeyGet(plan(0), key(), vec![]), k.max_public_key, None),
        (|| At::Blind(plan(0), key(), vec![], vec![]), k.max_request, None),
    ];
    for (at, most, verdict) in states {
        assert_eq!((failure(next(at(), zeros(most))), failure(next(at(), zeros(most + 1)))), (verdict, Some(Malformed)));
    }
    let take = |version| failure(next(At::TakeRead(plan(0)), Event::Bytes(write_wallet(&Wallet { version, held: vec![] }))));
    assert_eq!((take(u64::MAX - 1), take(u64::MAX)), (Some(Empty), Some(Store)));
}

#[test]
fn stored_keys() {
    assert!(matches!(next(At::KeyRead(plan(0), key()), zeros(DIGEST_BYTES - 1)), Action::Get(..)));
    assert!(matches!(next(At::KeyRead(plan(0), key()), zeros(DIGEST_BYTES)), Action::Validate(..)));
    assert!(matches!(next(At::KeyCheck(plan(0), key(), vec![0; DIGEST_BYTES - 1]), Event::Flag(true)), Action::Get(..)));
    assert!(matches!(next(At::KeyCheck(plan(0), key(), vec![0; DIGEST_BYTES]), Event::Flag(true)), Action::Load(..)));
    // The key held is forgotten before another is loaded.
    let mut m = Memory { shown: false, loaded: vec![4; REF_LEN] };
    assert!(matches!(step(&config(), &mut m, At::DueSwap(plan(0)), Event::Flag(true)).1, Action::Read(KEY)) && m.loaded.is_empty());
}

#[test]
fn failed_sessions() {
    for now in [100_000, 100_001] {
        let a = next(At::BeginRead(plan(now), key(), 0), Event::Bytes(write_times(&[now - 86400, now - 86399, now + 3600, now + 3601])));
        assert!(matches!(a, Action::Swap(FAILURES, _, new) if new == write_times(&[now - 86399, now + 3600, now, now])));
    }
    let again = |tries| failure(next(At::BeginSwap(plan(0), key(), tries), Event::Flag(false)));
    assert_eq!((again(7), again(8)), (None, Some(Store)));
}

#[test]
fn responses_are_finalized_in_order() {
    let at = At::Finalize(plan(0), key(), vec![[0; 32]; 3], vec![], vec![vec![0], vec![1], vec![2]], 1);
    assert!(matches!(next(at, Event::Outputs(vec![[0; DIGEST_BYTES]])), Action::Finalize(r) if r == [2]));
}

fn client(at: At, began: u64) -> Client<(), u8> {
    let engine = Engine { code: 3, secret: [0; 32], key: None, states: vec![1, 2], next: 1, drawn: true, error: ApiError::Fault };
    Client { config: config(), memory: memory(), at, began, engine }
}

#[test]
fn states_end_with_the_operation() {
    for (at, ev, left) in [
        (At::TakeSwap(held()), Event::Flag(true), (0, 0)),
        (At::ForgetSwap, Event::Flag(true), (0, 0)),
        (At::ForgetSwap, Event::Flag(false), (0, 0)),
        (At::ForgetRead, zeros(0), (2, 1)),
    ] {
        let mut c = client(at, 0);
        engine::resume(&mut c, ev, 0);
        assert_eq!((c.engine.states.len(), c.engine.next), left);
    }
    let mut c = client(At::Idle, 0);
    engine::begin(&mut c, FORGET, &[], &[], 7);
    assert_eq!((c.engine.states.len(), c.engine.next, c.engine.drawn, c.began), (0, 0, false, 7));
}

#[test]
fn nothing_is_sent_after_the_clock_has_moved_far() {
    let post = |now| failure(engine::resume(&mut client(At::Blind(plan(0), key(), vec![], vec![]), 9000), zeros(1), now));
    assert_eq!([5000, 5999, 6000, 9000, 12000, 12001].map(post), [Some(Network), Some(Network), None, None, None, Some(Network)]);
}

#[test]
fn errors_of_the_oprf_are_kept() {
    let mut odd = config();
    odd.kind.response += 1;
    let mut c = engine::new::<Plain>(odd, [0; 32]).ok().unwrap();
    assert_eq!(c.config.kind.response, config().kind.response);
    engine::perform::<Plain>(&mut c.engine, Action::Blind(vec![], vec![]), vec![]);
    assert_eq!(c.engine.error, ApiError::InvalidKey);
    engine::inner::<Plain>(&mut c, Action::Random(1), None, 0);
    assert_eq!(c.engine.error, ApiError::Rng);
}

fn clerk(op: u8, stage: u8, began: u64) -> Clerk {
    Clerk { op, started: false, shelf: 0, began, last: u64::MAX, stage, holds: false, lease: vec![], version: 0 }
}

fn goes_on(k: &mut Clerk, ev: Event, now: u64) -> bool {
    !matches!(desk::heard(&config(), k, ev, now), Heard::Quit | Heard::Give(Event::Failed(_)))
}

#[test]
fn times_of_refills() {
    let roomy = |period| desk::roomy(&Config { period, ..config() });
    assert_eq!([86399, 86400, 1 << 32, (1 << 32) + 1].map(roomy), [false, true, true, false]);
    for start in [0, PERIOD] {
        let (due, opens) = (|t| desk::due(&config(), start + t), |t, d| desk::opens(&config(), start + t, start + t + d));
        assert_eq!([3599, 3600, PERIOD - 7201, PERIOD - 7200].map(due), [false, true, true, false]);
        assert_eq!([opens(3599, 0), opens(3600, 3600), opens(3600, 3601)], [false, true, false]);
        assert_eq!([opens(PERIOD - 10801, 0), opens(PERIOD - 10800, 0)], [true, false]);
    }
    for (now, shelf) in [(PERIOD - 1, 0), (PERIOD, 1), (2 * PERIOD - 1, 1), (2 * PERIOD, 2)] {
        let mut k = clerk(SHOW, desk::IDLE, 0);
        assert!(desk::admit(&config(), &mut k, &[], now) && k.shelf == shelf);
    }
}

#[test]
fn dates_of_bundled_lists() {
    for (began, end) in [(PERIOD - 1, PERIOD), (PERIOD, 2 * PERIOD), (2 * PERIOD - 1, 2 * PERIOD), (2 * PERIOD, 3 * PERIOD)] {
        let timely = |date| goes_on(&mut clerk(REFILL, desk::LIST, began), Event::Bytes(dated(date, b"")), began);
        assert_eq!([end - 7301, end - 7300, end + 86400, end + 86401].map(timely), [false, true, true, false]);
    }
}

#[test]
fn leases_bars_and_deadlines() {
    let free = |lease: Vec<u8>, now| goes_on(&mut clerk(REFILL, desk::PEEK, 0), Event::Bytes(lease), now);
    let lease = |version: u64, until: u64| [version.to_be_bytes(), until.to_be_bytes()].concat();
    assert!(free(vec![], 1) && free(lease(u64::MAX - 2, 0), 1) && !free(lease(u64::MAX - 1, 0), 1));
    assert!([10, 11].iter().all(|&until| !free(lease(0, until), until) && free(lease(0, until), until + 1)));
    assert!(!goes_on(&mut clerk(REFILL, desk::BARRED, 0), Event::Failed(Network), 0));
    let mut k = Clerk { last: 5, ..clerk(SHOW, desk::PASS, 0) };
    assert!(goes_on(&mut k, zeros(0), 5) && k.stage == desk::PASS);
    assert!(!goes_on(&mut k, zeros(0), 6) && k.stage == desk::IDLE);
    let mut d = desk::open::<Plain>(config(), [0; 32], SHOW, vec![]).ok().unwrap();
    assert!(matches!(desk::resume::<Plain>(&mut d, zeros(0), 0), Io::Fail(Store)));
}

#[test]
fn names_of_records_cover_every_cell() {
    let name = |cells: [(&[u8], &[u8]); 2]| {
        let cells = cells.iter().map(|c| Cell { info: c.0.to_vec(), extensions: c.1.to_vec() }).collect();
        desk::name(&Config { cells, ..config() }, WALLET, 0)
    };
    let mut names = vec![name([(b"a", b"b"), (b"c", b"d")]), name([(b"x", b"b"), (b"c", b"d")]), name([(b"a", b"x"), (b"c", b"d")])];
    names.extend([name([(b"a", b"b"), (b"x", b"d")]), name([(b"a", b"b"), (b"c", b"x")]), name([(b"ab", b""), (b"c", b"d")])]);
    assert!(names[1..].iter().all(|n| *n != names[0]));
    let records: std::collections::BTreeSet<_> =
        [DONE, KEY, WALLET, FAILURES, desk::LEASE, desk::BAR].map(|r| desk::name(&config(), r, 0)).into();
    assert_eq!(records.len(), 6);
}

#[test]
fn no_token_after_a_redirect() {
    assert!(host::answers(401, false, b"https", b"o") && !host::answers(401, true, b"https", b"o"));
}
