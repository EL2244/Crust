//! Issuer, network and origins try to tell clients apart by how they answer a challenge.
//! The machine and the publisher's check are the real ones; the OPRF and the MAC are stand-ins.
use sylvanite_core::params::DIGEST_BYTES;
use sylvanite_tokens::lists::dated;
use sylvanite_tokens::accept::{Cell, Config, config_ok};
use sylvanite_tokens::auth::{Offer, write_offer};
use sylvanite_tokens::directory::{Directory, Entry};
use std::collections::BTreeMap;
use sylvanite_tokens::desk::{name as record, shelf};
use sylvanite_tokens::json::write_directory;
use sylvanite_tokens::kind::{kind, response_media};
use sylvanite_tokens::error::Error;
use sylvanite_tokens::machine::*;
use sylvanite_tokens::message::Challenge;
use sylvanite_tokens::mirror;
use sylvanite_tokens::record::{MAX_HELD, read_wallet, write_wallet};

const H: u64 = 3600;
const D: u64 = 86400;
const W: u64 = 7 * D;
const T0: u64 = 20000 * D;
const B: u16 = 0x5305;
type Copy = Option<Vec<u8>>;

fn config() -> Config {
    let c = Config {
        kind: kind(B).unwrap(),
        issuer: b"i.example".to_vec(),
        base: b"https://i.example".to_vec(),
        request_url: vec![],
        key_base: vec![],
        origins: None,
        cells: vec![Cell { info: "o.example".into(), extensions: vec![] }],
        batch: 1,
        window: W,
        period: D,
        failures: 8,
        sealed: true,
    };
    assert!(config_ok(&c));
    c
}

fn entry(ty: u16, id: u32, from: u64, to: u64) -> Entry {
    let mut key = vec![0; kind(ty).unwrap().key_len];
    (key[0], key[5]) = (ty as u8 % 16, (ty >> 4) as u8);
    key[1..5].copy_from_slice(&id.to_be_bytes());
    Entry { kind: ty, key, not_before: from, not_after: to }
}

fn dir(uri: &str, mut keys: Vec<Entry>) -> Directory {
    keys.sort_by(|a, b| b.not_before.cmp(&a.not_before));
    Directory { uri: uri.into(), keys }
}

/// Keys that start every 60 days and last 90, listed from 40 days ahead.
fn real(t: u64) -> Vec<Entry> {
    let all = (0..14).map(|i| entry(B, 1 + i, T0 - 10 * D + 60 * i as u64 * D, T0 + 80 * D + 60 * i as u64 * D));
    all.filter(|e| e.not_after > t && e.not_before < t + 40 * D).collect()
}

struct Honest(mirror::Mirror);

impl Honest {
    fn new() -> Self {
        Honest(mirror::first(dir("/r", real(T0)), T0, W).unwrap())
    }

    fn next(&mut self, uri: &str, more: Vec<Entry>, now: u64) {
        self.0 = mirror::next(&self.0, dir(uri, [real(now), more].concat()), now, W).unwrap();
    }

    fn copy(&self) -> Copy {
        Some(write_directory(&self.0.served))
    }
}

/// The records, by the names of desk.rs.
struct Client(BTreeMap<Vec<u8>, Vec<u8>>);

impl Client {
    fn at(&mut self, c: &Config, r: u8, op: u8, now: u64) -> &mut Vec<u8> {
        self.0.entry(record(c, r, shelf(c, op, now))).or_default()
    }

    /// All that the operation does on a new object, without contents.
    fn run(&mut self, c: &Config, op: u8, key: Option<Vec<u8>>, now: u64, copies: &[Copy]) -> String {
        let challenge = Challenge { kind: B, issuer: c.issuer.clone(), context: vec![], origin_info: "o.example".into() };
        let field = write_offer(&Offer { challenge, token_key: key, max_age: None, extensions: vec![] });
        let (mut m, field) = (memory(), if op == REFILL { vec![0] } else { field });
        let (mut at, mut a) = start(c, &mut m, op, &field, b"o.example", now);
        let mut seen = String::new();
        loop {
            let (name, ev) = match &a {
                Action::Read(r) => (format!("read{r}"), Event::Bytes(self.at(c, *r, op, now).clone())),
                Action::Swap(r, _, new) => {
                    *self.at(c, *r, op, now) = new.clone();
                    (format!("swap{r}"), Event::Flag(true))
                }
                Action::List => match copies {
                    [Some(t)] if t[0] == 0 => ("list".into(), Event::Bytes(t.clone())),
                    [Some(t)] => ("list".into(), Event::Bytes(dated(now, t))),
                    _ => ("list".into(), Event::Failed(Error::Network)),
                },
                Action::Seal(_) => ("seal".into(), Event::Bytes(vec![0; DIGEST_BYTES])),
                Action::Check(..) | Action::Load(..) => ("check".into(), Event::Flag(true)),
                Action::Get(..) | Action::Validate(..) | Action::Blind(..) => ("key".into(), Event::Bytes(vec![1; 64])),
                Action::Random(n) => ("random".into(), Event::Bytes(vec![1; *n])),
                Action::Post(_, form, ..) => ("post".into(), Event::Reply(200, response_media(*form), vec![])),
                Action::Finalize(_) => ("finalize".into(), Event::Outputs(vec![[7; DIGEST_BYTES]; c.kind.outputs])),
                Action::Header(_) => return seen + "token",
                Action::Count(n) => return seen + &format!("count{n}"),
                Action::Fail(e) => return seen + &format!("{e:?}"),
            };
            seen += &(name + " ");
            (at, a) = step(c, &mut m, at, ev);
        }
    }

    /// The key id of the token that a new visit gets.
    fn key(&mut self, c: &Config, now: u64) -> Option<[u8; 32]> {
        let before = read_wallet(self.at(c, WALLET, SHOW, now)).unwrap().held;
        let taken = self.run(c, SHOW, None, now, &[]).ends_with("token");
        before.iter().find(|h| taken && now < h.ends).map(|h| h.token.key_id)
    }

    fn stocked(c: &Config, now: u64, copies: &[Copy]) -> Self {
        let mut x = Client(Default::default());
        assert!(x.run(c, REFILL, None, now, copies).ends_with("count31"));
        x
    }

    fn shows(&mut self, c: &Config, now: u64, copies: &[Copy]) {
        assert_eq!(self.run(c, SHOW, None, now, copies), "read2 swap2 token");
    }
}

/// Under the same copies, clients take the same steps in a refill, and in a visit of the next period. Contents are not compared.
fn alike(c: &Config, xs: &mut [Client; 2], now: u64, copies: &[Copy]) {
    let seen = xs.each_mut().map(|x| x.run(c, REFILL, None, now, copies) + &x.run(c, SHOW, None, now + D, copies));
    assert_eq!(seen[0], seen[1]);
}

#[test]
fn junk_silence_and_other_lists() {
    let (c, h) = (config(), Honest::new());
    let other = Some(write_directory(&dir("/r2", real(T0))));
    for bad in [h.copy(), other, Some(b"x".to_vec()), None] {
        let mut x = Client::stocked(&c, T0 + H, &[h.copy()]);
        for day in 1..20 {
            let copies = [bad.clone()];
            x.run(&c, REFILL, None, T0 + day * D, &copies);
            let seen = x.run(&c, SHOW, None, T0 + day * D + 5, &copies);
            assert_eq!(seen, if day == 1 || bad.as_ref().is_some_and(|b| b.len() > 1) { "read2 swap2 token" } else { "read2 Empty" });
        }
    }
}

/// Some clients see a far key, which the publisher does not let go. Later all get a copy with another key in its place.
#[test]
fn remembered_keys() {
    let (c, mut h) = (config(), Honest::new());
    let far = |id| vec![entry(B, id, T0 + 700 * D, T0 + 707 * D)];
    let mut xs = [0, 1].map(|_| Client::stocked(&c, T0 + H, &[h.copy()]));
    h.next("/r", far(1000), T0 + D);
    xs[0].run(&c, REFILL, None, T0 + D + H, &[h.copy()]);
    xs[1].run(&c, REFILL, None, T0 + D + H, &[None]);
    for day in 2..30 {
        let now = T0 + day * D;
        assert!(mirror::next(&h.0, dir("/r", real(now)), now, W).is_err());
        h.next("/r", far(1000), now);
        let test = Some(write_directory(&dir("/r", [real(now), far(5000)].concat())));
        let copies = [if day < 5 { h.copy() } else { test }];
        alike(&c, &mut xs, now + H, &copies);
    }
}

/// Only some clients see the lawful versions that add many keys of other types.
#[test]
fn many_keys_of_other_types() {
    let (c, mut h) = (config(), Honest::new());
    let fill = |ty| (0..108).map(move |i| entry(ty, i as u32, T0 + (40 + 7 * i) * D, T0 + (47 + 7 * i) * D));
    let mut xs = [0, 1].map(|_| Client::stocked(&c, T0 + H, &[h.copy()]));
    let groups: [&[u16]; 2] = [&[0x5303], &[0x5303, 0x5304]];
    for (day, g) in (1..).zip(groups) {
        h.next("/r", g.iter().flat_map(|&ty| fill(ty)).collect(), T0 + day * D);
        xs[0].run(&c, REFILL, None, T0 + day * D + H, &[h.copy()]);
        xs[1].run(&c, REFILL, None, T0 + day * D + H, &[None]);
    }
    for day in 7..30 {
        h.next("/r", [0x5303, 0x5304].into_iter().flat_map(fill).collect(), T0 + day * D - H);
        alike(&c, &mut xs, T0 + day * D, &[h.copy()]);
    }
}

#[test]
fn bad_uri_slow_clock_named_key_and_lost_records() {
    let (c, mut h) = (config(), Honest::new());
    let mut x = Client::stocked(&c, T0 + D + H, &[h.copy()]);
    let t = T0 + 2 * D;
    assert!(mirror::next(&h.0, dir("//x", real(t)), t, W).is_err());
    h.next("/r", vec![entry(0x5303, 9, t + 790 * D, t + 800 * D)], t);
    for lag in [H, 120, 0] {
        let mut slow = Client::stocked(&c, t + 60 - lag, &[h.copy()]);
        slow.shows(&c, t + D + 60 - lag, &[]);
    }
    let bad = [Some(write_directory(&dir("//x", real(t))))];
    assert!(x.run(&c, REFILL, None, t, &bad).ends_with("Directory"));
    x.shows(&c, t, &bad);
    for key in [real(T0)[0].key.clone(), entry(B, 2, 0, 1).key, vec![1]] {
        assert_eq!(x.run(&c, SHOW, Some(key), t, &[]), "read2 swap2 token");
    }
    for (r, v) in [(DONE, vec![]), (KEY, vec![9; 60]), (FAILURES, vec![1])] {
        *x.at(&c, r, SHOW, t) = v;
    }
    x.shows(&c, t + D - 1, &[]);
    assert_eq!(x.run(&c, SHOW, None, t + D, &[]), "read2 Empty");
}

/// Tokens of cells that the configuration has lost fill the wallet; new tokens still find room.
#[test]
fn a_full_wallet() {
    let (c, h) = (config(), Honest::new());
    let mut x = Client::stocked(&c, T0 + H, &[h.copy()]);
    let mut w = read_wallet(x.at(&c, WALLET, REFILL, T0)).unwrap();
    w.held[0].token.digest[0] ^= 1;
    w.held[0].ends += D;
    w.held = vec![w.held[0].clone(); MAX_HELD];
    *x.at(&c, WALLET, REFILL, T0 + D) = write_wallet(&w);
    assert!(x.run(&c, REFILL, None, T0 + D, &[h.copy()]).ends_with("count31"));
    (0..31).for_each(|_| x.shows(&c, T0 + 2 * D, &[]));
}

#[test]
fn forgetting_and_idle_challenges() {
    let (c, h) = (config(), Honest::new());
    let mut x = Client::stocked(&c, T0 + H, &[h.copy()]);
    for shelf in 0..3 {
        assert_eq!(x.run(&c, FORGET, None, T0 + 2 * H + shelf * D, &[]), "read2 swap2 count0");
    }
    assert_eq!(x.run(&c, REFILL, None, T0 + 2 * H, &[]), "read0 count0");
    assert_eq!(x.run(&c, SHOW, None, T0 + D, &[]), "read2 Empty");
    assert!(x.run(&c, REFILL, None, T0 + D, &[h.copy()]).ends_with("count31"));
}

/// A long key with short ones after it, and a gap between two of these in which the long key is valid and is not used.
#[test]
fn no_return_to_an_older_key() {
    let short = |from, to| entry(B, from as u32, T0 + from * D, T0 + to * D);
    let long = |to| entry(B, 1000, T0 - 10 * D, T0 + to * D);
    assert!(mirror::first(dir("/r", vec![long(790), short(10, 38)]), T0, W).is_err());
    let m = mirror::first(dir("/r", vec![long(790)]), T0, W).unwrap();
    assert!(mirror::next(&m, dir("/r", vec![long(790), short(10, 38)]), T0 + H, W).is_err());
    let m = mirror::first(dir("/r", vec![long(40), short(10, 20), short(21, 50)]), T0, W).unwrap();
    let (c, copies) = (config(), [Some(write_directory(&m.served))]);
    let mut x = Client(Default::default());
    for (day, end) in [(9, "count31"), (18, "count31"), (19, "NoKey"), (20, "NoKey"), (21, "count31")] {
        assert!(x.run(&c, REFILL, None, T0 + day * D + H, &copies).ends_with(end), "{day}");
    }
}

/// A client that misses refills keeps no token under an older key, and the time of a refill does not show.
#[test]
fn nothing_outlasts_its_period() {
    let c = config();
    for start in [0, 30, 300] {
        let keys = vec![entry(B, 1, T0 - 20 * D, T0 + 40 * D), entry(B, 2, T0 + 10 * D + start, T0 + 60 * D)];
        let list = [Some(write_directory(&dir("/r", keys)))];
        let mut xs = [0, 1, 2].map(|_| Client(Default::default()));
        for day in 0..45 {
            let t = T0 + day * D;
            xs[0].run(&c, REFILL, None, t + 5, &list);
            let early = xs[1].key(&c, t + 6);
            xs[1].run(&c, REFILL, None, t + H, &list);
            xs[2].run(&c, REFILL, None, t + 60, if day < 10 { &list } else { &[None] });
            let seen = xs.each_mut().map(|x| x.key(&c, t + 12 * H));
            assert!(seen[0] == seen[1] && early == seen[0] && seen[0].is_some() == (day > 0), "{day}");
            assert_eq!(seen[2], seen[0].filter(|_| day <= 10), "{day}");
        }
    }
}

/// A drained wallet stays empty until the next period, whenever the refill comes, and a visit has one try.
#[test]
fn drain_and_poll() {
    let (mut c, h) = (config(), Honest::new());
    let mut x = Client::stocked(&c, T0 + H, &[h.copy()]);
    (0..31).for_each(|_| x.shows(&c, T0 + D, &[]));
    assert!(x.run(&c, REFILL, None, T0 + D + H, &[h.copy()]).ends_with("count31"));
    assert_eq!(x.run(&c, SHOW, None, T0 + 2 * D - 1, &[]), "read2 Empty");
    x.shows(&c, T0 + 2 * D, &[]);
    c.cells.push(Cell { info: vec![], extensions: vec![] });
    let mut m = memory();
    let offer = |info: &str| {
        let challenge = Challenge { kind: B, issuer: c.issuer.clone(), context: vec![], origin_info: info.into() };
        write_offer(&Offer { challenge, token_key: None, max_age: None, extensions: vec![] })
    };
    assert!(matches!(start(&c, &mut m, SHOW, &offer(""), b"o.example", T0).1, Action::Read(WALLET)));
    assert!(matches!(start(&c, &mut m, SHOW, &offer("o.example"), b"o.example", T0).1, Action::Fail(Error::Empty)));
}

#[test]
fn other_cells_or_periods_have_other_records() {
    let (mut cells, mut period) = (config(), config());
    (cells.cells[0].info, period.period) = (vec![], 5 * H);
    for other in [cells, period] {
        let same = [DONE, KEY, WALLET, FAILURES].map(|r| record(&config(), r, 0) == record(&other, r, 0));
        assert_eq!(same, [false; 4]);
    }
    let shelf = |op, t| record(&config(), WALLET, sylvanite_tokens::desk::shelf(&config(), op, t));
    assert!(shelf(REFILL, T0) == shelf(SHOW, T0 + D) && shelf(REFILL, T0) != shelf(SHOW, T0) && shelf(REFILL, T0) != shelf(SHOW, T0 - D));
}

/// A build that lacks a newer key has stopped refilling when that key starts.
#[test]
fn an_old_build_shows_no_other_key() {
    let (c, old, new) = (config(), entry(B, 1, T0 - 10 * D, T0 + 39 * D), entry(B, 2, T0 + 9 * D, T0 + 80 * D));
    let first = mirror::first(dir("/r", vec![old.clone()]), T0, W).unwrap();
    let second = mirror::next(&first, dir("/r", vec![old, new]), T0 + H, W).unwrap();
    let (mut a, mut b) = (Client(Default::default()), Client(Default::default()));
    for t in (0..60).map(|day| T0 + day * D) {
        a.run(&c, REFILL, None, t + 2 * H, &[Some(dated(T0, &write_directory(&first.served)))]);
        b.run(&c, REFILL, None, t + 2 * H, &[Some(write_directory(&second.served))]);
        let key = a.key(&c, t + 12 * H);
        assert_eq!(key.is_some(), (T0 + D..T0 + 8 * D).contains(&t));
        assert!(key.is_none() || key == b.key(&c, t + 12 * H));
    }
}
