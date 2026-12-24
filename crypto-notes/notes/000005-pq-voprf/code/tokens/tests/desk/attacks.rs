//! Known attacks as adversaries of the exchange, or as events that the ideal client never shows.

use crate::game::*;
use sylvanite_tokens::directory::{Entry, key_path};
use sylvanite_tokens::json::write_directory;
use sylvanite_tokens::kind::{kind, response_media};
use sylvanite_tokens::message::join_responses;

const B: u16 = 0x5305;
const V: u16 = 0x5303;

#[derive(Clone, Copy, PartialEq)]
pub enum Issuer { Good, Wrong, Refuses }
use Issuer::*;
/// Whether a list arrives, a directory in place of the published one, the date of the file, and the issuer.
#[derive(Clone)]
pub struct Net { pub honest: bool, pub other: Option<Vec<u8>>, pub date: Option<u64>, pub issuer: Issuer }
const FINE: Net = Net { honest: true, other: None, date: None, issuer: Good };
const SILENT: Net = Net { honest: false, issuer: Refuses, ..FINE };
const NO: Net = Net { issuer: Refuses, ..FINE };
const BAD: Net = Net { issuer: Wrong, ..FINE };
fn with(keys: &[Entry], issuer: Issuer) -> Net { Net { other: Some(write_directory(&dir("/r", keys))), issuer, ..FINE } }

pub fn answer(l: &Lists, s: Setup, t: u64, out: &Out, net: &Net) -> Ev {
    match out {
        Out::File if !net.honest => Ev::Network,
        Out::File => {
            let date = net.date.unwrap_or(t);
            Ev::Bytes(net.other.as_ref().map_or_else(|| l.file(date), |x| [&date.to_be_bytes()[..], x].concat()))
        }
        Out::Get(u, ..) => {
            let mut all = l.served.iter().flat_map(|x| &x.1.keys);
            all.find(|e| u.ends_with(&key_path(e))).map_or(Ev::Network, |e| Ev::Bytes(public(&e.key)))
        }
        Out::Post(..) if net.issuer == Refuses => Ev::Reply(403, vec![], vec![]),
        Out::Post(_, form, ..) => {
            let r = vec![(net.issuer == Good) as u8; kind(s.ty).unwrap().response];
            Ev::Reply(200, response_media(*form), if *form == 2 { join_responses(&vec![s.ty; s.batch], &vec![Some(r); s.batch]) } else { r })
        }
        _ => Ev::Flag(true),
    }
}

struct Run { v: Veil<Real>, l: Lists, s: Setup, h: usize, last: Vec<Option<Out>>, view: Vec<String>, hidden: bool }
impl Run {
    fn new(b: bool, s: Setup, keys: &[Entry], leads: [u64; 2]) -> Run {
        let mut v = Veil::new(b, Real::default(), 2);
        (0..2).for_each(|n| assert!(v.setup(n, s, leads[n])));
        Run { v, l: Lists::new(dir("/r", keys)), s, h: 0, last: vec![], view: vec![], hidden: false }
    }
    fn publish(&mut self, t: u64, uri: &str, keys: &[Entry]) -> bool {
        self.v.tick(t);
        self.l.publish(dir(uri, keys), t)
    }
    fn note(&mut self, h: usize, out: Option<Out>) {
        self.view.push(format!("{h} {out:?}"));
        self.last[h] = out;
    }
    /// Goes on until the end, or until that step is due.
    fn on(&mut self, h: usize, t: u64, net: &Net, stop: &str) -> String {
        self.v.tick(t);
        while let Some(out) = self.last[h].clone().filter(|o| !o.ends() && (stop.is_empty() || !stop.split('|').any(|s| format!("{o:?}").starts_with(s)))) {
            let ev = answer(&self.l, self.s, t, &out, net);
            let out = self.v.go(h, &Reply { ev, fault: None, broken: None, jitter: 0 });
            self.note(h, out);
        }
        format!("{:?}", self.last[h])
    }
    fn ask(&mut self, h: usize, f: &[u8], t: u64, net: &Net, stop: &str) -> String {
        self.v.tick(t);
        let out = self.v.start(h, f, 0);
        self.note(h, out);
        self.on(h, t, net, stop)
    }
    fn open(&mut self, n: usize, op: u8, site: &str, f: &[u8], t: u64, net: &Net, stop: &str) -> usize {
        self.v.tick(t);
        self.last.push(None);
        self.h += 1;
        if self.v.make(n, self.h - 1, op, site) { self.ask(self.h - 1, f, t, net, stop); }
        self.h - 1
    }
    fn refill(&mut self, n: usize, cell: usize, t: u64, net: &Net) -> String {
        let h = self.open(n, REFILL, "", &[cell as u8], t, net, "");
        format!("{:?}", self.last[h])
    }
    fn both(&mut self, t: u64, nets: [&Net; 2]) { (0..2).for_each(|n| drop(self.refill(n, 0, t, nets[n]))) }
    fn visit(&mut self, n: usize, name: &str, t: u64, net: &Net) -> String {
        let h = self.open(n, SHOW, name, &field(self.s.ty, name), t, net, "");
        format!("{:?}", self.last[h])
    }
    fn forget(&mut self, n: usize, t: u64) { (0..3).for_each(|i| _ = self.open(n, FORGET, "", &[i], t, &FINE, "")) }
    fn visits(&mut self, t: u64, q: usize) { self.v.tick(t); self.hidden = self.v.visits(0, 1, q) }
    fn rest(&mut self, t: u64) { self.v.tick(t); self.hidden = self.v.rest(0, 1) }
    /// Exchanges, then one visit or one refill under the first name.
    fn shows(mut self, t: u64, net: &Net) -> Run { self.visits(t, 1); self.visit(0, &site(0), t, net); self }
    fn asks(mut self, t: u64, net: &Net) -> Run { self.rest(t); self.refill(0, 0, t, net); self }
}

fn set(ty: u16) -> Setup { Setup { ty, sealed: true, batch: 1, cells: 1 } }
fn key(ty: u16) -> Entry { entry(ty, 1, T0 - 10 * P, T0 + 80 * P) }
fn day(d: u64, h: u64) -> u64 { T0 + d * P + h * H }
fn plain(b: bool) -> Run { Run::new(b, set(B), &[key(B)], [0, 0]) }
fn rotating() -> [Entry; 2] { [entry(B, 1, T0 - 20 * P, T0 + 30 * P), entry(B, 2, T0 + 5 * P, T0 + 60 * P)] }

/// One client sees a far key, which the issuer then tries to withdraw; the publisher refuses these versions.
fn withdrawn(b: bool, issuer: Issuer) -> Run {
    let (mut r, far) = (plain(b), |id| entry(B, id, T0 + 700 * P, T0 + 707 * P));
    for d in 0..5 {
        assert_eq!(r.publish(day(d, 0), "/r", &if d == 1 { vec![key(B), far(100)] } else { vec![key(B)] }), d < 2);
        let net = Net { issuer, ..FINE };
        r.both(day(d, 2), [&net, &if d == 1 { Net { honest: false, ..net.clone() } } else { net.clone() }]);
    }
    r
}

const EXCHANGES: &[(&str, fn(bool) -> Run)] = &[
    ("a junk list stops showing", |b| {
        let mut r = plain(b);
        r.both(day(0, 2), [&FINE; 2]);
        r.both(day(1, 3), [&Net { other: Some(b"x".to_vec()), ..FINE }, &NO]);
        r.shows(day(1, 3) + 60, &FINE)
    }),
    ("id in the stored list, shown", |b| withdrawn(b, Good).shows(day(5, 3), &with(&[key(B), entry(B, 200, T0 + 700 * P, T0 + 707 * P)], Good))),
    ("id in the stored list, asked", |b| withdrawn(b, Refuses).asks(day(5, 3), &with(&[key(B), entry(B, 200, T0 + 700 * P, T0 + 707 * P)], Good))),
    ("overflow of the history", |b| {
        let fill = |ty| (0..108).map(move |i| entry(ty, i as u32, T0 + (40 + 7 * i) * P, T0 + (47 + 7 * i) * P))
            .chain((0..32).map(move |i| entry(ty, 500 + i as u32, T0 - (14 + 7 * i) * P, T0 - (7 + 7 * i) * P)));
        let mut r = plain(b);
        r.both(day(0, 2), [&NO; 2]);
        let groups: [&[u16]; 7] = [&[0x5303, 0x5304], &[0x5313, 0x5314], &[0x5315], &[0x5323], &[0x5324], &[0x5325], &[]];
        for (d, g) in (1..).zip(groups) {
            r.publish(day(d, 0), "/r", &g.iter().flat_map(|&ty| fill(ty)).chain([key(B)]).collect::<Vec<_>>());
            if d < 7 { r.both(day(d, 2), [&NO, &SILENT]) }
        }
        r.asks(day(7, 3), &FINE)
    }),
    ("a missing list stops showing", |b| {
        let mut r = plain(b);
        r.both(day(0, 2), [&FINE; 2]);
        r.both(day(1, 3), [&NO, &SILENT]);
        r.shows(day(1, 5), &FINE)
    }),
    ("full wallet", |b| {
        let mut r = plain(b);
        r.both(day(0, 2), [&NO; 2]);
        (0..35).for_each(|i| drop(r.visit(0, &format!("h{i}.evil.example"), day(0, 3), &FINE)));
        r.visit(1, "h0.evil.example", day(0, 3), &FINE);
        let mut r = r.asks(day(1, 2), &FINE);
        (0..40).for_each(|i| drop(r.visit(0, if i < 9 { "new.evil.example" } else { "h0.evil.example" }, day(2, 2), &NO)));
        r.visit(0, &site(0), day(2, 2), &FINE);
        r
    }),
    ("withdrawn key stops requests", |b| {
        let mut r = Run::new(b, set(V), &[key(V)], [0, 0]);
        for d in 0..50 {
            assert_eq!(r.publish(day(d, 0), "/r", &if d == 1 { vec![key(V), entry(V, 2, day(50, 0), day(60, 0))] } else { vec![key(V)] }), d < 2);
            r.both(day(d, 2), [&NO, if d == 1 { &SILENT } else { &NO }]);
        }
        r.asks(day(50, 3), &FINE)
    }),
    ("a key of its own in an earlier list", |b| {
        let (mut r, own) = (plain(b), |i| with(&[key(B), entry(0x5304, i, T0, T0 + 20 * P)], Refuses));
        r.both(day(0, 2), [&NO; 2]);
        r.both(day(1, 3), [&own(0), &own(1)]);
        r.asks(day(4, 2), &own(0))
    }),
    ("the URI names the version", |b| {
        let mut r = plain(b);
        r.both(day(0, 2), [&NO; 2]);
        r.publish(day(1, 0), "/r2", &[key(B)]);
        r.both(day(1, 3), [&NO, &SILENT]);
        r.asks(day(2, 4), &SILENT)
    }),
    ("failure count", |b| {
        let mut r = Run::new(b, Setup { cells: 5, ..set(B) }, &[key(B)], [0, 0]);
        for i in 0..5 { (0..2).for_each(|n| drop(r.refill(n, i, day(0, 20), [&BAD, &NO][n]))) }
        r.rest(day(1, 2));
        (0..5).for_each(|i| drop(r.refill(0, i, day(1, 2), &BAD)));
        r
    }),
    ("a named refill ends a hidden show", |b| {
        let mut r = plain(b);
        r.both(day(0, 2), [&FINE; 2]);
        r.visits(day(1, 2), 1);
        let h = r.open(0, SHOW, &site(0), &field(B, &site(0)), day(1, 2), &FINE, "Swap(2");
        r.refill(1, 0, day(1, 2), &FINE);
        r.on(h, day(1, 2), &FINE, "");
        r
    }),
    ("time of the refill, by polling", |b| {
        let mut r = plain(b);
        r.both(day(0, 2), [&NO; 2]);
        r.visits(day(1, 2), ALL);
        r.refill(0, 0, day(1, 2), &FINE);
        r.refill(1, 0, day(1, 2), &NO);
        r.visit(0, &site(0), day(1, 2), &NO);
        r
    }),
    ("an old batch on an old key", |b| {
        let mut r = Run::new(b, set(B), &rotating(), [0, 0]);
        r.refill(0, 0, day(2, 2), &FINE);
        r.both(day(7, 2), [&FINE; 2]);
        r.shows(day(8, 3), &FINE)
    }),
    ("a request at the challenge", |b| {
        let mut r = plain(b);
        r.refill(0, 0, day(0, 2), &NO);
        r.shows(day(0, 3), &FINE)
    }),
    ("time of the last agreement", |b| {
        let mut r = plain(b);
        (0..2).for_each(|n| drop(r.refill(n, 0, day(0, 5 + 2 * n as u64), &NO)));
        r.asks(day(1, 6), &FINE)
    }),
    ("time of the last try, in memory", |b| {
        let (mut r, other) = (plain(b), with(&[key(B), entry(V, 1, T0, T0 + 20 * P)], Refuses));
        r.both(day(0, 2), [&NO; 2]);
        (0..2).for_each(|n| drop(r.refill(n, 0, day(2, 5) + 600 * n as u64, &other)));
        r.asks(day(2, 6) + 300, &other)
    }),
    ("lead of the clock at a refill across midnight", |b| {
        let mut r = Run::new(b, set(B), &[key(B)], [0, 60]);
        r.both(day(0, 2), [&NO; 2]);
        r.rest(day(0, 12));
        r.refill(0, 0, day(1, 0) - 30, &FINE);
        r
    }),
    ("lead of the clock at the end of a list", |b| {
        let mut r = Run::new(b, set(B), &[key(B)], [0, 60]);
        r.both(day(0, 12), [&NO; 2]);
        r.asks(day(7, 12) - 30, &Net { date: Some(day(0, 12)), ..FINE })
    }),
    ("a frozen refill keeps its lock", |b| {
        let mut r = plain(b);
        r.both(day(0, 2), [&NO; 2]);
        r.open(0, REFILL, "", &[0], day(1, 3), &FINE, "File");
        r.asks(day(3, 2), &FINE)
    }),
];

const EVENTS: &[(&str, fn() -> bool)] = &[
    ("a visit uses the network", || {
        let mut r = plain(false);
        r.visit(0, &site(0), day(0, 2), &FINE);
        r.refill(0, 0, day(0, 2), &FINE);
        // Object 1 is the refill.
        r.view.retain(|x| !x.starts_with("1 "));
        r.visit(0, &site(0), day(1, 2), &FINE);
        r.view.iter().any(|x| ["File", "Get", "Post"].iter().any(|y| x.contains(y)))
    }),
    ("a token for a site without a cell", || {
        let mut r = plain(false);
        r.refill(0, 0, day(0, 2), &FINE);
        r.visit(0, "evil.example", day(1, 2), &FINE).contains("Header")
    }),
    ("two looks in one visit", || {
        let mut r = plain(false);
        r.refill(0, 0, day(0, 2), &FINE);
        let h = r.open(0, SHOW, &site(0), &field(B, &site(0)), day(1, 2), &FINE, "");
        r.ask(h, &field(B, &site(0)), day(1, 2), &FINE, "").contains("Header")
    }),
    ("a token shown an hour late", || {
        let mut r = plain(false);
        r.refill(0, 0, day(0, 2), &FINE);
        let h = r.open(0, SHOW, &site(0), &field(B, &site(0)), day(1, 3), &FINE, "Read(2");
        r.on(h, day(1, 4), &FINE, "").contains("Header")
    }),
    ("a request under way stores after forget", || {
        let mut r = plain(false);
        let h = r.open(0, REFILL, "", &[0], day(0, 2), &FINE, "Post");
        r.forget(0, day(0, 2));
        r.on(h, day(0, 2) + 9, &FINE, "").contains("Count(31")
    }),
    ("an old build shows another key", || {
        let mut r = Run::new(false, set(B), &[entry(B, 1, T0 - 10 * P, T0 + 39 * P)], [0, 0]);
        assert!(r.publish(day(0, 1), "/r", &[entry(B, 1, T0 - 10 * P, T0 + 39 * P), entry(B, 2, T0 + 9 * P, T0 + 80 * P)]));
        r.both(day(12, 2), [&Net { date: Some(T0), ..FINE }, &FINE]);
        let seen = [0, 1].map(|n| r.visit(n, &site(0), day(13, 2), &FINE));
        seen[0].contains("Header") && seen[0] != seen[1]
    }),
    ("a list dated far ahead serves", || plain(false).refill(0, 0, day(0, 2), &Net { date: Some(1 << 61), ..FINE }).contains("Count(31")),
];

/// For each attack: wins, loses, refused (the exchange was not granted, since the states differ), or none (the client or the
/// publisher cannot play the history).
pub fn all() -> Vec<(&'static str, &'static str)> {
    let exchange = |x: &(&'static str, fn(bool) -> Run)| {
        let Ok((a, b)) = std::panic::catch_unwind(|| (x.1(false), x.1(true))) else { return (x.0, "none") };
        let first = a.view.iter().zip(&b.view).find(|y| y.0 != y.1);
        eprintln!("{}: {first:?}", x.0);
        (x.0, if !a.hidden { "refused" } else if a.view != b.view { "wins" } else { "loses" })
    };
    EXCHANGES.iter().map(exchange).chain(EVENTS.iter().map(|x| (x.0, std::panic::catch_unwind(x.1).map_or("none", |w| if w { "wins" } else { "loses" })))).collect()
}
