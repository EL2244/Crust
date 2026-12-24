//! The calls of desk.rs in the terms of game.rs.

use crate::game::*;
use sylvanite_tokens::accept::{Cell, Config};
use sylvanite_tokens::desk::{self, Desk, Io};
use sylvanite_tokens::error::Error;
use sylvanite_tokens::kind::kind;
use sylvanite_tokens::machine::{Action, At, Event};
use sylvanite_tokens::record;

#[derive(Default)]
pub struct Side;
pub struct Obj { d: Desk<Vec<u8>, St>, listing: bool }

pub fn config(s: Setup) -> Config {
    let cells = (0..s.cells).map(|i| Cell { info: site(i).into(), extensions: extensions(s.ty) }).collect();
    Config {
        kind: kind(s.ty).unwrap(), issuer: b"i.example".to_vec(), base: b"https://i.example".to_vec(), request_url: vec![], key_base: vec![],
        origins: None, cells, batch: s.batch, window: W, period: P, failures: 8.max(2 * s.cells), sealed: s.sealed,
    }
}

pub fn make(_: &mut Side, s: Setup, secret: [u8; 32], op: u8, site: &str, _: usize) -> Option<Obj> {
    desk::open::<Sim>(config(s), secret, op, site.into()).ok().map(|d| Obj { d, listing: false })
}

fn step(io: Io) -> Step {
    match io {
        Io::Read(r, last) => Step::Read(r, last),
        Io::Swap(r, last, old, new) => Step::Swap(r, last, old, new),
        Io::Put(r, last, new) => Step::Put(r, last, new),
        Io::File => Step::File,
        Io::Get(u, n, last) => Step::Get(u, n, last),
        Io::Post(u, f, b, n, last) => Step::Post(u, f, b, n, last),
        Io::Header(h) => Step::Header(h),
        Io::Count(n) => Step::Count(n),
        Io::Fail(e) => Step::Fail(format!("{e:?}")),
        Io::Coins(_) => unreachable!(),
    }
}

pub fn start(_: &mut Side, o: &mut Obj, field: &[u8], now: u64) -> Step { step(desk::start::<Sim>(&mut o.d, field, now)) }

pub fn go(_: &mut Side, o: &mut Obj, ev: Ev, now: u64, coins: &mut dyn FnMut(usize, bool) -> Option<Vec<u8>>) -> Step {
    o.listing = matches!(o.d.client.at, At::List(..));
    let mut io = match ev {
        Ev::Bytes(b) => desk::resume::<Sim>(&mut o.d, Event::Bytes(b), now),
        Ev::Flag(b) => desk::resume::<Sim>(&mut o.d, Event::Flag(b), now),
        Ev::Reply(s, m, b) => desk::resume::<Sim>(&mut o.d, Event::Reply(s, m, b), now),
        Ev::Store => desk::resume::<Sim>(&mut o.d, Event::Failed(Error::Store), now),
        Ev::Network => desk::resume::<Sim>(&mut o.d, Event::Failed(Error::Network), now),
    };
    while let Io::Coins(n) = io {
        let x = coins(n, matches!(o.d.todo, Action::Random(_) | Action::Blind(..)));
        io = desk::inner::<Sim>(&mut o.d, x, now);
    }
    step(io)
}

/// The period and the key, when a list has just been accepted.
pub fn selected(o: &mut Obj) -> Option<(u64, Vec<u8>)> {
    match &o.d.client.at {
        At::DueSwap(p) if core::mem::take(&mut o.listing) => p.key.as_ref().map(|e| (p.now / P, e.key.clone())),
        _ => None,
    }
}

pub fn keeping(o: &Obj) -> Option<Vec<u8>> {
    if let At::KeySwap(_, e) = &o.d.client.at { Some(e.key.clone()) } else { None }
}

pub fn mem(s: Setup, store: &Store, t: u64, lead: u64) -> Mem {
    let c = config(s);
    let get = |r, shelf: u64| store.get(&desk::name(&c, r, (shelf % 3) as u8)).cloned().unwrap_or_default();
    let done = record::read_times(&get(0, 0)).unwrap();
    let count = |m: u64, i| record::read_wallet(&get(2, m)).unwrap().held.iter().filter(|x| x.token.digest == digest(s.ty, i) && x.ends == (m + 1) * P).count();
    let until = get(4, 0).get(8..16).map_or(0, |b| u64::from_be_bytes(b.try_into().unwrap()));
    Mem {
        tried: core::array::from_fn(|i| done.get(i) == Some(&(era(t) * P + 1))),
        purse: [0, 1].map(|b| core::array::from_fn(|i| count(era(t) + b, i))),
        lease: (until + 1).saturating_sub(lead + t.max(1)),
        ..Mem::default()
    }
}
