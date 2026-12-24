//! The client's state machine against a store, a list and an issuer that deviate where the input says so.
use sylvanite_core::params::DIGEST_BYTES;
use crate::accept::Config;
use crate::auth::write_offer;
use crate::cosim::values::*;
use crate::error::Error;
use crate::json::write_directory;
use crate::kind::response_media;
use crate::machine::*;
use crate::message::join_responses;
use alloc::vec::Vec;

pub fn put_action(a: &Action, out: &mut Vec<u64>) {
    match a {
        Action::Read(r) => out.extend_from_slice(&[1, *r as u64]),
        Action::Swap(r, old, new) => {
            out.extend_from_slice(&[2, *r as u64]);
            put(old, out);
            put(new, out);
        }
        Action::List => out.push(3),
        Action::Get(url, n) => {
            out.extend_from_slice(&[4, *n as u64]);
            put(url, out);
        }
        Action::Post(url, f, b, n) => {
            out.extend_from_slice(&[5, *f as u64, *n as u64]);
            put(url, out);
            put(b, out);
        }
        Action::Random(n) => out.extend_from_slice(&[6, *n as u64]),
        Action::Seal(b) => {
            out.push(9);
            put(b, out);
        }
        Action::Check(b, t) => {
            out.push(10);
            put(b, out);
            put(t, out);
        }
        Action::Validate(k, b) => {
            out.push(11);
            put(k, out);
            put(b, out);
        }
        Action::Load(k, b) => {
            out.push(12);
            put(k, out);
            put(b, out);
        }
        Action::Blind(l, t) => {
            out.push(13);
            put_list(l, out);
            put(t, out);
        }
        Action::Finalize(b) => {
            out.push(14);
            put(b, out);
        }
        Action::Header(b) => {
            out.push(15);
            put(b, out);
        }
        Action::Count(n) => out.extend_from_slice(&[7, *n as u64]),
        Action::Fail(e) => out.extend_from_slice(&[8, code(*e)]),
    }
}

fn list(s: &mut Src) -> Event {
    let n = byte(s) % 4;
    if n == 3 {
        return Event::Bytes(Vec::new());
    }
    let text = write_directory(&directory(s));
    let mut there = n > 0;
    let mut i = 0;
    while i < n {
        let b = byte(s) % 8;
        there = there && b != 1 && b != 2;
        i += 1;
    }
    if there { Event::Bytes(crate::lists::dated(u64::MAX, &text)) } else { Event::Failed(Error::Network) }
}

fn answer(c: &Config, f: u8, how: u8) -> Event {
    let one = alloc::vec![5u8; c.kind.response];
    let second = if how == 3 { None } else { Some(one.clone()) };
    let b = if f == 2 && how != 4 { join_responses(&[c.kind.value; 2], &[Some(one), second]) } else { one };
    Event::Reply(if how == 1 { 403 } else { 200 }, response_media(if how == 2 { (f + 1) % 3 } else { f }), b)
}

fn swap(store: &mut Vec<Vec<u8>>, r: u8, new: Vec<u8>, how: u8) -> Event {
    if how == 1 {
        return Event::Flag(false);
    }
    store[r as usize] = new;
    Event::Flag(true)
}

/// What comes of the action. 0 is the honest result.
fn perform(c: &Config, s: &mut Src, store: &mut Vec<Vec<u8>>, a: Action, how: u8) -> Event {
    match a {
        Action::Read(r) => Event::Bytes(if how == 1 { alloc::vec![255; 10 + (DIGEST_BYTES - 8) * (r as usize % 2)] } else { store[r as usize].clone() }),
        Action::Swap(r, _, new) => swap(store, r, new, how),
        Action::List => list(s),
        Action::Post(_, f, _, _) => answer(c, f, how),
        Action::Random(n) => Event::Bytes(alloc::vec![how; n - (how == 1) as usize]),
        Action::Seal(_) => Event::Bytes(alloc::vec![4; DIGEST_BYTES + (how == 1) as usize]),
        Action::Check(_, _) => Event::Flag(how != 1),
        Action::Load(_, _) => Event::Flag(how != 1),
        Action::Finalize(_) => Event::Outputs(alloc::vec![[how; DIGEST_BYTES]; c.kind.outputs + (how == 1) as usize]),
        _ => Event::Bytes(alloc::vec![6; DIGEST_BYTES + 2]),
    }
}

fn over(a: &Action) -> bool {
    match a {
        Action::Header(_) => true,
        Action::Count(_) => true,
        Action::Fail(_) => true,
        _ => false,
    }
}

fn event(c: &Config, s: &mut Src, store: &mut Vec<Vec<u8>>, a: Action, stubborn: bool) -> Event {
    let how = byte(s) % 16;
    if how == 15 {
        Event::Failed(Error::Oprf(3))
    } else if how == 14 {
        Event::Outputs(Vec::new())
    } else {
        match a {
            Action::Swap(r, old, new) => perform(c, s, store, Action::Swap(r, old, new), if stubborn { 1 } else { how }),
            other => perform(c, s, store, other, how),
        }
    }
}

/// One operation. If `from` is not 0, every swap fails from that step on.
fn operation(c: &Config, m: &mut Memory, s: &mut Src, store: &mut Vec<Vec<u8>>, out: &mut Vec<u64>) {
    let op = byte(s) % 4;
    let from = byte(s);
    let now = time(s);
    let field = if op == REFILL { alloc::vec![byte(s) % 4; 1 + (from == 255) as usize] } else { write_offer(&offer(s)) };
    let name = text(s);
    let (mut at, mut a) = start(c, m, op, &field, &name, now);
    let mut n = 1u8;
    while !over(&a) {
        put_action(&a, out);
        let ev = event(c, s, store, a, from != 0 && n >= from);
        let (next, b) = step(c, m, at, ev);
        at = next;
        a = b;
        n = n.saturating_add(1);
    }
    put_action(&a, out);
    out.push(m.shown as u64);
    put(&m.loaded, out);
}

pub fn machine(d: &[u8]) -> Vec<u64> {
    let mut s = src(d);
    let c = config(&mut s);
    let mut m = memory();
    let mut store = alloc::vec![Vec::new(); 4];
    let mut out = Vec::new();
    let n = byte(&mut s) % 4;
    let mut i = 0;
    while i <= n {
        operation(&c, &mut m, &mut s, &mut store, &mut out);
        i += 1;
    }
    let (_, a) = step(&c, &mut m, At::Idle, Event::Flag(true));
    put_action(&a, &mut out);
    out
}
