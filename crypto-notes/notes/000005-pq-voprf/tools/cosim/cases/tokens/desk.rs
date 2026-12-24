//! desk.rs over the toy scheme, with records in memory and one step disturbed.
use crate::accept::{Cell, Config};
use crate::auth::{write_offer, Offer};
use crate::cosim::driven::Toy;
use crate::cosim::values::*;
use crate::desk::*;
use crate::directory::Directory;
use crate::error::Error;
use crate::machine::{Action, Event};
use crate::message::Challenge;
use alloc::vec::Vec;

const NOON: u64 = 100 * 86400 + 43200;

fn single<T>(x: T) -> Vec<T> {
    let mut out = Vec::new();
    out.push(x);
    out
}

fn settings(period: u64, failures: usize) -> Config {
    let mut c = config(&mut src(&[0, 10, 4]));
    c.kind = known(0x5303);
    c.issuer = b"i".to_vec();
    c.origins = None;
    c.batch = 1;
    c.failures = failures;
    c.window = 86400;
    c.period = period;
    c.sealed = false;
    c.cells = single(Cell { info: b"o".to_vec(), extensions: Vec::new() });
    c
}

fn listed() -> Vec<u8> {
    crate::json::write_directory(&Directory { uri: b"/r".to_vec(), keys: single(make(0x5303, 1, 0, 0, 200 * 86400)) })
}

fn put_io(io: &Io, out: &mut Vec<u64>) {
    match io {
        Io::Read(name, last) => {
            out.push(1003);
            put(name, out);
            out.push(*last);
        }
        Io::Swap(name, last, old, new) => {
            out.push(1004);
            put(name, out);
            out.push(*last);
            put(old, out);
            put(new, out);
        }
        Io::Put(name, last, new) => {
            out.push(1005);
            put(name, out);
            out.push(*last);
            put(new, out);
        }
        Io::File => out.push(1000),
        Io::Get(url, n, last) => {
            out.push(1006);
            put(url, out);
            out.extend_from_slice(&[*n as u64, *last]);
        }
        Io::Post(url, form, body, n, last) => {
            out.push(1007);
            put(url, out);
            put(body, out);
            out.extend_from_slice(&[*form as u64, *n as u64, *last]);
        }
        Io::Coins(n) => out.extend_from_slice(&[1001, *n as u64]),
        Io::Header(h) => {
            out.push(1008);
            put(h, out);
        }
        Io::Count(n) => out.extend_from_slice(&[1002, *n as u64]),
        Io::Fail(e) => out.extend_from_slice(&[1009, code(*e)]),
    }
}

fn store(r: &mut Vec<Vec<u8>>, name: &[u8], new: Vec<u8>) -> Event {
    r[name[0] as usize] = new;
    Event::Flag(true)
}

fn honest(r: &mut Vec<Vec<u8>>, io: Io) -> Event {
    match io {
        Io::Read(name, _) => Event::Bytes(r[name[0] as usize].clone()),
        Io::Swap(name, _, _, new) => store(r, &name, new),
        Io::Put(name, _, new) => store(r, &name, new),
        Io::File => Event::Bytes(crate::lists::dated(NOON, &listed())),
        Io::Post(_, f, _, _, _) => Event::Reply(200, crate::kind::response_media(f), alloc::vec![4; 2]),
        _ => Event::Bytes(alloc::vec![4; 60]),
    }
}

fn odd(how: u64) -> Event {
    match how {
        1 => Event::Failed(Error::Store),
        2 => Event::Flag(false),
        3 => Event::Bytes(alloc::vec![255; 16]),
        4 => Event::Bytes(alloc::vec![0; 17]),
        5 => Event::Bytes(alloc::vec![1; 16]),
        6 => Event::Bytes(alloc::vec![1; 9]),
        _ => Event::Bytes(alloc::vec![0; 1]),
    }
}

fn next(d: &mut Desk<u8, u8>, r: &mut Vec<Vec<u8>>, io: Io, how: u64, now: u64) -> Io {
    match io {
        Io::Coins(n) => inner::<Toy>(d, if how == 1 { None } else { Some(alloc::vec![4; n]) }, now),
        other => {
            let ev = if how == 0 || how == 8 { honest(r, other) } else { odd(how) };
            resume::<Toy>(d, ev, now)
        }
    }
}

fn play(r: &mut Vec<Vec<u8>>, op: u8, field: &[u8], at: u64, how: u64, began: u64, out: &mut Vec<u64>) {
    let Ok(mut d) = open::<Toy>(settings(86400, 2), [5; 32], op, b"o".to_vec()) else { panic!() };
    let mut io = start::<Toy>(&mut d, field, began);
    let mut i = 0;
    while i < 26 {
        put_io(&io, out);
        let late = if how == 8 && i >= at { 4000 } else { i };
        io = next(&mut d, r, io, if i == at { how } else { 0 }, began + late);
        i += 1;
    }
    put_io(&start::<Toy>(&mut d, field, began), out);
}

fn offer_text() -> Vec<u8> {
    let challenge = Challenge { kind: 0x5303, issuer: b"i".to_vec(), context: Vec::new(), origin_info: b"o".to_vec() };
    write_offer(&Offer { challenge, token_key: None, max_age: None, extensions: Vec::new() })
}

/// A refill, a visit in the next period and forgetting, each disturbed in the same way at the same step.
/// runs: 72, counted
pub fn operations(x: &[u64; 16]) -> Vec<u64> {
    let (at, how) = (if x[0] < 54 { x[0] % 6 } else { x[0] - 48 }, if x[0] < 54 { x[0] / 6 } else { 1 + x[0] % 3 });
    let mut r = alloc::vec![Vec::new(); 6];
    let mut out = Vec::new();
    play(&mut r, 1, &[0], at, how, NOON, &mut out);
    play(&mut r, 0, &offer_text(), at, how, NOON + 86400, &mut out);
    play(&mut r, 3, &[(x[0] % 4) as u8], at, how, NOON, &mut out);
    out
}

fn valid(period: u64, failures: usize, op: u8) -> u64 {
    open::<Toy>(settings(period, failures), [5; 32], op, Vec::new()).is_ok() as u64
}

/// runs: 4, counted
pub fn rules(x: &[u64; 16]) -> Vec<u64> {
    let mut r = alloc::vec![Vec::new(); 6];
    let mut out = [valid(86399, 2, 0), valid((1 << 32) + 1, 2, 0), valid(86400, 1, 0), valid(86400, 2, 2), valid(86400, 2000, 0)].to_vec();
    let times = [3599, 3600, 79199, 79200];
    play(&mut r, 1, &[0], 99, 0, 100 * 86400 + times[x[0] as usize], &mut out);
    play(&mut r, 1, &[0], 99, 0, (98 + x[0]) * 86400 + 43200, &mut out);
    play(&mut r, 3, &[], 99, 0, NOON, &mut out);
    let Ok(mut d) = open::<Toy>(settings(86400, 2), [5; 32], 0, b"o".to_vec()) else { panic!() };
    out.push(answers(&d, 401 - x[0] % 2, false, b"https", b"o", b"o") as u64);
    out.push(answers(&d, 401, false, b"https", b"o", b"p") as u64);
    out.push(opens(&d.client.config, times[x[0] as usize], 9) as u64);
    out.push(opens(&d.client.config, 3600, 7199 + x[0]) as u64);
    d.clerk.stage = WORK;
    d.clerk.last = 9;
    put_io(&emit::<Toy>(&mut d), &mut out);
    put_io(&resume::<Toy>(&mut d, Event::Flag(true), 1), &mut out);
    put_io(&emit::<Toy>(&mut d), &mut out);
    d.clerk.stage = if x[0] < 2 { LIST } else { BARRED };
    put_io(&resume::<Toy>(&mut d, odd(2 + x[0] % 2 * 5), 1), &mut out);
    plan(&mut d.clerk, &Action::Swap(3, Vec::new(), Vec::new()), false, x[0]);
    out.push(d.clerk.last);
    out
}
