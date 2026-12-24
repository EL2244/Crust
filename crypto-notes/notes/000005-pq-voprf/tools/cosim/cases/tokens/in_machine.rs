use super::*;
use sylvanite_core::params::DIGEST_BYTES;
use crate::cosim::client::put_action;
use crate::cosim::values::{config, make, src};

fn plan(key: Option<Entry>) -> Plan {
    Plan { op: SHOW, now: 9 * DAY, cell: 0, till: 11 * DAY, key, url: Vec::new(), digest: [0; 32], extensions: Vec::new() }
}

fn held(kind: u16, extensions: &[u8]) -> Held {
    Held { token: Token { kind, nonce: [1; 32], digest: [0; 32], key_id: [0; 32], auth: [2; DIGEST_BYTES] }, extensions: extensions.to_vec(), ends: 10 * DAY }
}

/// States that no run reaches, and stored records of other clients.
/// runs: 1
pub fn odd_states(x: &[u64; 16]) -> Vec<u64> {
    let c = config(&mut src(&[]));
    let mut m = memory();
    let e = make(0x5303, x[0] as u8, 0, 0, 1);
    let mut out = Vec::new();
    put_action(&step(&c, &mut m, At::KeyCheck(plan(None), e.clone(), Vec::new()), Event::Flag(true)).1, &mut out);
    put_action(&need_key(&c, &mut m, plan(Some(make(0x5304, 1, 0, 0, 1)))).1, &mut out);
    let last = write_wallet(&Wallet { version: u64::MAX, held: Vec::new() });
    put_action(&take_read(&c, plan(None), Event::Bytes(last)).1, &mut out);
    let mixed = write_wallet(&Wallet { version: 1, held: [held(0x5304, &[]), Held { ends: 9 * DAY, ..held(0x5303, &[]) }, held(0x5303, &[0, 0]), Held { ends: 11 * DAY, ..held(0x5303, &[]) }, Held { ends: 11 * DAY, ..held(0x5303, &[0, 0]) }, held(0x5303, &[])].to_vec() });
    put_action(&take_read(&c, plan(None), Event::Bytes(mixed.clone())).1, &mut out);
    put_action(&add_read(&c, plan(None), Vec::new(), Event::Bytes(mixed)).1, &mut out);
    let mut other = held(0x5303, &[]);
    other.token.digest[0] = 1;
    out.push(fit(&plan(None), &other) as u64);
    put_action(&need_key(&c, &mut m, plan(Some(make(0x5303, 1, 0, 1, 1)))).1, &mut out);
    let any = crate::accept::Config { issuer: b"i".to_vec(), ..config(&mut src(&[])) };
    let challenge = crate::message::Challenge { kind: 0x5303, issuer: b"i".to_vec(), context: Vec::new(), origin_info: Vec::new() };
    let field = crate::auth::write_offer(&crate::auth::Offer { challenge, token_key: None, max_age: None, extensions: Vec::new() });
    m.shown = true;
    put_action(&show(&any, &mut m, &field, b"o", 0).1, &mut out);
    let short = Consistent { listed: crate::directory::Directory { uri: Vec::new(), keys: [make(c.kind.value, 1, 0, 0, 10 * DAY)].to_vec() } };
    out.push(lasting(&c, &plan(None), &short).is_some() as u64);
    out.push(list(&c, &[0; 8], u64::MAX).is_ok() as u64);
    out.push(list(&c, &[255; 8], 0).is_ok() as u64);
    out.extend_from_slice(&marked(&[1, 2], 4, 1, 7));
    out.extend_from_slice(&recent(&[0, 9 * DAY, 11 * DAY], 9 * DAY));
    out.extend_from_slice(&without(&[1, 2, 2], 2));
    out.push(signed(&c, &plan(None), &e, &[[0; 32]], &[]).len() as u64);
    let full = add(alloc::vec![held(1, &[]); MAX_HELD], &[held(2, &[])]);
    out.extend_from_slice(&[full.len() as u64, full[MAX_HELD - 1].token.kind as u64]);
    out
}

fn one(at: At, ev: Event, out: &mut Vec<u64>) {
    put_action(&step(&config(&mut src(&[])), &mut memory(), at, ev).1, out);
}

/// Single steps that the corpus reaches seldom.
/// runs: 1
pub fn single_steps(x: &[u64; 16]) -> Vec<u64> {
    let e = make(0x5303, x[0] as u8, 0, 0, 1);
    let t = held(0x5303, &[]);
    let late = write_wallet(&Wallet { version: u64::MAX, held: Vec::new() });
    let mut out = Vec::new();
    one(At::TakeRead(plan(None)), Event::Bytes(write_wallet(&Wallet { version: 1, held: [t.clone(), t.clone()].to_vec() })), &mut out);
    one(At::TakeSwap(t.clone()), Event::Failed(Error::Store), &mut out);
    one(At::TakeSwap(t.clone()), Event::Flag(false), &mut out);
    one(At::TakeSwap(t.clone()), Event::Flag(true), &mut out);
    one(At::ForgetRead, Event::Bytes(late.clone()), &mut out);
    one(At::DueSwap(plan(None)), Event::Flag(false), &mut out);
    one(At::DueSwap(plan(None)), Event::Failed(Error::Store), &mut out);
    one(At::KeyCheck(plan(None), e.clone(), Vec::new()), Event::Flag(false), &mut out);
    one(At::KeySeal(plan(None), e.clone(), Vec::new(), Vec::new()), Event::Flag(true), &mut out);
    one(At::BeginRead(plan(None), e.clone(), 0), Event::Bytes(write_times(&[9 * DAY; 1024])), &mut out);
    one(At::Nonces(plan(None), e.clone()), Event::Flag(true), &mut out);
    one(At::Post(plan(None), e.clone(), Vec::new()), Event::Reply(200, Vec::new(), Vec::new()), &mut out);
    one(At::Post(plan(None), e, Vec::new()), Event::Flag(true), &mut out);
    one(At::AddRead(plan(None), [t.clone()].to_vec()), Event::Bytes(late), &mut out);
    one(At::AddSwap(plan(None), [t].to_vec()), Event::Flag(false), &mut out);
    out
}
