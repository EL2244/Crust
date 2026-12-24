//! The codec, the table, the operations and the holder.
use sylvanite_core::params::{DIGEST_BYTES, REF_LEN};
use crate::codec::*;
use crate::handles::*;
use crate::holder;
use crate::ops::*;
use alloc::vec::Vec;
use sylvanite_core::error::{ApiError, Rand};
use sylvanite_core::scheme::{self, Plain, Scheme};

/// Fails when `left` is used up; every draw is `short` bytes too short.
pub struct Tape {
    pub next: u8,
    pub left: usize,
    pub short: usize,
}

impl Rand for Tape {
    fn draw(&mut self, n: usize) -> Option<Vec<u8>> {
        if self.left == 0 {
            return None;
        }
        self.left -= 1;
        let mut out = Vec::new();
        let mut i = self.short;
        while i < n {
            self.next = self.next.wrapping_mul(5).wrapping_add(17);
            out.push(self.next);
            i += 1;
        }
        Some(out)
    }
}

fn sum(b: &[u8]) -> u64 {
    let mut s = b.len() as u64;
    let mut i = 0;
    while i < b.len() {
        s = s.wrapping_mul(31).wrapping_add(b[i] as u64);
        i += 1;
    }
    s
}

fn spread(x: &[u64; 16], n: usize) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < n {
        out.push((x[1 + i / 8] >> (8 * (i % 8))) as u8);
        i += 1;
    }
    out
}

fn sums(l: &[Vec<u8>]) -> u64 {
    let mut s = l.len() as u64;
    let mut i = 0;
    while i < l.len() {
        s = s.wrapping_mul(33).wrapping_add(sum(&l[i]));
        i += 1;
    }
    s
}

fn told(r: &Reply) -> u64 {
    match r {
        Ok(b) => sums(b),
        Err(Fail::Malformed) => 1,
        Err(Fail::Unsupported) => 2,
        Err(Fail::Full) => 3,
        Err(Fail::Oprf(_)) => 4,
    }
}

pub fn codec_any(x: &[u64; 16]) -> Vec<u64> {
    let mut out = Vec::new();
    match number(&spread(x, (x[0] % 10) as usize)) {
        Some(n) => out.push(n),
        None => out.push(7),
    }
    out.push(sum(&bytes(x[2])));
    out
}

fn seen(t: &Table<u64>, h: u64) -> u64 {
    match t.get(h) {
        Some(v) => *v,
        None => 0,
    }
}

pub fn table_any(x: &[u64; 16]) -> Vec<u64> {
    let mut t: Table<u64> = Table::new();
    let mut out = Vec::new();
    let mut i = 0;
    while i < 16 {
        let h = (x[i] % 4) * SLOTS + (x[i] >> 2) % 3;
        if x[i] % 3 == 0 {
            match t.take(h) {
                Some(v) => out.push(*v),
                None => out.push(0),
            }
        } else {
            match t.add(i as u64 + 1) {
                Some(v) => out.push(v),
                None => out.push(0),
            }
        }
        out.push(seen(&t, h) + seen(&t, x[i]));
        i += 1;
    }
    out
}

pub fn names_any(x: &[u64; 16]) -> Vec<u64> {
    let code = x[0] as u8;
    let mut out = Vec::new();
    let mut text = scheme::name(code);
    if x[1] % 2 == 0 {
        text[0] |= 32;
    }
    if x[1] % 5 == 0 {
        text[1] = x[2] as u8;
    }
    match scheme::code_of(&text) {
        Some(c) => out.push(c as u64),
        None => out.push(999),
    }
    match scheme::shape(code % 64) {
        Some(s) => {
            let t = s.clone();
            out.push((t.outputs + t.key_ref + t.max_public_key + t.min_request + t.max_request + t.response) as u64);
            out.push(t.tagged as u64 + 2 * t.verifiable as u64 + t.parameters[0] % 1000);
        }
        None => out.push(0),
    }
    out
}

fn l1(a: &[u8]) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    out.push(a.to_vec());
    out
}

fn l2(a: &[u8], b: &[u8]) -> Vec<Vec<u8>> {
    let mut out = l1(a);
    out.push(b.to_vec());
    out
}

fn l3(a: &[u8], b: &[u8], c: &[u8]) -> Vec<Vec<u8>> {
    let mut out = l2(a, b);
    out.push(c.to_vec());
    out
}

fn parts(r: Reply, out: &mut Vec<u64>) -> Vec<Vec<u8>> {
    out.push(told(&r));
    let Ok(b) = r else { panic!() };
    b
}

/// Every operation on one argument list, which fits few of them or none.
fn refused<S: Scheme>(t: &mut Objects<S, u8>, r: &mut Tape, a: &[Vec<u8>], out: &mut Vec<u64>) {
    out.push(told(&shape(a)));
    out.push(told(&validate::<S, u8>(t, a)));
    out.push(told(&blind::<S, Tape, u8>(t, r, a)));
    out.push(told(&generate::<S, Tape>(r, a)));
    out.push(told(&server::<S, u8>(t, a)));
    out.push(told(&blind_evaluate::<S, u8>(t, a)));
    out.push(told(&evaluator::<S, u8>(t, a)));
    out.push(told(&evaluate::<S, u8>(t, a)));
    out.push(told(&finalize::<S, u8>(t, a)));
    out.push(told(&free(t, a)));
}

fn wrong<S: Scheme>(t: &mut Objects<S, u8>, name: &[u8], h: &[u8], out: &mut Vec<u64>) {
    let mut r = Tape { next: 1, left: 0, short: 0 };
    refused::<S>(t, &mut r, &Vec::new(), out);
    refused::<S>(t, &mut r, &l1(name), out);
    refused::<S>(t, &mut r, &l1(&[88]), out);
    refused::<S>(t, &mut r, &l2(&[88], &[88]), out);
    refused::<S>(t, &mut r, &l2(name, &[88]), out);
    refused::<S>(t, &mut r, &l3(&[88], &[88], &[88]), out);
    refused::<S>(t, &mut r, &l3(name, &[88], &[88]), out);
    refused::<S>(t, &mut r, &l3(h, &[88], &[88]), out);
    let mut short = Tape { next: 1, left: 9, short: 1 };
    refused::<S>(t, &mut short, &l3(h, &[], &[88]), out);
    refused::<S>(t, &mut short, &l1(name), out);
}

fn whole<S: Scheme>(name: &[u8], seed: u8) -> Vec<u64> {
    let mut out = Vec::new();
    let mut t: Objects<S, u8> = Table::new();
    let mut r = Tape { next: seed, left: 99, short: 0 };
    let keys = parts(generate::<S, Tape>(&mut r, &l1(name)), &mut out);
    let srv = parts(server::<S, u8>(&mut t, &l2(name, &keys[0])), &mut out);
    let ev = parts(evaluator::<S, u8>(&mut t, &l2(name, &srv[2])), &mut out);
    let key = parts(validate::<S, u8>(&mut t, &l3(name, &keys[1], &srv[1])), &mut out);
    let b = parts(blind::<S, Tape, u8>(&mut t, &mut r, &l3(&key[0], &[], &[7])), &mut out);
    let resp = parts(blind_evaluate::<S, u8>(&t, &l3(&srv[0], &[], &b[0])), &mut out);
    out.push(told(&finalize::<S, u8>(&mut t, &l2(&b[1], &resp[0]))));
    out.push(told(&finalize::<S, u8>(&mut t, &l2(&b[1], &resp[0]))));
    out.push(told(&evaluate::<S, u8>(&t, &l3(&ev[0], &[], &[7]))));
    let c = parts(blind::<S, Tape, u8>(&mut t, &mut r, &l3(&key[0], &[], &[8])), &mut out);
    out.push(told(&finalize::<S, u8>(&mut t, &l2(&c[1], &[1]))));
    let d = parts(blind::<S, Tape, u8>(&mut t, &mut r, &l3(&key[0], &[], &[9])), &mut out);
    wrong::<S>(&mut t, name, &key[0], &mut out);
    wrong::<S>(&mut t, name, &srv[0], &mut out);
    wrong::<S>(&mut t, name, &ev[0], &mut out);
    wrong::<S>(&mut t, name, &d[1], &mut out);
    out.push(told(&free(&mut t, &l1(&key[0]))));
    out.push(told(&finalize::<S, u8>(&mut t, &l2(&d[1], &resp[0]))));
    out.push(told(&finalize::<S, u8>(&mut t, &l2(&srv[0], &resp[0]))));
    out
}

/// runs: 1
pub fn fast_module_plain(x: &[u64; 16]) -> Vec<u64> {
    whole::<Plain>(&[80, 49, 57, 50, 84], x[0] as u8)
}

/// A scheme that costs nothing: keys are their own references, and responses repeat requests.
struct Echo;

fn long(b: &[u8], e: ApiError) -> Result<Vec<u8>, ApiError> {
    if b.len() > 1 { Ok(b.to_vec()) } else { Err(e) }
}

impl Scheme for Echo {
    type Key = Vec<u8>;
    type State = Vec<u8>;
    type Secret = Vec<u8>;
    type Eval = Vec<u8>;
    fn validate(_code: u8, pk: &[u8], _key_ref: &[u8]) -> Result<Vec<u8>, ApiError> { long(pk, ApiError::InvalidKey) }
    fn shorten(_code: u8, pk: &[u8]) -> Result<Vec<u8>, ApiError> { long(pk, ApiError::InvalidKey) }
    fn from_short(_code: u8, short: &[u8], _validated: &[u8]) -> Result<Vec<u8>, ApiError> { long(short, ApiError::InvalidKey) }
    fn blind_coins(_key: &Vec<u8>) -> usize { 2 }
    fn blind(_key: &Vec<u8>, _inputs: Vec<Vec<u8>>, _info: &[u8], coins: &[u8]) -> Result<(Vec<u8>, Vec<u8>), ApiError> {
        if coins.len() == 2 { Ok((coins.to_vec(), coins.to_vec())) } else { Err(ApiError::Rng) }
    }
    fn finalize(_key: &Vec<u8>, state: &mut Vec<u8>, response: &[u8]) -> Result<Vec<[u8; DIGEST_BYTES]>, ApiError> {
        if response.len() == 2 { Ok(alloc::vec![[state[0] & 7; DIGEST_BYTES]; 2]) } else { Err(ApiError::Verify) }
    }
    fn generate_coins(_code: u8) -> usize { 2 }
    fn generate(_code: u8, coins: &[u8]) -> Result<(Vec<u8>, Vec<u8>), ApiError> { Echo::blind(&Vec::new(), Vec::new(), &[], coins) }
    fn load(_code: u8, sk: &[u8]) -> Result<Vec<u8>, ApiError> { long(sk, ApiError::Deserialize) }
    fn secret_ref(key: &Vec<u8>) -> Vec<u8> { key.clone() }
    fn secret_bytes(key: &Vec<u8>) -> Vec<u8> { key.clone() }
    fn evaluation_key(key: &Vec<u8>) -> Vec<u8> { key.clone() }
    fn blind_evaluate(_key: &Vec<u8>, request: &[u8], _info: &[u8]) -> Result<Vec<u8>, ApiError> {
        long(request, ApiError::InvalidRequest)
    }
    fn evaluator(_code: u8, ek: &[u8]) -> Result<Vec<u8>, ApiError> { long(ek, ApiError::Deserialize) }
    fn eval_ref(key: &Vec<u8>) -> Vec<u8> { key.clone() }
    fn evaluate(_key: &Vec<u8>, input: &[u8], info: &[u8]) -> Result<[u8; DIGEST_BYTES], ApiError> {
        if info.len() == 0 { Ok([input[0]; DIGEST_BYTES]) } else { Err(ApiError::InvalidInput) }
    }
    fn verify(_key: &Vec<u8>, _input: &[u8], _info: &[u8], _output: &[u8]) -> bool { false }
}

/// runs: 2
pub fn module_echo(x: &[u64; 16]) -> Vec<u64> {
    let name = [80, 49, 57, 50, 84];
    let mut out = whole::<Echo>(&name, x[0] as u8);
    out.push(told(&shape(&l1(&name[..4]))));
    let mut t: Objects<Echo, u8> = Table::new();
    let key = parts(validate::<Echo, u8>(&mut t, &l3(&name, &name, &name)), &mut out);
    out.push(told(&free(&mut t, &l1(&[9; 8]))));
    crate::handles::cosim::exhaust(&mut t);
    let mut r = Tape { next: 1, left: 9, short: 0 };
    refused::<Echo>(&mut t, &mut r, &l3(&name, &name, &name), &mut out);
    refused::<Echo>(&mut t, &mut r, &l2(&name, &name), &mut out);
    out.push(told(&blind::<Echo, Tape, u8>(&mut t, &mut r, &l2(&key[0], &name))));
    out
}

fn why(e: &holder::Why) -> u64 {
    match e {
        holder::Why::Key => 1,
        holder::Why::Unknown => 2,
        holder::Why::Input => 3,
        holder::Why::Limit => 4,
        holder::Why::Store => 6,
        holder::Why::Blind => 7,
        holder::Why::Verify => 8,
    }
}

/// A number for the reply, and the string in it.
fn heard(r: holder::Reply, out: &mut Vec<u64>) -> Vec<u8> {
    match r {
        holder::Reply::Key(Ok(s)) => {
            out.push(sum(&s));
            s
        }
        holder::Reply::Key(Err(_)) => {
            out.push(20);
            Vec::new()
        }
        holder::Reply::Request(q) => {
            out.push(sum(&q));
            q
        }
        holder::Reply::Outputs(y) => {
            out.push(y.len() as u64 + sum(&y[0]));
            Vec::new()
        }
        holder::Reply::Done => {
            out.push(21);
            Vec::new()
        }
        holder::Reply::Fail(e) => {
            out.push(why(&e));
            Vec::new()
        }
    }
}

/// One call. Fault 1: no record; 2, 4: the first or second write fails; 3, 5: it fails after taking effect.
fn visit<S: Scheme>(
    h: &mut holder::Holder<S::Key, S::State>,
    rec: &mut Vec<u8>,
    r: &mut Tape,
    fault: u64,
    c: holder::Call,
    out: &mut Vec<u64>,
) -> Vec<u8> {
    let seen = if fault == 1 { None } else { Some(rec.clone()) };
    match holder::begin::<S, Tape>(h, seen, c, r) {
        holder::Turn::End(x) => heard(x, out),
        holder::Turn::Save(b) => {
            out.push(sum(&b));
            if fault != 2 {
                *rec = b;
            }
            match holder::resume::<S>(h, fault != 2 && fault != 3) {
                holder::Turn::End(x) => heard(x, out),
                holder::Turn::Save(b) => {
                    out.push(sum(&b));
                    if fault != 4 {
                        *rec = b;
                    }
                    ended(holder::resume::<S>(h, fault < 4), out)
                }
            }
        }
    }
}

fn ended(t: holder::Turn, out: &mut Vec<u64>) -> Vec<u8> {
    match t {
        holder::Turn::End(x) => heard(x, out),
        holder::Turn::Save(b) => b,
    }
}

pub fn fresh<S: Scheme>(code: u8, limit: u64, burst: u64, trusted: bool, list: Vec<Vec<u8>>) -> holder::Holder<S::Key, S::State> {
    let Some(h) = holder::new::<S>(code, limit, burst, 100, trusted, &list) else { panic!() };
    h
}

fn listed() -> Vec<Vec<u8>> {
    l2(&[0; REF_LEN], &[1; REF_LEN])
}

fn filled(b: u8, n: usize) -> Vec<u8> {
    alloc::vec![b; n]
}

fn ask(job: u64, tag: usize, n: usize, len: usize, now: u64) -> holder::Call {
    let mut xs = Vec::new();
    let mut i = 0;
    while i < n {
        xs.push(filled(3, len));
        i += 1;
    }
    holder::Call::Blind(job, filled(1, tag), xs, now)
}

fn any_call(w: u64) -> holder::Call {
    let job = (w >> 16) % 3;
    let k = w % 10;
    if k == 0 {
        holder::Call::Validate(filled(1, 1 + (w >> 20) as usize % 3))
    } else if k == 1 {
        holder::Call::Load(filled(1, 1 + (w >> 20) as usize % 3))
    } else if k < 5 {
        ask(job, (w >> 20) as usize % 2, 1, 2, (w >> 22) % 400)
    } else if k < 9 {
        holder::Call::Finalize(job, filled(1, 1 + (w >> 20) as usize % 3), (w >> 22) % 400)
    } else {
        holder::Call::Cancel(job)
    }
}

/// Two objects on one record.
pub fn holder_any(x: &[u64; 16]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut h = fresh::<Echo>(2, 2 + x[0] % 3, 1 + x[1] % 2, x[2] % 2 == 0, listed());
    let mut g = fresh::<Echo>(2, 2 + x[0] % 3, 1 + x[1] % 2, x[2] % 2 == 0, listed());
    let mut rec = Vec::new();
    let mut r = Tape { next: x[0] as u8, left: (x[0] >> 8) as usize % 19, short: 0 };
    visit::<Echo>(&mut h, &mut rec, &mut r, 0, holder::Call::Validate(filled(1, 2)), &mut out);
    visit::<Echo>(&mut g, &mut rec, &mut r, 0, holder::Call::Validate(filled(1, 2)), &mut out);
    let mut i = 0;
    while i < 64 {
        let w = x[i % 16].rotate_left(7 * (i / 16) as u32);
        let fault = if (w >> 32) % 3 == 0 { (w >> 34) % 6 } else { 0 };
        if (w >> 45) % 2 == 0 {
            visit::<Echo>(&mut h, &mut rec, &mut r, fault, any_call(w), &mut out);
        } else {
            visit::<Echo>(&mut g, &mut rec, &mut r, fault, any_call(w), &mut out);
        }
        if (w >> 40) % 19 == 0 {
            h = fresh::<Echo>(2, 2 + x[0] % 3, 1 + x[1] % 2, x[2] % 2 == 0, listed());
        }
        i += 1;
    }
    out
}

/// Every call under every fault, on a holder with a key and job 0 open. The call names job 1, 2 or 0.
/// runs: 1
pub fn holder_faults(x: &[u64; 16]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut w = 0;
    while w < 180 {
        let mut h = fresh::<Echo>(2, 2, 2, true, listed());
        let mut rec = Vec::new();
        let mut r = Tape { next: x[0] as u8, left: 2 - (w / 60 % 2) as usize, short: 0 };
        visit::<Echo>(&mut h, &mut rec, &mut r, 0, holder::Call::Validate(filled(1, 2)), &mut out);
        visit::<Echo>(&mut h, &mut rec, &mut r, 0, ask(0, 0, 1, 2, 0), &mut out);
        let c = any_call(w % 10 + 65536 * [0, 10, 5][(w / 60) as usize] + 0x10_0000 * 250);
        visit::<Echo>(&mut h, &mut rec, &mut r, w / 10 % 6, c, &mut out);
        visit::<Echo>(&mut h, &mut rec, &mut r, 0, ask(2, 1, 1, 2, 100 * (w % 2)), &mut out);
        visit::<Echo>(&mut h, &mut rec, &mut r, 0, holder::Call::Finalize(0, filled(1, 1 + w as usize % 2), 0), &mut out);
        w += 1;
    }
    out
}

/// Settings, records and inputs that are refused, and keys and jobs that are gone.
/// runs: 1
pub fn holder_edges(x: &[u64; 16]) -> Vec<u64> {
    let mut out = Vec::new();
    out.push(holder::new::<Echo>(9, 1, 1, 1, true, &listed()).is_some() as u64);
    out.push(holder::new::<Echo>(3, 1025, 1, 1, true, &listed()).is_some() as u64);
    out.push(holder::new::<Echo>(3, 1, 2, 1, true, &listed()).is_some() as u64);
    out.push(holder::new::<Echo>(3, 1, 1, 0, true, &listed()).is_some() as u64);
    out.push(holder::new::<Echo>(3, 1, 1, 1, true, &Vec::new()).is_some() as u64);
    let mut h = fresh::<Echo>(3, 9, 9, false, listed());
    let mut r = Tape { next: x[0] as u8, left: 99, short: 0 };
    ended(holder::resume::<Echo>(&mut h, true), &mut out);
    let mut rec = Vec::new();
    visit::<Echo>(&mut h, &mut rec, &mut r, 0, ask(0, 0, 1, 2, 0), &mut out);
    visit::<Echo>(&mut h, &mut rec, &mut r, 0, holder::Call::Load(filled(1, 2)), &mut out);
    visit::<Echo>(&mut h, &mut rec, &mut r, 0, holder::Call::Validate(filled(1, 1)), &mut out);
    visit::<Echo>(&mut h, &mut rec, &mut r, 0, holder::Call::Validate(filled(1, 2)), &mut out);
    visit::<Echo>(&mut h, &mut filled(0, 15), &mut r, 0, ask(0, 0, 1, 2, 0), &mut out);
    visit::<Echo>(&mut h, &mut filled(9, 16), &mut r, 0, ask(0, 0, 1, 2, 0), &mut out);
    visit::<Echo>(&mut h, &mut rec, &mut r, 0, ask(0, 1, 1, 2, 0), &mut out);
    visit::<Echo>(&mut h, &mut rec, &mut r, 0, ask(0, 0, 2, 2, 0), &mut out);
    visit::<Echo>(&mut h, &mut rec, &mut r, 0, ask(0, 0, 1, 0xffff, 0), &mut out);
    let mut t = fresh::<Echo>(2, 1, 1, true, listed());
    visit::<Echo>(&mut t, &mut rec, &mut r, 0, ask(0, 0xffff, 1, 2, 0), &mut out);
    visit::<Echo>(&mut t, &mut rec, &mut r, 0, holder::Call::Load(filled(1, 1)), &mut out);
    visit::<Echo>(&mut t, &mut rec, &mut r, 0, holder::Call::Load(filled(1, 2)), &mut out);
    visit::<Echo>(&mut t, &mut rec, &mut r, 0, holder::Call::Load(filled(1, 2)), &mut out);
    let mut i = 0;
    while i < 65 {
        visit::<Echo>(&mut h, &mut rec, &mut r, 0, ask(i, 0, 1, 2, 0), &mut out);
        i += 1;
    }
    visit::<Echo>(&mut h, &mut filled(9, 16), &mut r, 0, holder::Call::Finalize(2, filled(1, 2), 0), &mut out);
    let _ = holder::begin::<Echo, Tape>(&mut h, Some(rec.clone()), holder::Call::Finalize(2, filled(1, 2), 0), &mut r);
    visit::<Echo>(&mut h, &mut rec, &mut r, 0, holder::Call::Cancel(3), &mut out);
    h.jobs[2] = None;
    ended(holder::resume::<Echo>(&mut h, true), &mut out);
    let _ = holder::begin::<Echo, Tape>(&mut h, Some(rec.clone()), holder::Call::Finalize(3, filled(1, 2), 0), &mut r);
    ended(holder::resume::<Echo>(&mut h, true), &mut out);
    ended(holder::resume::<Echo>(&mut h, true), &mut out);
    h.key = None;
    visit::<Echo>(&mut h, &mut rec, &mut r, 0, holder::Call::Finalize(4, filled(1, 2), 0), &mut out);
    out
}

fn held<S: Scheme>(code: u8, seed: u8) -> Vec<u64> {
    let mut out = Vec::new();
    let mut r = Tape { next: seed, left: 99, short: 0 };
    let Ok((sk, pk)) = scheme::generate_with::<S, Tape>(code, &mut r) else { panic!() };
    let kref = S::secret_ref(&sk);
    let mut h = fresh::<S>(code, 1, 1, true, l1(&kref));
    let mut rec = Vec::new();
    let short = visit::<S>(&mut h, &mut rec, &mut r, 0, holder::Call::Validate(pk), &mut out);
    h = fresh::<S>(code, 1, 1, true, l1(&kref));
    visit::<S>(&mut h, &mut rec, &mut r, 0, holder::Call::Load(short), &mut out);
    let q = visit::<S>(&mut h, &mut rec, &mut r, 0, holder::Call::Blind(5, Vec::new(), l1(&[7]), 0), &mut out);
    let Ok(a) = S::blind_evaluate(&sk, &q, &[]) else { panic!() };
    visit::<S>(&mut h, &mut rec, &mut r, 0, holder::Call::Finalize(5, a.clone(), 0), &mut out);
    visit::<S>(&mut h, &mut rec, &mut r, 0, holder::Call::Blind(6, Vec::new(), l1(&[8]), 0), &mut out);
    visit::<S>(&mut h, &mut rec, &mut r, 0, holder::Call::Finalize(6, Vec::new(), 0), &mut out);
    visit::<S>(&mut h, &mut rec, &mut r, 0, holder::Call::Blind(7, Vec::new(), l1(&[9]), 0), &mut out);
    out
}

/// runs: 1
pub fn fast_holder(x: &[u64; 16]) -> Vec<u64> {
    held::<Plain>(2, x[0] as u8)
}
