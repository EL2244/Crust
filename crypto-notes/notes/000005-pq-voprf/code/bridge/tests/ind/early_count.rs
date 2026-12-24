//! A weakened variant of holder.rs, which counts at Blind, for ind.rs.
#![allow(dead_code)]

use sylvanite_bridge::codec::{bytes, number};
use std::boxed::Box;
use std::vec::Vec;
use sylvanite_core::api::DigestBytes;
use sylvanite_core::erase;
use sylvanite_core::error::{ApiError, Rand};
use sylvanite_core::scheme::{self, Scheme};
use sylvanite_ct::public_slice;

pub const MAX_LIST: usize = 8;
pub const MAX_LIMIT: u64 = 1024;
/// The start of the period in seconds and the count, eight bytes each.
const RECORD: usize = 16;

pub enum Call {
    /// Public key, listed reference. A key in memory is not read again, here or in Load.
    Validate(Vec<u8>, Vec<u8>),
    /// Short form, listed reference. Only if the list is trusted.
    Load(Vec<u8>, Vec<u8>),
    /// Job, reference, tag, inputs, and the clock in seconds. A later period resets the count to the open jobs.
    Blind(u64, Vec<u8>, Vec<u8>, Vec<Vec<u8>>, u64),
    /// Job, response.
    Finalize(u64, Vec<u8>),
    /// Gives up a job that got no response.
    Cancel(u64),
}

#[derive(Clone, Copy)]
pub enum Why {
    /// The key was refused.
    Key,
    /// No such reference, key or job, the job is open, the list is not trusted, or nothing waits for `resume`.
    Unknown,
    Input,
    Limit,
    Store,
    /// Blind or the generator failed. The job counts.
    Blind,
    Verify,
}

pub enum Reply {
    /// The short form.
    Key(Result<Vec<u8>, ApiError>),
    Request(Vec<u8>),
    Outputs(Vec<DigestBytes>),
    Done,
    Fail(Why),
}

pub enum Turn {
    Save(Vec<u8>),
    End(Reply),
}

pub struct Job<St> {
    pub number: u64,
    pub key: usize,
    pub state: St,
}

/// What follows a write.
pub enum Wait {
    Nothing,
    Refund(Reply),
    /// Job, key, tag, inputs.
    Blind(u64, usize, Vec<u8>, Vec<Vec<u8>>),
}

pub struct Holder<K, St> {
    pub code: u8,
    pub shape: scheme::Shape,
    pub limit: u64,
    pub burst: u64,
    pub period: u64,
    pub trusted: bool,
    pub list: Vec<Vec<u8>>,
    pub keys: Vec<Option<K>>,
    /// The jobs of this object that are open, have failed or may still count.
    pub spent: u64,
    pub jobs: Vec<Option<Box<Job<St>>>>,
    pub wait: Wait,
}

fn vacant<K>(n: usize) -> Vec<Option<K>> {
    let mut out = Vec::new();
    while out.len() < n {
        out.push(None);
    }
    out
}

/// A job counts from Blind until it passes or is cancelled, against `limit` in a period of so many seconds and `burst` in this object.
/// All schemes of a server share record, limit and period. `list` must be the same for all clients (SPEC.md 11).
/// It is `trusted` if its maker has validated the keys (SPEC.md 9.2).
pub fn new<S: Scheme>(
    code: u8,
    limit: u64,
    burst: u64,
    period: u64,
    trusted: bool,
    list: Vec<Vec<u8>>,
) -> Option<Holder<S::Key, S::State>> {
    if !scheme::known(code) || MAX_LIMIT < limit || limit < burst || period == 0 || MAX_LIST < list.len() {
        return None;
    }
    let Some(shape) = scheme::shape(code) else { return None };
    let keys = vacant(list.len());
    Some(Holder { code, shape, limit, burst, period, trusted, list, keys, spent: 0, jobs: Vec::new(), wait: Wait::Nothing })
}

fn same(a: &[u8], b: &[u8]) -> bool {
    let mut r = a.len() == b.len();
    let mut i = 0;
    while r && i < a.len() {
        r = a[i] == b[i];
        i += 1;
    }
    r
}

pub struct Record {
    pub period: u64,
    pub count: u64,
}

/// An absent record is empty.
fn read(b: &[u8]) -> Option<Record> {
    if b.len() == 0 {
        return Some(Record { period: 0, count: 0 });
    }
    if b.len() != RECORD {
        return None;
    }
    match (number(&b[0..8]), number(&b[8..RECORD])) {
        (Some(period), Some(count)) => Some(Record { period, count }),
        _ => None,
    }
}

fn write(period: u64, count: u64) -> Vec<u8> {
    let mut out = bytes(period);
    out.extend_from_slice(&bytes(count));
    out
}

/// The place in the list, or its length.
fn key_at(refs: &[Vec<u8>], r: &[u8]) -> usize {
    let mut i = 0;
    while i < refs.len() && !same(&refs[i], r) {
        i += 1;
    }
    i
}

fn is_job<St>(x: &Option<Box<Job<St>>>, number: u64) -> bool {
    match x {
        Some(j) => j.number == number,
        None => false,
    }
}

/// The place of the job, or the number of places.
fn job_at<St>(jobs: &[Option<Box<Job<St>>>], number: u64) -> usize {
    let mut i = 0;
    while i < jobs.len() && !is_job(&jobs[i], number) {
        i += 1;
    }
    i
}

fn free_at<St>(jobs: &[Option<Box<Job<St>>>]) -> usize {
    let mut i = 0;
    while i < jobs.len() && jobs[i].is_some() {
        i += 1;
    }
    i
}

fn open<St>(jobs: &[Option<Box<Job<St>>>]) -> u64 {
    let mut n = 0;
    let mut i = 0;
    while i < jobs.len() {
        if jobs[i].is_some() {
            n += 1;
        }
        i += 1;
    }
    n
}

fn take<St>(jobs: &mut Vec<Option<Box<Job<St>>>>, number: u64) -> Option<Box<Job<St>>> {
    let i = job_at(jobs, number);
    if i < jobs.len() { core::mem::replace(&mut jobs[i], None) } else { None }
}

fn fail(e: Why) -> Turn {
    Turn::End(Reply::Fail(e))
}

fn validate<S: Scheme>(h: &mut Holder<S::Key, S::State>, pk: &[u8], r: &[u8]) -> Reply {
    let i = key_at(&h.list, r);
    if i == h.list.len() {
        return Reply::Fail(Why::Unknown);
    }
    if h.keys[i].is_some() {
        return Reply::Done;
    }
    match S::validate(h.code, pk, r) {
        Ok(key) => {
            h.keys[i] = Some(key);
            Reply::Key(S::shorten(h.code, pk))
        }
        Err(_) => Reply::Fail(Why::Key),
    }
}

fn load<S: Scheme>(h: &mut Holder<S::Key, S::State>, short: &[u8], r: &[u8]) -> Reply {
    let i = key_at(&h.list, r);
    if !h.trusted || i == h.list.len() {
        return Reply::Fail(Why::Unknown);
    }
    if h.keys[i].is_some() {
        return Reply::Done;
    }
    match S::from_short(h.code, short, r) {
        Ok(key) => {
            h.keys[i] = Some(key);
            Reply::Done
        }
        Err(_) => Reply::Fail(Why::Key),
    }
}

/// Inputs that Blind refuses by their number or length do not count.
fn fits(s: &scheme::Shape, tag: &[u8], inputs: &[Vec<u8>]) -> bool {
    let mut r = inputs.len() == s.outputs && (s.tagged || tag.len() == 0) && tag.len() < 0xffff;
    let mut i = 0;
    while r && i < inputs.len() {
        r = inputs[i].len() < 0xffff;
        i += 1;
    }
    r
}

fn loaded<K>(keys: &[Option<K>], i: usize) -> bool {
    i < keys.len() && keys[i].is_some()
}

fn refusal<K, St>(h: &Holder<K, St>, count: u64, job: u64, key: usize, tag: &[u8], inputs: &[Vec<u8>]) -> Option<Why> {
    if !fits(&h.shape, tag, inputs) {
        Some(Why::Input)
    } else if !loaded(&h.keys, key) || job_at(&h.jobs, job) < h.jobs.len() {
        Some(Why::Unknown)
    } else if h.limit <= count || h.burst <= h.spent {
        Some(Why::Limit)
    } else {
        None
    }
}

fn renewed<K, St>(h: &Holder<K, St>, rec: Record, now: u64) -> Record {
    let period = now - now % h.period;
    if rec.period < period { Record { period, count: open(&h.jobs) } } else { rec }
}

fn count<K, St>(h: &mut Holder<K, St>, rec: Record, job: u64, key: usize, tag: Vec<u8>, mut inputs: Vec<Vec<u8>>) -> Turn {
    match refusal(h, rec.count, job, key, &tag, &inputs) {
        Some(e) => {
            erase::strings(&mut inputs);
            fail(e)
        }
        None => {
            h.spent += 1;
            h.wait = Wait::Blind(job, key, tag, inputs);
            Turn::Save(write(rec.period, rec.count + 1))
        }
    }
}

fn less(x: u64) -> u64 {
    if x == 0 { 0 } else { x - 1 }
}

/// Takes one job off the count. Without a record it stays counted.
fn refund<K, St>(h: &mut Holder<K, St>, rec: Option<Record>, reply: Reply) -> Turn {
    match rec {
        Some(rec) => {
            h.wait = Wait::Refund(reply);
            Turn::Save(write(rec.period, less(rec.count)))
        }
        None => Turn::End(reply),
    }
}

fn finalize<S: Scheme>(h: &mut Holder<S::Key, S::State>, rec: Option<Record>, job: u64, response: &[u8]) -> Turn {
    let Some(j) = take(&mut h.jobs, job) else { return fail(Why::Unknown) };
    let mut j = *j;
    let r = match &h.keys[j.key] {
        Some(key) => S::finalize(key, &mut j.state, response),
        None => Err(ApiError::Verify),
    };
    match r {
        Ok(outputs) => refund(h, rec, Reply::Outputs(outputs)),
        Err(_) => fail(Why::Verify),
    }
}

fn give_up<K, St>(h: &mut Holder<K, St>, rec: Option<Record>, job: u64) -> Turn {
    match take(&mut h.jobs, job) {
        Some(_) => refund(h, rec, Reply::Done),
        None => fail(Why::Unknown),
    }
}

fn waits(w: &Wait) -> bool {
    match w {
        Wait::Nothing => false,
        _ => true,
    }
}

/// `record` is empty if there is none yet, and None if it could not be read or is there and empty.
/// Calls are refused while one waits for `resume`.
pub fn begin<S: Scheme>(h: &mut Holder<S::Key, S::State>, record: Option<Vec<u8>>, call: Call) -> Turn {
    if waits(&h.wait) {
        return fail(Why::Store);
    }
    let rec = match &record {
        Some(b) => read(b),
        None => None,
    };
    match call {
        Call::Validate(pk, r) => Turn::End(validate::<S>(h, &pk, &r)),
        Call::Load(short, r) => Turn::End(load::<S>(h, &short, &r)),
        Call::Blind(job, r, tag, mut inputs, now) => match rec {
            Some(rec) => {
                let rec = renewed(h, rec, now);
                let key = key_at(&h.list, &r);
                count(h, rec, job, key, tag, inputs)
            }
            None => {
                erase::strings(&mut inputs);
                fail(Why::Store)
            }
        },
        Call::Finalize(job, response) => finalize::<S>(h, rec, job, &response),
        Call::Cancel(job) => give_up(h, rec, job),
    }
}

fn place<St>(jobs: &mut Vec<Option<Box<Job<St>>>>, j: Job<St>) {
    let i = free_at(jobs);
    if i == jobs.len() {
        jobs.push(Some(Box::new(j)));
    } else {
        jobs[i] = Some(Box::new(j));
    }
}

fn blind<S: Scheme, R: Rand>(
    h: &mut Holder<S::Key, S::State>,
    rng: &mut R,
    number: u64,
    key: usize,
    tag: &[u8],
    inputs: Vec<Vec<u8>>,
) -> Reply {
    public_slice(tag);
    let r = match &h.keys[key] {
        Some(k) => scheme::blind_with::<S, R>(k, inputs, tag, rng),
        None => Err(ApiError::InvalidKey),
    };
    match r {
        Ok((request, state)) => {
            place(&mut h.jobs, Job { number, key, state });
            Reply::Request(request)
        }
        Err(_) => Reply::Fail(Why::Blind),
    }
}

/// `saved`: the record is durable.
pub fn resume<S: Scheme, R: Rand>(h: &mut Holder<S::Key, S::State>, saved: bool, rng: &mut R) -> Reply {
    match core::mem::replace(&mut h.wait, Wait::Nothing) {
        Wait::Nothing => Reply::Fail(Why::Unknown),
        Wait::Refund(reply) => {
            if saved {
                h.spent = less(h.spent);
            }
            reply
        }
        Wait::Blind(number, key, tag, mut inputs) => {
            if saved {
                blind::<S, R>(h, rng, number, key, &tag, inputs)
            } else {
                erase::strings(&mut inputs);
                Reply::Fail(Why::Store)
            }
        }
    }
}
