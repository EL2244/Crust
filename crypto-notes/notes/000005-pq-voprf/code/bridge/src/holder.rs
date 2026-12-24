//! A client for one server and scheme: the first key of a list, open jobs and the limit of SPEC.md 10.4.
//! The count goes up before a response is checked, and down again if it passes. Objects share a record, and show of
//! each other only whether the limit is reached; each adds at most `burst` a period. The caller passes each call to
//! `begin`, for Blind and Finalize with the record as read. On each `Save` it writes the record and calls `resume`.
//! Only Finalize writes, and the caller locks the record from its read to its end.
//! The record, one per server, must be protected: not read, written, rolled back or erased by others, and
//! replaced atomically. The clock is trusted: each later period gives a new limit, and a reading far ahead stops
//! that until then. Freed memory is the allocator's to erase.

use crate::codec::{bytes, number};
use alloc::boxed::Box;
use alloc::vec::Vec;
use sylvanite_core::api::DigestBytes;
use sylvanite_core::erase;
use sylvanite_core::error::{ApiError, Rand};
use sylvanite_core::scheme::{self, Scheme};
use sylvanite_ct::public_slice;

pub const MAX_LIMIT: u64 = 1024;
pub const MAX_JOBS: u64 = 64;
/// The start of the period in seconds and the count, eight bytes each.
const RECORD: usize = 16;

pub enum Call {
    /// The public key. A key in memory is not read again, here or in Load.
    Validate(Vec<u8>),
    /// The short form. Only if the list is trusted.
    Load(Vec<u8>),
    /// Job, tag, inputs, and the clock in seconds. A later period resets the count.
    Blind(u64, Vec<u8>, Vec<Vec<u8>>, u64),
    /// Job, response, clock.
    Finalize(u64, Vec<u8>, u64),
    /// Gives up a job that got no response.
    Cancel(u64),
}

#[derive(Clone, Copy)]
pub enum Why {
    /// The key was refused.
    Key,
    /// No key, no such job, the job is open, the list is not trusted, or nothing waits for `resume`.
    Unknown,
    Input,
    /// The limit or the burst is reached, or too many jobs are open. A job stays open.
    Limit,
    /// The record was not read or not written, or a call waits for `resume`. A job stays open.
    Store,
    /// Blind or the generator failed.
    Blind,
    Verify,
}

pub enum Reply {
    /// The short form, if the list is trusted.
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
    pub state: St,
}

/// What follows a write.
pub enum Wait {
    Nothing,
    /// Job, response, and the record to restore.
    Check(u64, Vec<u8>, Vec<u8>),
    Refund(Vec<DigestBytes>),
}

pub struct Holder<K, St> {
    pub code: u8,
    pub shape: scheme::Shape,
    pub limit: u64,
    pub burst: u64,
    pub period: u64,
    pub trusted: bool,
    pub key_ref: Vec<u8>,
    pub key: Option<K>,
    /// The period last seen, and what this object may have added to its count.
    pub era: u64,
    pub spent: u64,
    pub jobs: Vec<Option<Box<Job<St>>>>,
    pub wait: Wait,
}

/// At most `limit` responses fail in a period of so many seconds, and `burst` in this object.
/// All schemes of a server share record, limit and period. `list` must be the same for all clients (SPEC.md 11), with
/// the key to use first. It is `trusted` if its maker has validated the keys (SPEC.md 9.2).
pub fn new<S: Scheme>(
    code: u8,
    limit: u64,
    burst: u64,
    period: u64,
    trusted: bool,
    list: &[Vec<u8>],
) -> Option<Holder<S::Key, S::State>> {
    if MAX_LIMIT < limit || limit < burst || period == 0 || list.len() == 0 {
        return None;
    }
    let Some(shape) = scheme::shape(code) else { return None };
    let key_ref = list[0].clone();
    Some(Holder { code, shape, limit, burst, period, trusted, key_ref, key: None, era: 0, spent: 0, jobs: Vec::new(), wait: Wait::Nothing })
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

fn validate<S: Scheme>(h: &mut Holder<S::Key, S::State>, pk: &[u8]) -> Reply {
    if h.key.is_some() {
        return Reply::Done;
    }
    match S::validate(h.code, pk, &h.key_ref) {
        Ok(key) => {
            h.key = Some(key);
            if h.trusted { Reply::Key(S::shorten(h.code, pk)) } else { Reply::Done }
        }
        Err(_) => Reply::Fail(Why::Key),
    }
}

fn load<S: Scheme>(h: &mut Holder<S::Key, S::State>, short: &[u8]) -> Reply {
    if !h.trusted {
        return Reply::Fail(Why::Unknown);
    }
    if h.key.is_some() {
        return Reply::Done;
    }
    match S::from_short(h.code, short, &h.key_ref) {
        Ok(key) => {
            h.key = Some(key);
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

fn spent<K, St>(h: &Holder<K, St>, rec: &Record) -> bool {
    h.limit <= rec.count || h.burst <= h.spent
}

fn refusal<K, St>(h: &Holder<K, St>, rec: &Record, job: u64, tag: &[u8], inputs: &[Vec<u8>]) -> Option<Why> {
    if !fits(&h.shape, tag, inputs) {
        Some(Why::Input)
    } else if h.key.is_none() || job_at(&h.jobs, job) < h.jobs.len() {
        Some(Why::Unknown)
    } else if spent(h, rec) || MAX_JOBS <= open(&h.jobs) {
        Some(Why::Limit)
    } else {
        None
    }
}

fn renewed<K, St>(h: &mut Holder<K, St>, rec: Record, now: u64) -> Record {
    let period = now - now % h.period;
    let rec = if rec.period < period { Record { period, count: 0 } } else { rec };
    if h.era < rec.period {
        h.era = rec.period;
        h.spent = 0;
    }
    rec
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
    tag: &[u8],
    inputs: Vec<Vec<u8>>,
) -> Reply {
    public_slice(tag);
    let r = match &h.key {
        Some(k) => scheme::blind_with::<S, R>(k, inputs, tag, rng),
        None => Err(ApiError::InvalidKey),
    };
    match r {
        Ok((request, state)) => {
            place(&mut h.jobs, Job { number, state });
            Reply::Request(request)
        }
        Err(_) => Reply::Fail(Why::Blind),
    }
}

fn start<S: Scheme, R: Rand>(
    h: &mut Holder<S::Key, S::State>,
    rec: Record,
    rng: &mut R,
    job: u64,
    tag: &[u8],
    mut inputs: Vec<Vec<u8>>,
) -> Reply {
    match refusal(h, &rec, job, tag, &inputs) {
        Some(e) => {
            erase::strings(&mut inputs);
            Reply::Fail(e)
        }
        None => blind::<S, R>(h, rng, job, tag, inputs),
    }
}

fn count<K, St>(h: &mut Holder<K, St>, rec: Record, job: u64, response: Vec<u8>) -> Turn {
    if job_at(&h.jobs, job) == h.jobs.len() {
        return fail(Why::Unknown);
    }
    if spent(h, &rec) {
        return fail(Why::Limit);
    }
    h.spent += 1;
    h.wait = Wait::Check(job, response, write(rec.period, rec.count));
    Turn::Save(write(rec.period, rec.count + 1))
}

fn give_up<K, St>(h: &mut Holder<K, St>, job: u64) -> Reply {
    match take(&mut h.jobs, job) {
        Some(_) => Reply::Done,
        None => Reply::Fail(Why::Unknown),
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
pub fn begin<S: Scheme, R: Rand>(h: &mut Holder<S::Key, S::State>, record: Option<Vec<u8>>, call: Call, rng: &mut R) -> Turn {
    if waits(&h.wait) {
        return fail(Why::Store);
    }
    let rec = match &record {
        Some(b) => read(b),
        None => None,
    };
    match call {
        Call::Validate(pk) => Turn::End(validate::<S>(h, &pk)),
        Call::Load(short) => Turn::End(load::<S>(h, &short)),
        Call::Blind(job, tag, mut inputs, now) => match rec {
            Some(rec) => {
                let rec = renewed(h, rec, now);
                Turn::End(start::<S, R>(h, rec, rng, job, &tag, inputs))
            }
            None => {
                erase::strings(&mut inputs);
                fail(Why::Store)
            }
        },
        Call::Finalize(job, response, now) => match rec {
            Some(rec) => {
                let rec = renewed(h, rec, now);
                count(h, rec, job, response)
            }
            None => fail(Why::Store),
        },
        Call::Cancel(job) => Turn::End(give_up(h, job)),
    }
}

fn check<S: Scheme>(h: &mut Holder<S::Key, S::State>, job: u64, response: &[u8], back: Vec<u8>) -> Turn {
    let Some(j) = take(&mut h.jobs, job) else { return fail(Why::Unknown) };
    let mut j = *j;
    let r = match &h.key {
        Some(key) => S::finalize(key, &mut j.state, response),
        None => Err(ApiError::Verify),
    };
    match r {
        Ok(outputs) => {
            h.wait = Wait::Refund(outputs);
            Turn::Save(back)
        }
        Err(_) => fail(Why::Verify),
    }
}

/// `saved`: the record is durable.
pub fn resume<S: Scheme>(h: &mut Holder<S::Key, S::State>, saved: bool) -> Turn {
    match core::mem::replace(&mut h.wait, Wait::Nothing) {
        Wait::Nothing => fail(Why::Unknown),
        Wait::Check(job, response, back) => {
            if saved { check::<S>(h, job, &response, back) } else { fail(Why::Store) }
        }
        Wait::Refund(outputs) => {
            if saved {
                h.spent -= 1;
            }
            Turn::End(Reply::Outputs(outputs))
        }
    }
}
