//! The ideal client and its simulator (lean/Sylvanite/Spec/Tokens/Desk{Ideal,Sim}.lean).

use crate::client::config;
use crate::game::*;
use std::collections::BTreeMap;
use sylvanite_tokens::accept::{Config, choose, key_url, request_url};
use sylvanite_tokens::auth::read_offers;
use sylvanite_tokens::directory::{Entry, current, key_id, shipped};
use sylvanite_tokens::json::{MAX_LEN, read_directory};
use sylvanite_tokens::kind::{form, response_media};
use sylvanite_tokens::message::{join_requests, split_responses, write_request};
use sylvanite_tokens::sha256::sha256;
use Phase::*;

#[derive(Clone, Copy, Debug, PartialEq, PartialOrd)]
enum Phase {
    Idle, Look, Take, Bar, Read, Clear, Marks, List, Peek, Hold, Unbar, Mark, Key, Fetch, Keep, Count, Raise, Post, Shelf, Barred, Add,
    Tally, Refund, Release,
}
/// Marks, lease, bar, wallet.
type Fresh = [bool; 4];
#[derive(Clone)]
struct Job { owner: usize, op: u8, site: String, used: bool, phase: Phase, began: u64, shelf: u64, cell: usize, fresh: Fresh }
#[derive(Clone)]
struct Note { key: Option<Entry>, url: Vec<u8>, asked: u64, result: Out }
#[derive(Default)]
pub struct Ideal {
    clients: BTreeMap<usize, (Setup, Mem)>, jobs: BTreeMap<usize, Job>, now: u64, issued: BTreeMap<u64, Vec<u8>>, newest: Option<Vec<u8>>,
    notes: BTreeMap<usize, Note>,
}

fn fail(e: &str) -> Out { Out::Fail(e.into()) }
fn on(j: &Job, t: u64, b: usize) -> bool { (era(t) + b as u64) % 3 == j.shelf }
fn swaps(p: Phase) -> bool { matches!(p, Take | Clear | Add | Hold | Mark) }
fn count(c: &Config) -> usize { if c.kind.outputs > 1 { 1 } else { c.batch } }
fn bit(m: &Mem, j: &Job, t: u64, jitter: u64) -> bool {
    match j.phase {
        Look => (0..2).any(|b| on(j, t, b) && m.purse[b][j.cell] != 0),
        Take | Clear | Add => j.fresh[3],
        Marks => m.tried[j.cell],
        Peek => jitter < m.lease,
        Hold => j.fresh[1],
        Mark => j.fresh[0],
        Key => m.kept,
        Barred => !j.fresh[2],
        _ => false,
    }
}
fn bytes(ev: &Ev, limit: usize) -> Result<Vec<u8>, Out> {
    match ev {
        Ev::Bytes(b) if b.len() <= limit => Ok(b.clone()),
        Ev::Store => Err(fail("Store")),
        Ev::Network => Err(fail("Network")),
        _ => Err(fail("Malformed")),
    }
}
fn listed(c: &Config, began: u64, ev: &Ev) -> Result<(Option<Entry>, Vec<u8>), Out> {
    let (start, e) = (began - began % P, |e| Out::Fail(format!("{e:?}")));
    let text = match ev {
        Ev::Bytes(b) => {
            let date = b.get(..8).map(|x| u64::from_be_bytes(x.try_into().unwrap()));
            if !date.is_some_and(|d| start + P - 7200 <= d.saturating_add(W) && d <= start + 2 * P) { return Err(fail("Directory")) }
            bytes(ev, MAX_LEN)?[8..].to_vec()
        }
        other => bytes(other, 0)?,
    };
    let d = shipped(read_directory(&text).map_err(e)?, W).map_err(e)?;
    let url = request_url(c, &d.listed.uri).map_err(e)?;
    Ok((current(&d, c.kind.value, start).filter(|e| e.not_after >= start + 2 * P), url))
}
fn responses(c: &Config, shape: u8, ev: &Ev) -> Result<Vec<Vec<u8>>, Out> {
    match ev {
        Ev::Reply(s, ..) if *s != 200 => Err(fail("Refused")),
        Ev::Reply(_, m, _) if *m != response_media(shape) => Err(fail("Malformed")),
        Ev::Reply(_, _, b) if count(c) == 1 => Ok(vec![b.clone()]),
        Ev::Reply(_, _, b) => split_responses(b, &vec![c.kind; count(c)]).map_err(|e| Out::Fail(format!("{e:?}")))?
            .into_iter().collect::<Option<_>>().ok_or(fail("Refused")),
        other => Err(bytes(other, 0).err().unwrap_or(fail("Malformed"))),
    }
}

/// The simulator for refills: no name, and one bit.
fn refill(s: Setup, p: Phase, began: u64, u: u64, x: &Reply, b: bool, z: &mut Note) -> (Out, Phase) {
    let c = config(s);
    let (bad, stale, left, store) = (x.fault.is_some(), began + 3000 < u, began + 3600 - u, fail("Store"));
    let shape = if count(&c) > 1 { 2 } else { form(&c.kind) };
    let (key, result) = (z.key.clone(), z.result.clone());
    let mut then = |o: Out, next, e| (z.result = e, (o, next)).1;
    macro_rules! ending { ($e:expr) => { then(Out::Put(4), Release, $e) } }
    macro_rules! refunding { ($e:expr) => { then(Out::Read(3), Tally, $e) } }
    match p {
        Marks if bad => (store, Idle),
        Marks if b => (Out::Count(0), Idle),
        Marks => (Out::File, List),
        List => match listed(&c, began, &x.ev) {
            Ok(y) => (((z.key, z.url) = y), (Out::Read(4), Peek)).1,
            Err(e) => (e, Idle),
        },
        Peek => if bad || b { (store, Idle) } else { (Out::Swap(4), Hold) },
        Hold => if bad || !b { (store, Idle) } else { (Out::Put(5), Unbar) },
        Unbar => if bad { ending!(store) } else { (Out::Swap(0), Mark) },
        Mark => if bad || !b { ending!(store) } else if key.is_none() { ending!(fail("NoKey")) } else { (Out::Read(1), Key) },
        Key => if bad { ending!(store) } else if b { (Out::Read(3), Count) } else {
            (Out::Get(key_url(&c, &key.unwrap()), c.kind.max_public_key, left), Fetch) },
        Fetch => match bytes(&x.ev, c.kind.max_public_key) {
            Err(e) => ending!(e),
            Ok(pk) if pk != public(&key.unwrap().key) => ending!(fail("Oprf(0)")),
            Ok(_) => (Out::Swap(1), Keep),
        },
        Keep => if bad { ending!(store) } else { (Out::Read(3), Count) },
        Count => if bad { ending!(store) } else if stale { ending!(fail("Network")) } else { (z.asked = u, (Out::Swap(3), Raise)).1 },
        Raise if z.asked + 300 < u => (store, Idle),
        Raise if bad => ending!(store),
        Raise if x.broken == Some(0) => refunding!(fail("Oprf(0)")),
        Raise if x.broken.is_some_and(|i| i <= count(&c)) => ending!(fail("Oprf(0)")),
        Raise if stale => ending!(fail("Network")),
        Raise => {
            let (e, ext) = (key.unwrap(), extensions(s.ty));
            let r = write_request(s.ty, key_id(&e)[31], &request(&e.key, &ext, c.kind.outputs), &ext);
            let body = if shape == 2 { join_requests(&vec![r; count(&c)]) } else { r };
            (Out::Post(z.url.clone(), shape, tag(&body), count(&c) * (c.kind.response + 3) + 8, left), Post)
        }
        Post => match responses(&c, shape, &x.ev) {
            Err(e) => refunding!(e),
            Ok(ys) => if ys.iter().all(|y| y.first() == Some(&1)) { (Out::Read(2), Shelf) } else { ending!(fail("Oprf(0)")) },
        },
        Shelf => if bad { refunding!(store) } else { (Out::Read(5), Barred) },
        Barred => if bad || b { refunding!(store) } else { (Out::Swap(2), Add) },
        Add => refunding!(if bad || !b { store } else { Out::Count(c.kind.outputs * count(&c)) }),
        Tally => if bad { ending!(result) } else { (Out::Swap(3), Refund) },
        Refund => ending!(result),
        _ => (result, Idle),
    }
}

impl Ideal {
    fn effect(&mut self, h: usize, j: &Job, fault: Option<bool>, b: bool, next: Phase) {
        let (t, wrote) = (self.now, fault != Some(false) && (!swaps(j.phase) || b));
        let reads = match j.phase { Look | Read | Shelf => 3, Marks => 0, Peek => 1, Unbar => 2, _ => 9 };
        let writes = match j.phase { Take | Clear | Add => 3, Mark => 0, Hold | Release => 1, Bar => 2, _ => 9 };
        let (s, m) = self.clients.get_mut(&j.owner).unwrap();
        let c = config(*s);
        match j.phase {
            _ if !wrote => (),
            Take => (0..2).filter(|&b| on(j, t, b)).for_each(|b| m.purse[b][j.cell] -= 1),
            Clear => (0..2).filter(|&b| on(j, t, b)).for_each(|b| m.purse[b] = [0; 16]),
            Add => m.purse[1][j.cell] = c.kind.outputs * count(&c),
            Mark => m.tried[j.cell] = true,
            Keep => m.kept = true,
            Hold => m.lease = j.began + 3901 - t,
            Release => m.lease = 0,
            _ => (),
        }
        for x in self.jobs.values_mut().filter(|x| wrote && writes < 4 && x.owner == j.owner && (writes != 3 || x.shelf == j.shelf)) {
            x.fresh[writes] = false;
        }
        self.jobs.insert(h, Job { phase: next, fresh: core::array::from_fn(|r| j.fresh[r] || r == reads), ..j.clone() });
    }
}

impl Face for Ideal {
    fn setup(&mut self, n: usize, s: Setup, lead: u64) -> bool {
        let ok = !self.clients.contains_key(&n) && lead <= D;
        if ok { self.clients.insert(n, (s, Mem { lead, ..Mem::default() })); }
        ok
    }
    fn make(&mut self, n: usize, h: usize, op: u8, site: &str) -> bool {
        let ok = !self.jobs.contains_key(&h) && self.clients.contains_key(&n) && [SHOW, REFILL, FORGET].contains(&op);
        let job = Job { owner: n, op, site: site.into(), used: false, phase: Idle, began: 0, shelf: 0, cell: 0, fresh: [false; 4] };
        if ok { self.jobs.insert(h, job); }
        ok
    }
    fn start(&mut self, h: usize, field: &[u8], jitter: u64) -> Option<Out> {
        let j = self.jobs.get_mut(&h).filter(|j| j.phase == Idle || j.op == SHOW)?;
        let (s, m) = &self.clients[&j.owner];
        let (u, n, x) = (self.now + jitter, self.now + m.lead + jitter, field.first().map_or(0, |&x| x as usize));
        let (used, op, chosen) = (j.used, j.op, choose(&config(*s), &read_offers(field), j.site.as_bytes()));
        let mut begin = |phase, shelf, cell, o| {
            (j.used, j.began, j.fresh, j.phase, j.shelf, j.cell) = (true, u, [false; 4], phase, shelf, cell);
            o
        };
        Some(match (op, chosen) {
            (SHOW, Ok(i)) if !used => begin(Look, n / P % 3, i, Out::Read(2)),
            (SHOW, r) => (j.phase = Idle, r.map_or_else(|e| Out::Fail(format!("{e:?}")), |_| fail("Empty"))).1,
            _ if used => Out::Count(0),
            (FORGET, _) => if field.len() == 1 && x < 3 { begin(Bar, x as u64, 0, Out::Put(5)) } else { Out::Count(0) },
            _ if !(3600..P - 7200).contains(&(n % P)) => Out::Count(0),
            _ if field.len() == 1 && x < s.cells => begin(Marks, (n / P + 1) % 3, x, Out::Read(0)),
            _ => begin(Idle, 0, 0, fail("Malformed")),
        })
    }
    fn go(&mut self, h: usize, x: &Reply) -> Option<Out> {
        let j = self.jobs.get(&h).filter(|j| j.phase != Idle)?.clone();
        let ((s, m), t) = (self.clients[&j.owner].clone(), self.now);
        if j.began + if j.op == REFILL { 3600 } else { 300 } < t + x.jitter {
            self.jobs.get_mut(&h).unwrap().phase = Idle;
            return Some(fail("Store"));
        }
        let b = bit(&m, &j, t, x.jitter);
        let good = x.fault.is_none() && (b || j.phase != Look && !swaps(j.phase));
        let local = |o, p| if good { (o, p) } else { (fail(if j.phase == Look && x.fault.is_none() { "Empty" } else { "Store" }), Idle) };
        let (out, next) = match j.phase {
            Look => local(Out::Swap(2), Take),
            Take => {
                let key = self.issued.get(&(era(t) + !on(&j, t, 0) as u64)).cloned().unwrap_or_default();
                local(Out::Header(tag(&digest(s.ty, j.cell)), tag(&sha256(&key)), extensions(s.ty), true), Idle)
            }
            Bar => local(Out::Read(2), Read),
            Read => local(Out::Swap(2), Clear),
            Clear => local(Out::Count(0), Idle),
            p => refill(s, p, j.began, t + x.jitter, x, b, self.notes.entry(h).or_insert(Note { key: None, url: vec![], asked: 0, result: fail("Store") })),
        };
        self.effect(h, &j, x.fault, b, next);
        if let (List, Some(e), None) = (j.phase, self.notes.get(&h).and_then(|z| z.key.clone()), self.issued.get(&(era(t) + 1))) {
            self.clients.values_mut().for_each(|c| c.1.kept &= self.newest.as_ref() == Some(&e.key));
            self.issued.insert(era(t) + 1, e.key.clone());
            self.newest = Some(e.key);
        }
        Some(out)
    }
    fn tick(&mut self, t: u64) {
        let t = t.max(self.now);
        for (_, m) in self.clients.values_mut() {
            m.lease = m.lease.saturating_sub(t - self.now);
            if era(t) != era(self.now) {
                (m.tried, m.purse) = ([false; 16], [if era(t) == era(self.now) + 1 { m.purse[1] } else { [0; 16] }, [0; 16]]);
            }
        }
        self.now = t;
    }
    fn look(&self, n: usize) -> Option<(Setup, Mem)> { self.clients.get(&n).cloned() }
    fn issued(&self) -> BTreeMap<u64, Vec<u8>> { self.issued.clone() }
}
