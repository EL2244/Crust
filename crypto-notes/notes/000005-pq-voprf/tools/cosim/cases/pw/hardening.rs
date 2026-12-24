use crate::cosim::rig::*;
use crate::fail::{need, Error};
use crate::harden::*;
use crate::host::Named;
use crate::stretch::Stretch;
use alloc::vec::Vec;

const PLACES: [usize; 12] = [0, 1, 3, 5, 20, 33, 36, 38, 40, 47, 50, 100];

fn keys(h: &Rig, swap: bool) -> Vec<Named<u8>> {
    let (a, b) = (named(h.name(1, 2), 7), named(h.name(2, 3), 9));
    if swap { pair(b, a) } else { pair(a, b) }
}

fn ask(h: &mut Rig, step: u64, msg: Vec<u8>, out: &mut Vec<u64>) -> Result<Vec<u8>, Error> {
    let msg = h.spoil(step, msg, out);
    let (ks, tenant) = (keys(h, false), h.name(3, 5));
    let (r, fresh, t) = serve(h, &ks, &unseen(), WIDE, &tenant, &msg, 1000, table())?;
    out.extend_from_slice(&[fresh.len() as u64, t.at[0], t.at[1]]);
    let r = need(Error::Oprf, r)?;
    // A repeat is answered from the cache.
    let (again, none, _) = serve(h, &ks, &Seen { all: fresh }, WIDE, &tenant, &msg, 1000, t)?;
    maybe(&again, out);
    out.push(none.len() as u64);
    Ok(h.spoil(step + 1, r, out))
}

fn web(h: &Rig, swap: bool) -> Web<u8> {
    Web { tenant: h.name(0, 5), keys: keys(h, swap), stretch: COSTS, decoy: single(4) }
}

fn check_with(h: &mut Rig, w: &Web<u8>, step: u64, pw: &[u8], record: Option<&[u8]>, out: &mut Vec<u64>) -> Result<Opened, Error> {
    let (msg, p, stale) = verify(h, w, b"acct", pw, record)?;
    let r = ask(h, step, msg, out)?;
    let o = verified(h, p, stale, &r)?;
    note(&o.secret, out);
    maybe(&o.stale, out);
    Ok(o)
}

fn story(h: &mut Rig, out: &mut Vec<u64>) -> Result<(), Error> {
    let (w, newer) = (web(h, false), web(h, true));
    let (msg, p, secret) = enrol(h, &w, b"acct", b"pw", None)?;
    let r = ask(h, 0, msg, out)?;
    let record = enrolled(h, p, &secret, &r)?;
    let record = h.spoil(2, record, out);
    let o = check_with(h, &newer, 3, b"pw", Some(&record), out)?;
    let (msg, p, kept) = rekey(h, &newer, o)?;
    let r = ask(h, 5, msg, out)?;
    let moved = enrolled(h, p, &kept, &r)?;
    let o = check_with(h, &newer, 7, b"pw", Some(&moved), out)?;
    status(rekey(h, &newer, o), out);
    Ok(())
}

fn whole(mut h: Rig) -> Vec<u64> {
    let mut out = Vec::new();
    let r = story(&mut h, &mut out);
    status(r, &mut out);
    out.push(h.calls);
    out
}

/// runs: 315, counted
pub fn harden_faults(x: &[u64; 16]) -> Vec<u64> {
    whole(plan(x[0], &PLACES))
}

/// A wrong password, no record, other costs, a key to keep, and a reference that does not fit.
/// runs: 1
pub fn harden_other(x: &[u64; 16]) -> Vec<u64> {
    let mut h = rig();
    let mut out = Vec::new();
    let mut w = web(&h, true);
    let Ok((msg, p, secret)) = enrol(&mut h, &w, b"acct", b"pw", Some(alloc::vec![x[0] as u8; 32])) else { panic!() };
    let Ok(r) = ask(&mut h, 0, msg, &mut out) else { panic!() };
    let Ok(record) = enrolled(&mut h, p, &secret, &r) else { panic!() };
    status(check_with(&mut h, &w, 0, b"no", Some(&record), &mut out), &mut out);
    status(check_with(&mut h, &w, 0, b"pw", None, &mut out), &mut out);
    w.stretch = Stretch { lanes: 2, ..COSTS };
    status(check_with(&mut h, &w, 0, b"pw", Some(&record), &mut out), &mut out);
    put(Record { kref: alloc::vec![1; 256], handle: Vec::new(), stretch: COSTS, envelope: Vec::new() }.bytes(), &mut out);
    out
}
