use super::*;
use sylvanite_core::params::HW;
use sylvanite_core::params::{DIGEST_BYTES, FP_BYTES};
use crate::keys::symbol;
use sylvanite_core::cosim::util::{bytes, widen};
use sylvanite_core::suites::toy;
use sylvanite_core::{client, keygen, server};

fn answers(cx: &Ctx, k0: &F, pts: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < pts.len() {
        out.extend_from_slice(&symbol(cx, k0, &pts[i]));
        i += 1;
    }
    out
}

fn counts(cx: &Ctx, s: &State, info: &[u8], long: &[u8], r: &mut Vec<u64>) {
    r.push(full(&tally(cx, s, long)) as u64);
    let t = tally(cx, s, info);
    r.push(t.left as u64);
    let t = enter(t, &[1]);
    r.push(full(&t) as u64);
    let t = enter(enter(t, &[2]), &[3]);
    r.push(full(&t) as u64);
    r.push(full(&enter(t, &[4])) as u64);
    r.push(enter(enter(tally(cx, s, info), &[1]), &[1]).ok as u64);
    r.push(enter(tally(cx, s, info), long).ok as u64);
    r.push(enter(tally(cx, s, long), &[1]).ok as u64);
}

/// runs: 3, counted
pub fn serve(x: &[u64; 16]) -> Vec<u64> {
    let id = 0x80 + 16 * x[0] as u8;
    let cx = Ctx::new(&toy(id));
    let Ok((_, sk)) = keygen::generate(&cx, &[x[1]; HW]) else { panic!() };
    let Ok(srv) = server::load_sk(&cx, &sk) else { panic!() };
    let (info, long) = (bytes(x[2], (x[0] % 2) as usize), alloc::vec![1u8; 65535]);
    let Ok((req, st)) = client::blind(&cx, &srv.key, &info, alloc::vec![alloc::vec![1u8; 1]; 1], &[x[3]; HW]) else { panic!() };
    let k0 = srv.ek.k[0];
    let k1 = if cx.s.tau == 2 { srv.ek.k[1] } else { cx.fc.zero() };
    let s = hashed(&cx, begin(srv.key, &k1), &[0; 8], &[0; 17]);
    let mut r = Vec::new();
    r.push(open(&cx, &s, &info, &req[8..]).is_some() as u64);
    // Nothing is in the index, so the extracted witness is zero.
    let Some((sl, pts)) = open(&cx, &s, &info, &req) else { panic!() };
    let (s, y) = close(&cx, s, &info, &req, sl, &answers(&cx, &k0, &pts));
    r.extend_from_slice(&widen(&y));
    let sl = Slots { mu: st.blind.clone(), gamma: st.blind.clone() };
    let (s, y) = close(&cx, s, &info, &req, sl, &answers(&cx, &k0, &pts));
    r.extend_from_slice(&widen(&y));
    let Some((sl, pts)) = open(&cx, &s, &info, &req) else { panic!() };
    r.extend_from_slice(&widen(&pts[0]));
    let (s, y) = close(&cx, s, &info, &req, sl, &[0xff; 150]);
    r.push(y.len() as u64);
    r.push(open(&cx, &s, &long, &req).is_some() as u64);
    let (s, y) = close(&cx, s, &long, &req, Slots { mu: Vec::new(), gamma: Vec::new() }, &[]);
    r.push(y.len() as u64);
    counts(&cx, &s, &info, &long, &mut r);
    r.push(probe(&cx, &s, &long, &[1]).is_some() as u64);
    r.push(probe(&cx, &s, &info, &long).is_some() as u64);
    r.push(probe(&Ctx::new(&toy(id + 14)), &s, &info, &[1]).is_some() as u64);
    let Some(p) = probe(&cx, &s, &info, &[1]) else { panic!() };
    let Ok(out) = server::evaluate(&cx, &srv.ek, &info, &[1]) else { panic!() };
    r.push(judge(&cx, &s, &info, &[1], &symbol(&cx, &k0, &p), &out) as u64);
    r.push(judge(&cx, &s, &info, &[2], &symbol(&cx, &k0, &p), &out) as u64);
    r.push(judge(&cx, &s, &info, &[1], &[0; FP_BYTES], &out) as u64);
    r.push(judge(&cx, &s, &info, &[1], &[], &out) as u64);
    // Requests that open refuses earlier.
    let Ok(tw) = tweak(&cx, &s.key.kid, &info) else { panic!() };
    let n = 8 * ct_words(&cx);
    r.push(witness(&cx, &s, &info, &tw, &req[..n + 1], &[], &[]).is_some() as u64);
    r.push(witness(&cx, &s, &info, &tw, &req[..n + DIGEST_BYTES], &[], &[]).is_some() as u64);
    r.push(witness(&Ctx::new(&toy(id + 5)), &s, &info, &tw, &req, &[], &[]).is_some() as u64);
    r
}
