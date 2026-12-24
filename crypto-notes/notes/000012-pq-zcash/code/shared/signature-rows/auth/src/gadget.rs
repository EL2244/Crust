//! Circuit side.
use crate::*; use prover::circuit::*;
fn lt(c: &mut Cx, name: &'static str, x: &Kv, y: &Kv, want: u64) { chk(c, name, |c| { let (e, k) = (c.less(&[x.clone()], &[y.clone()]), c.ck(want)); c.eqk(&e, &k) }); }
/// Returns (aka || akb, pol); 5 compressions.
pub fn leaf_in(c: &mut Cx, alg: u64, w: &AuthWit, h: &Kv, expiry: &Kv) -> (Vec<Kv>, Dv) { let (v, mut x) = hk_in(c, "pl", &[A::N(&w.leaf.words())]);
    chk(c, "auth.alg", |c| { let k = c.ck(alg); c.eqk(&v[0], &k) }); lt(c, "auth.from", h, &v[1], 0); lt(c, "auth.until", expiry, &v[2], 1);
    for l in 0..POL_DEPTH { let (p, s) = w.path[l]; let b = bit(c, "auth.polbit", p); let (k, lf, e) = (c.cd(&kdom(PN[l])), c.ck(prover::hash::LF), b.scale(60).xor(&c.ck(12)));
        x = c.compress(&Kv::default(), &lf, &std::array::from_fn(|i| if i < 4 { In::Wire(&k[i]) } else { In::New(if i as u64 / 4 - 1 == p { x[i % 4].v() } else { s[i % 4] }) }), Some((&x, e))).1; }
    (v[3..].to_vec(), x) }
/// Pair, chain and one-row modes; one restricts to leaves with a single direct key. vf(row, type, key, message)
pub fn rows_in(c: &mut Cx, vf: &mut dyn FnMut(&mut Cx, usize, &Kv, &[Kv], &Dv), one: bool, w: &AuthWit, ak: &[Kv], pol: &Dv, sighash: &Dv, lo: &Kv, hi: &Kv, expiry: &Kv) {
    let (m, dir) = (hk_in(c, "msg", &[A::W(sighash), A::W(&[lo.clone(), hi.clone()])]).1, c.ck(TY_DIRECT));
    if one { chk(c, "auth.one_same", |c| for i in 0..4 { c.eqk(&ak[i], &ak[4 + i]); }); return vf(c, 0, &dir, &ak[..4], &m); }
    let ch = bit(c, "auth.chainbit", w.chain); let (s, cm) = hk_in(c, "cert", &[A::N(&w.sub), A::W(pol), A::N(&[w.until2])]); lt(c, "auth.until2", expiry, &s[8], 1);
    chk(c, "auth.same", |c| eq_if(c, &ch, &ak[..4], &ak[4..])); chk(c, "auth.second", |c| { let n = not(c, &ch); eq_if(c, &n, &s[..4], &ak[4..]) });
    let m1 = seld(c, &ch, &m, &cm); vf(c, 0, &dir.xor(&ch.scale(TY_DIRECT ^ TY_CHAIN)), &ak[..4], &m1); vf(c, 1, &dir, &s[..4], &m); }
