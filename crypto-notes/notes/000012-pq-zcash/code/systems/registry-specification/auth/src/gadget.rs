//! Circuit side.
use crate::*; use prover::circuit::*;
pub fn lt(c: &mut Cx, name: &'static str, x: &Kv, y: &Kv, want: u64) { chk(c, name, |c| { let (e, k) = (c.less(&[x.clone()], &[y.clone()]), c.ck(want)); c.eqk(&e, &k) }); }
/// Returns (aka || akb, pol); 5 compressions.
pub fn leaf_in(c: &mut Cx, w: &AuthWit, h: &Kv, expiry: &Kv) -> (Vec<Kv>, Dv) { let (v, mut x) = hk_in(c, "pl", &[A::N(&w.leaf.words())]);
    chk(c, "auth.alg", |c| { let k = c.ck(1); c.eqk(&v[0], &k) }); lt(c, "auth.from", h, &v[1], 0); lt(c, "auth.until", expiry, &v[2], 1);
    for l in 0..POL_DEPTH { let (p, s) = w.path[l]; let b = bit(c, "auth.polbit", p); let (k, lf, e) = (c.cd(&kdom(PN[l])), c.ck(prover::hash::LF), b.scale(60).xor(&c.ck(12)));
        x = c.compress(&Kv::default(), &lf, &std::array::from_fn(|i| if i < 4 { In::Wire(&k[i]) } else { In::New(if i as u64 / 4 - 1 == p { x[i % 4].v() } else { s[i % 4] }) }), Some((&x, e))).1; }
    (v[3..].to_vec(), x) }
/// Authorization: 8 compressions and two signatures; returns the policy root.
/// one: the restriction to leaves with a single direct key (6 compressions and one signature).
pub fn auth_in(c: &mut Cx, g: &Geo, one: bool, w: &AuthWit, sighash: &Dv, lo: &Kv, hi: &Kv, h: &Kv, expiry: &Kv) -> Dv { let (ak, pol) = leaf_in(c, w, h, expiry);
    let (m, dir) = (hk_in(c, "msg", &[A::W(sighash), A::W(&[lo.clone(), hi.clone()])]).1, c.ck(TY_DIRECT));
    if one { chk(c, "auth.one_same", |c| for i in 0..4 { c.eqk(&ak[i], &ak[4 + i]); }); g.verify_in(c, &dir, &ak[..4], &m, &w.sig[0], &w.hint); return pol; }
    let ch = bit(c, "auth.chainbit", w.chain); let (s, cm) = hk_in(c, "cert", &[A::N(&w.sub), if on("auth.cert_pol") { A::W(&pol) } else { A::Z(4) }, A::N(&[w.until2])]); lt(c, "auth.until2", expiry, &s[8], 1);
    chk(c, "auth.same", |c| eq_if(c, &ch, &ak[..4], &ak[4..])); chk(c, "auth.second", |c| { let n = not(c, &ch); eq_if(c, &n, &s[..4], &ak[4..]) });
    let m1 = seld(c, &ch, &m, &cm); g.verify_in(c, &dir.xor(&ch.scale(TY_DIRECT ^ TY_CHAIN)), &ak[..4], &m1, &w.sig[0], &w.hint); g.verify_in(c, &dir, &s[..4], &m, &w.sig[1], &w.hint); pol }
