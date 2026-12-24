//! Circuit side.
use crate::*; use prover::circuit::*; use walk::hash::{tw, T_MSG, T_NODE};
/// l + 1 compressions. Rows are hashed bottom first so that each output is the selected child of the row above.
pub fn walk_in(c: &mut Cx, l: usize, want_ty: &Kv, ak: &[Kv], m: &Dv, s: &Sig, hint: Option<&Vec<u64>>) { assert!(l <= 97 && s.rows.len() == l); let z = Kv::default(); let t = c.ck(tw(T_MSG, 0, 0));
    let d = c.h(&t, &std::array::from_fn(|i| if i < 4 { In::New(s.r[i]) } else if i < 8 { In::Wire(&ak[i - 4]) } else { In::Wire(&m[i - 8]) })).1;
    chk(c, "auth.type", |c| { let x = andc(c, &ak[3], 15 << 44); c.eqk(&x, &want_ty.scale(1 << 44)) });
    chk(c, "auth.grind", |c| { let x = andc(c, &ak[3], !0 << 48); let x = and(c, &x, &d[3]); c.eqk(&x, &z) });
    let (n, mut b) = (2 * (l - 1), vec![]);
    for w in 0..(n + 63) / 64 { let k = if n - 64 * w >= 62 { 64 } else { n - 64 * w }; let x = if k == 64 { d[w].clone() } else { andc(c, &d[w], (1 << k) - 1) }; let mut sum = z.clone();
        for i in 0..k { let e = bit(c, "auth.bit", hint.map_or(x.v() >> i & 1, |h| h[64 * w + i])); sum = sum.xor(&e.scale(1 << i)); b.push(e); }
        chk(c, "auth.digits", |c| c.eqk(&sum, &x)); }
    let mut cur: Option<[Kv; 2]> = None;
    for j in (0..l).rev() { let (r, mut t) = (&s.rows[j], c.ck(tw(T_NODE, j as u64, 0)));
        if j > 0 { let mut raw = z.clone(); for k in 0..2 * j.min(HMAX) { raw.acc_bit(&b[k], 1 << (20 + k)); } for k in 0..j.min(WMAX) { for o in 0..2 { raw.acc_bit(&b[2 * (j - k - 1) + o], 1 << (2 * k + o)); } } t = t.xor(&and(c, &raw, &ak[3])); }
        let key = || [In::New(r.x[0]), In::New(r.x[1]), In::New(r.x[2]), In::Wire(&ak[2])]; let mut o = None;
        if let Some(y) = &cur { chk(c, "auth.link", |c| o = Some(c.node4(&t, key(), y, &b[2 * j], &b[2 * j + 1], &r.b).1)); }
        let o = o.unwrap_or_else(|| { let mut k = key().into_iter(); c.h(&t, &std::array::from_fn(|i| k.next().unwrap_or_else(|| In::New(r.b[i - 4])))).1 }); cur = Some([o[0].clone(), o[1].clone()]); }
    chk(c, "auth.root", |c| for i in 0..2 { c.eqk(&cur.as_ref().unwrap()[i], &ak[i]); }); }
pub fn lt(c: &mut Cx, name: &'static str, x: &Kv, y: &Kv, want: u64) { chk(c, name, |c| { let (e, k) = (c.less(&[x.clone()], &[y.clone()]), c.ck(want)); c.eqk(&e, &k) }); }
/// Returns (aka || akb, pol); 5 compressions.
pub fn leaf_in(c: &mut Cx, w: &AuthWit, h: &Kv, expiry: &Kv) -> (Vec<Kv>, Dv) { leaf_words(c, w, &w.leaf.words(), h, expiry) }
pub fn leaf_words(c: &mut Cx, w: &AuthWit, lw: &[u64], h: &Kv, expiry: &Kv) -> (Vec<Kv>, Dv) { let (v, mut x) = hk_in(c, "pl", &[A::N(lw)]);
    chk(c, "auth.alg", |c| { let k = c.ck(1); c.eqk(&v[0], &k) }); lt(c, "auth.from", h, &v[1], 0); lt(c, "auth.until", expiry, &v[2], 1);
    for l in 0..POL_DEPTH { let (p, s) = w.path[l]; let b = bit(c, "auth.polbit", p); let (k, lf, e) = (c.cd(&kdom(PN[l])), c.ck(prover::hash::LF), b.scale(60).xor(&c.ck(12)));
        x = c.compress(&Kv::default(), &lf, &std::array::from_fn(|i| if i < 4 { In::Wire(&k[i]) } else { In::New(if i as u64 / 4 - 1 == p { x[i % 4].v() } else { s[i % 4] }) }), Some((&x, e))).1; }
    (v[3..].to_vec(), x) }
/// Pair and chain modes, 202 compressions; returns the policy root.
pub fn auth_in(c: &mut Cx, w: &AuthWit, sighash: &Dv, lo: &Kv, hi: &Kv, h: &Kv, expiry: &Kv) -> Dv { auth_rows(c, 2, w, sighash, lo, hi, h, expiry) }
/// rows = 1 is the restriction to leaves with one direct key (103 compressions).
pub fn auth_rows(c: &mut Cx, rows: usize, w: &AuthWit, sighash: &Dv, lo: &Kv, hi: &Kv, h: &Kv, expiry: &Kv) -> Dv { if let Some((s, n)) = crate::quorum::selected() { let m = hk_in(c, "msg", &[A::W(sighash), A::W(&[lo.clone(), hi.clone()])]).1; return crate::quorum::rule_in(&s, n, c, w, &m, h, expiry); }
    let (ak, pol) = leaf_in(c, w, h, expiry);
    let (m, dir) = (hk_in(c, "msg", &[A::W(sighash), A::W(&[lo.clone(), hi.clone()])]).1, c.ck(TY_DIRECT));
    if let Some((t, n)) = crate::one_call::selected() { if n == 1 { chk(c, "auth.one_same", |c| for i in 0..4 { c.eqk(&ak[i], &ak[4 + i]); }); } for i in 0..n { crate::one_call::verify_in(c, t, &ak[4 * (i & 1)..][..4], &m, &crate::one_call::unpack(&w.sig[i & 1])); } return pol; }
    if let Some((s, n)) = crate::coded::selected() { if n == 1 { chk(c, "auth.one_same", |c| for i in 0..4 { c.eqk(&ak[i], &ak[4 + i]); }); } for i in 0..n { s.verify_in(c, &ak[4 * i..4 * i + 4], &m, &w.sig[i]); } return pol; }
    if let Some((s, n)) = crate::skip::selected() { if n == 1 { chk(c, "auth.one_same", |c| for i in 0..4 { c.eqk(&ak[i], &ak[4 + i]); }); } for i in 0..n { s.verify_in(c, &ak[4 * i..4 * i + 4], &m, &w.sig[i]); } return pol; }
    if let Some((s, n)) = crate::hypertree::selected() { if n == 1 { chk(c, "auth.one_same", |c| for i in 0..4 { c.eqk(&ak[i], &ak[4 + i]); }); } for i in 0..n { s.verify_in(c, &ak[4 * i..4 * i + 4], &m, &w.sig[i]); } return pol; }
    if rows == 1 { chk(c, "auth.one_same", |c| for i in 0..4 { c.eqk(&ak[i], &ak[4 + i]); }); walk_in(c, L, &dir, &ak[..4], &m, &w.sig[0], w.bits.as_ref()); return pol; }
    let ch = bit(c, "auth.chainbit", w.chain); let (s, cm) = hk_in(c, "cert", &[A::N(&w.sub), if on("auth.cert_pol") { A::W(&pol) } else { A::Z(4) }, A::N(&[w.until2])]); lt(c, "auth.until2", expiry, &s[8], 1);
    chk(c, "auth.same", |c| eq_if(c, &ch, &ak[..4], &ak[4..])); chk(c, "auth.second", |c| { let n = not(c, &ch); eq_if(c, &n, &s[..4], &ak[4..]) });
    let m1 = seld(c, &ch, &m, &cm); walk_in(c, L, &dir.xor(&ch.scale(TY_DIRECT ^ TY_CHAIN)), &ak[..4], &m1, &w.sig[0], w.bits.as_ref()); let sb = bit(c, "auth.subbit", (walk::walk::ty(&w.sub) == TY_SUB) as u64); chk(c, "auth.sub_chain", |c| { let n = not(c, &ch); c.enforce(sb.f(), n.f(), &Fv::default()) });
    walk_in(c, L, &dir.xor(&sb.scale(TY_DIRECT ^ TY_SUB)), &s[..4], &m, &w.sig[1], w.bits.as_ref()); pol }
/// Exposed mode, hidden half, 108 compressions: kappa is certified under the returned policy root.
pub fn cert_in(c: &mut Cx, w: &CertWit, kappa: &Dv, h: &Kv, expiry: &Kv) -> Dv { let t = c.ck(app(P_SALT, 0));
    let x = c.h(&t, &std::array::from_fn(|i| if i < 4 { In::New(w.salt[i]) } else if i < 8 { In::Wire(&kappa[i - 4]) } else { In::Zero })).1; let x = climb_in(c, P_BATCH, &x, &w.path, BATCH_DEPTH);
    let t = c.ck(app(P_CERT, TY_BATCH)); let (iv, m) = c.h(&t, &std::array::from_fn(|i| if i < 4 { In::Wire(&x[i]) } else if i == 4 { In::New(w.until) } else { In::Zero }));
    lt(c, "auth.cert_until", expiry, &iv[4], 1); let (ak, pol) = leaf_in(c, &w.auth, h, expiry); chk(c, "auth.cert_same", |c| for i in 0..4 { c.eqk(&ak[i], &ak[4 + i]); });
    let t = c.ck(TY_BATCH); walk_in(c, L, &t, &ak[..4], &m, &w.auth.sig[0], None); pol }
/// Exposed mode, public half, 73 compressions.
pub fn authp_in(c: &mut Cx, kappa: &Dv, msg: &Dv, s: &Sig) { let t = c.ck(TY_EXPOSED); walk_in(c, LE, &t, kappa, msg, s, None) }
