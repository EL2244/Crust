//! Verification from bytes, and a validator without the table.
use crate::{aggregator::*, authority, field::*, host::*, oracle::*, program::*, relation::*};
use std::collections::*;

/// Result of a check, with a fixed error message on rejection.
pub type R<T> = Result<T, &'static str>;
/// What an accepted posting does to the ledger.
#[derive(Default)]
pub struct Effect {
    /// Nullifiers shown by the posted slots, two per slot.
    pub nf: Vec<Dg>,
    /// Records (class word, chi, y) to append, two per posted slot.
    pub rows: Vec<Row>,
    /// Side data of each record: the output's 24-byte header, from which the payee derives k.
    pub hd: Vec<Vec<u8>>,
    /// Public payments as (account, amount): one for each posted slot with a public amount, and last
    /// the payee of fees with the total fee.
    pub pay: Vec<(Dg, i64)>,
    /// CPU seconds: parsing the slots, statements and leaves, the sketch check, and the whole check.
    pub tm: [f64; 4],
    /// Bytes of the posting between its 37-byte header and the end of the slots.
    pub slots: usize,
}

/// Leaf digest of the column at point `x` of committed message `o` (6 is the second level):
/// its words `c`, padded to whole blocks and hashed in a chain keyed by their count.
fn oleaf(o: usize, x: usize, c: &[u64]) -> Dg {
    let (mut v, mut d) = (vz((c.len() + 7) / 8), [[0; 4]]);
    wds(&mut v)[..c.len()].copy_from_slice(c);
    md16(&[c.len() as u64; 4], 8 + o as u32, x, v.len(), &v, &mut d);
    d[0]
}

/// One sumcheck round on the claim `cl`. It reads the round polynomial's values at 0, 2, ..., d,
/// sets its value at 1 so that the two values at 0 and 1 sum to the claim, draws the challenge r,
/// and replaces the claim by the polynomial's value at r.
fn round(tr: &mut VerifierTranscript, d: usize, cl: &mut L) -> R<L> {
    let mut g = tr.ls(d).ok_or("parse")?;
    g.insert(1, *cl + g[0]);
    let r = Xof::new("r", &tr.coin(GS).ok_or("grind")?).l();
    *cl = dot(&g, &lag(0, d as u64 + 1, r));
    Ok(r)
}

/// Reads the columns of committed message `o` at the query points `q`, and adds to `s` the two
/// column claims, combined by the row challenge `c`. Then checks the paths to `root`, of depth `dep`.
fn opn(r: &mut Reader, o: usize, dep: usize, root: &Dg, c: &[L], q: &[usize], s: &mut [[L; 2]]) -> R<()> {
    let mut lf = vec![];
    for (j, &x) in q.iter().enumerate() {
        let v = r.ks(c.len() / (1 + (o == 0) as usize)).ok_or("parse")?;
        lf.push((x, oleaf(o, x, &v)));
        for h in 0..2 {
            let mut a = Acc::default();
            for r in 0..c.len() / 2 {
                a.mac(c[2 * r + h], if o == 0 { k(v[r]) } else { L(v[2 * r], v[2 * r + 1]) })
            }
            s[j][h] += a.red()
        }
    }
    if mroot(o as u32, dep, lf, r) != Some(*root) {
        return Err("pcs path");
    }
    Ok(())
}

/// Checks at each query point that the pair of arrays in `w` (its two halves) encodes to the
/// column claims `s`.
fn colck(w: &[L], q: &[usize], s: &[[L; 2]]) -> R<()> {
    for (j, &x) in q.iter().enumerate() {
        let y = tb().kd.basis(w.len().ilog2() as usize - 1, x);
        for (h, w) in w.chunks(y.len()).enumerate() {
            if s[j][h] != dotk(w, &y) && !off(Defense::Pcs) {
                return Err("pcs column");
            }
        }
    }
    Ok(())
}

/// Checks a posting `b` against the prefix with root `root`, rebuilding every state and challenge,
/// and returns its effect. `top(co, r, g)` checks a posted contraction `g` of F_J, whose lowest
/// variables are fixed at the table sumcheck's points `r`.
pub fn verify(p: &Params, b: &[u8], root: &Dg, top: &dyn Fn(&Challenges, &[L], &[L]) -> bool) -> R<Effect> {
    let a = Instant::now();
    let e = "parse";
    let mut r = Reader { b, p: 0 };
    // Header: prefix height (4 bytes), depth of the slot tree, payee of fees (32 bytes).
    let hdr = r.raw(37).ok_or(e)?;
    if hdr[4] as usize != p.lg && !off(Defense::Form) {
        return Err("shape");
    }
    let (mut cl, mut live, mut cs, mut dd, h) =
        (vec![], vec![], vec![], vec![], u32::from_le_bytes(hdr[..4].try_into().unwrap()));
    // Slots. A dropped slot gives d, the digest of its public data and its t leaf digests. A posted
    // slot gives its statement, nullifiers and note commitments, edge tag, device proof, deposit
    // signature and t columns.
    let mut pd = vec![[0; 4]; p.n];
    for i in 0..p.n {
        let fl = r.u(1).ok_or(e)? as u8;
        let mut c = Clear::default();
        c.pre.fl = fl & 15;
        live.push(fl > 1);
        if (fl > 31 || fl > 1 && fl < 16 || i == 0 && fl & 1 == 0) && !off(Defense::Form) {
            return Err("flags");
        }
        if fl < 2 {
            c.d = r.w().ok_or(e)?;
            pd[i] = r.w().ok_or(e)?;
            dd.push(r.ws::<4>(p.t).ok_or(e)?)
        } else {
            let q = &mut c.pre;
            q.ci = r.w().ok_or(e)?;
            q.hd = r.raw(2 * HL).ok_or(e)?.to_vec();
            q.fee = r.u(4).ok_or(e)? as u32;
            if fl & 8 > 0 {
                q.vb = r.u(8).ok_or(e)? as i64;
                q.msg = r.w().ok_or(e)?
            }
            let bad = q.fee == 0 || q.vb.unsigned_abs() >> 52 > 0 || (q.vb != 0) != (fl & 8 > 0);
            if bad && !off(Defense::Amount) {
                return Err("range");
            }
            c.pb = [&[0, 0], &r.ks(CT - 2).ok_or(e)?[..], &[0; 3]].concat().iter().map(|x| k(*x)).collect();
            if off(Defense::Live) {
                c.d = r.w().ok_or(e)?;
                c.pb[CT] = r.ls(1).ok_or(e)?[0]
            }
            if fl & 4 > 0 {
                c.pb[CT + 1] = r.ls(1).ok_or(e)?[0]
            }
            if p.dev {
                c.na = r.raw(authority::CORE).ok_or(e)?.to_vec()
            }
            if q.vb < 0 {
                c.sig = r.w().ok_or(e)?
            }
            cs.extend(r.raw(2 * LN * p.t).ok_or(e)?.chunks(2).map(|x| x[0] as u16 | (x[1] as u16) << 8));
            dd.push(vec![])
        }
        cl.push(c)
    }
    // Each bundle is all posted or all dropped. For a posted one, recompute each d from the
    // statements and copy each in-edge tag from the neighbor's out-edge.
    let bs = bundles(&cl);
    if !off(Defense::Live) {
        for b in &bs {
            if b.len() > 256 || b.clone().any(|i| live[i] != live[b.start]) {
                return Err("bundle split");
            }
            if live[b.start] {
                let d = ds(&cl[b.clone()].iter().map(|c| c.pre.d0(p, h)).collect::<Vec<_>>());
                for i in b.clone() {
                    let j = if i == b.start { b.end - 1 } else { i - 1 };
                    if cl[i].pre.fl >> 1 & 1 != cl[j].pre.fl >> 2 & 1 {
                        return Err("edge flags");
                    }
                    cl[i].pb[CT] = cl[j].pb[CT + 1];
                    cl[i].d = d[i - b.start]
                }
            }
        }
    }
    // The digests d must be distinct.
    let ds: Vec<Dg> = cl.iter().map(|c| c.d).collect();
    if ds.iter().collect::<HashSet<_>>().len() != p.n && !off(Defense::Dup) {
        return Err("dup d");
    }
    let mut ef = Effect { slots: r.p - 37, ..Default::default() };
    ef.tm[0] = a.elapsed().as_secs_f64();
    // Step 1 of the session: the first state, the root R_0, and the multipliers.
    let mut tr = VerifierTranscript { st: start(p, hdr, root, &cl), r };
    let r0 = tr.d().ok_or(e)?;
    let mut co = Challenges::default();
    co.pin(p, &tr.st);
    let mut cm = vec![vec![]; 6];
    let (mut rt, mut od, mut ov, mut lk) = (vec![], vec![], vec![], vec![vec![Z; NL]; p.n]);
    // One pass per replaced message: z, the three fold messages, P and u.
    for o in 0..6 {
        // After the record challenge: public amounts, signatures, device proofs, nullifiers and records
        // of the posted slots, and their public data into the state.
        if o == 1 {
            let a = Instant::now();
            let mut fee = 0;
            for b in &bs {
                for i in b.clone() {
                    let c = &cl[i];
                    if live[i] {
                        lk[i] = c.lk();
                        pd[i] = c.pa();
                        fee += c.pre.fee as i64;
                        if c.pre.vb != 0 {
                            ef.pay.push((c.pre.msg, c.pre.vb))
                        }
                        if p.dev || c.pre.vb < 0 {
                            let m = amsg(&co.st, &cl[b.clone()], i - b.start);
                            if c.pre.vb < 0 && c.sig != tsig(&c.pre.msg, &m) {
                                return Err("signature");
                            }
                            if p.dev {
                                lk[i][3..].copy_from_slice(&authority::check(&c.na, &m).ok_or("core")?)
                            }
                        }
                        for s in 0..2 {
                            ef.nf.push(c.w(2 + 4 * s, 4).try_into().unwrap());
                            let h = &c.pre.hd[s * HL..][..HL];
                            ef.rows.push(mkrow(p.sy.cls, &co.chi, &c.w(CY + s * NY, NY)));
                            ef.hd.push(h.to_vec())
                        }
                    }
                }
            }
            ef.pay.push((Reader { b: hdr, p: 5 }.w().unwrap(), fee));
            abs(&mut tr.st, bytes(&pd));
            ef.tm[1] += a.elapsed().as_secs_f64()
        }
        // The message in the clear, or the root of its rows with two out-of-domain answers.
        if p.clr[o] {
            let n = p.n * p.ws()[o];
            cm[o] = if o == 0 {
                let z = tr.r.ks(n).ok_or(e)?;
                abs(&mut tr.st, bytes(&z));
                z.iter().map(|x| k(*x)).collect()
            } else {
                tr.ls(n).ok_or(e)?
            };
            rt.push([0; 4]);
            od.extend(vec![(vec![Z; p.lg], vec![]); 2]);
            ov.extend([Z; 2])
        } else {
            rt.push(tr.d().ok_or(e)?);
            od.extend(ood(p, o, &tr.st));
            ov.extend(tr.ls(2).ok_or(e)?)
        }
        // The session's next challenge: record challenge, rho_1..rho_3 (then beta), alpha, query points.
        co.next(p, o, &tr.coin(p.gr()[o]).ok_or("grind")?)
    }
    // The posted set and its columns enter the state; the leaves at the query points must
    // rebuild R_0.
    let (roots, a1) = (rt, Instant::now());
    tr.st = livest(&tr.st, &live, &cs);
    let mut cc = cs.chunks(LN * p.t);
    let cols: Vec<&[u16]> = live.iter().map(|&l| if l { cc.next().unwrap() } else { &[][..] }).collect();
    for i in 0..p.n {
        if live[i] {
            dd[i] = leafs(&ds[i], &co.pos, cols[i])
        }
    }
    let pl = co
        .pos
        .iter()
        .enumerate()
        .map(|(j, &x)| (x, pleaf(x, &dd.iter().map(|d| d[j]).collect::<Vec<_>>())))
        .collect();
    if mroot(98, p.ln, pl, &mut tr.r) != Some(r0) {
        return Err("R0");
    }
    // Step 2 of Sigma: slot weights and the clear data's terms of the slot sum.
    let li = lin(p, &co, &tr.coin(GS).ok_or("grind")?, &live);
    let pb = (0..p.n).filter(|&i| live[i]).fold(Z, |a, i| a + li.el[i] * pubi(&co, &li, &cl[i], cols[i]));
    ef.tm[1] += a1.elapsed().as_secs_f64();
    // Step 3: the table sum, checked on a contraction of F_J through `top`.
    let ts = tr.ls(1).ok_or(e)?[0];
    let (mut c, mut rt, mut g) = (ts, vec![], vec![]);
    for l in 0..p.de {
        if l == p.lb - 10 {
            g = tr.ls(1 << p.de - l).ok_or(e)?;
            let a = Instant::now();
            if !top(&co, &rt, &g) {
                return Err("table");
            }
            ef.tm[2] = a.elapsed().as_secs_f64()
        }
        rt.push(round(&mut tr, 2, &mut c)?)
    }
    let wv = tr.ls(1).ok_or(e)?[0];
    if c != wv * mle(&g, &rt[p.lb - 10..]) && !off(Defense::Sum) {
        return Err("sumcheck F");
    }
    // Step 4: add the claims and run the sumcheck over the slots to the mixture at r_1.
    let kl = Xof::new("kappa", &tr.coin(GS).ok_or("grind")?).ls(13);
    c = ts + kl[12] * wv + pb + dot(&kl, &ov);
    let mut rs = (0..p.lg).map(|_| round(&mut tr, D + 1, &mut c)).collect::<R<Vec<L>>>()?;
    let (er, ws) = (eqv(&rs, ONE), p.ws());
    let vv: Vec<Vec<L>> = (0..6)
        .map(|o| {
            (0..ws[o])
                .map(|j| {
                    let mut a = Acc::default();
                    if p.clr[o] {
                        for i in 0..p.n {
                            a.mac(er[i], cm[o][i * ws[o] + j])
                        }
                    }
                    a.red()
                })
                .collect()
        })
        .collect();
    let l: Vec<L> = (0..NL)
        .map(|j| {
            let mut a = Acc::default();
            for i in 0..p.n {
                a.mac(er[i], lk[i][j])
            }
            a.red()
        })
        .collect();
    let mut x = srow(
        p,
        &co,
        &li,
        &od,
        dot(&er, &li.el),
        &(0..12).map(|j| kl[j] * eq(&od[j].0, &rs)).collect::<Vec<_>>(),
        std::array::from_fn(|o| &vv[o][..]),
        &l,
    );
    // With committed messages the aggregator sends the forms of the mixture.
    let mut fm = vec![];
    if p.tq > 0 {
        fm = tr.ls(19 + p.om).ok_or(e)?;
        x[1] = fm[0];
        x[14..HD + p.om + 6].copy_from_slice(&fm[1..])
    }
    if c != comb1(p, &co, &li, kl[12], &rt, &x) {
        return Err("sumcheck slots");
    }
    // Step 5: reduce the forms to one value per row.
    if p.tq > 0 {
        let (rh, w) = wire(p, &co, &li, &od, &tr.coin(GS).ok_or("grind")?);
        c = (0..6).fold(dot(&rh, &fm), |c, o| c + dot(&w[o], &vv[o]));
        let mut w = pack(p, &w);
        for _ in 0..p.lp {
            let r = round(&mut tr, 2, &mut c)?;
            w = fold(&w, r);
            rs.push(r)
        }
        let y = tr.ls(w.len()).ok_or(e)?;
        if c != dot(&w, &y) {
            return Err("sumcheck wires");
        }
        // Step 6: row challenge and the evaluation claims of the pair.
        let (cr, ml, dep) = (p.rows(&tr.st), p.n << p.lp, p.lg + p.lp + p.lr);
        let ev = [0, 1].map(|h| cr.concat().chunks(2).zip(&y).fold(Z, |a, (c, y)| a + c[h] * *y));
        let (w, mut r2, mut o2);
        (r2, o2) = ([0; 4], vec![]);
        if p.l2 == 0 {
            w = tr.ls(2 * ml).ok_or(e)?;
            if w.chunks(ml).zip(&ev).any(|(x, v)| mle(x, &rs) != *v) && !off(Defense::Eval) {
                return Err("pcs eval");
            }
        } else {
            r2 = tr.d().ok_or(e)?;
            o2 = Xof::new("ood2", &tr.st).ls(2 * (p.lg + p.lp + 1));
            w = tr.ls(2).ok_or(e)?
        }
        // Query challenge, and the opened columns of every committed message.
        let q = pcs_q(p.tq, dep, &tr.coin(p.gq).ok_or("grind")?);
        let mut s = vec![[Z; 2]; q.len()];
        for o in 0..6 {
            if !p.clr[o] {
                opn(&mut tr.r, o, dep, &roots[o], &cr[o], &q, &mut s)?
            }
        }
        // One level: column checks. Two levels: step 7 on the committed pair.
        if p.l2 == 0 {
            colck(&w, &q, &s)?
        } else {
            let (ea, ka, cs) = claims(p, &tr.coin(GS).ok_or("grind")?, &rs, &o2, &q);
            c = dot(&ea, &ev) + cs[1].0 * w[0] + cs[2].0 * w[1];
            for j in 0..q.len() {
                c += cs[3 + j].0 * (s[j][0] + ka * s[j][1])
            }
            let r = (0..p.l2).map(|_| round(&mut tr, 2, &mut c)).collect::<R<Vec<L>>>()?;
            let v = tr.ls(2 * ml >> p.l2).ok_or(e)?;
            if c != cs.iter().fold(Z, |a, (s, f)| {
                a + dot(
                    &v,
                    &tens(f.iter().zip(&r).fold(*s, |s, (f, r)| s * (f.0 + *r * (f.1 + f.0))), &f[p.l2..]),
                )
            }) {
                return Err("sumcheck level 2");
            }
            let c2 = Xof::new("rows2", &tr.st).ls(2 * v.len());
            let (u, e2) = (tr.ls(2 << p.l2).ok_or(e)?, eqv(&r, ONE));
            for h in 0..2 {
                let y = (0..v.len()).fold(Z, |a, i| a + c2[2 * i + h] * v[i]);
                if dot(&u[h << p.l2..], &e2) != y && !off(Defense::Eval) {
                    return Err("pcs eval 2");
                }
            }
            let q = pcs_q(p.t2, p.l2 + p.r2, &tr.coin(p.gq).ok_or("grind")?);
            let mut s = vec![[Z; 2]; q.len()];
            opn(&mut tr.r, 6, p.l2 + p.r2, &r2, &c2, &q, &mut s)?;
            colck(&u, &q, &s)?
        }
    }
    // No bytes may follow.
    if tr.r.p != b.len() {
        return Err("trailing");
    }
    ef.tm[3] = a.elapsed().as_secs_f64();
    Ok(ef)
}

/// Number of latest prefixes under which a posting may be made.
pub const WIN: usize = 3;
/// A validator that does not hold the table.
#[derive(Clone)]
pub struct Validator {
    /// Secret sketch of the table, used to check contractions of F_J.
    pub sk: Sketch,
    /// Nullifiers that have been used.
    pub nf: HashSet<Dg>,
    /// Each prefix, by height: its length and its root rt, a hash chain over the appended records.
    pub an: Vec<(usize, Dg)>,
    /// Records appended after the oldest prefix still in the window.
    pub late: Vec<Row>,
    /// The integer pool: value in the shielded pool.
    pub pool: i64,
    /// Balances of the transparent accounts.
    pub acct: HashMap<Dg, i64>,
}

impl Validator {
    /// Credits `v` to the transparent account `a`.
    pub fn coinbase(&mut self, a: Dg, v: i64) {
        *self.acct.entry(a).or_default() += v
    }

    /// Verifies the posting `b` and, if it is accepted, applies its effect and adds a prefix.
    pub fn block(&mut self, p: &Params, b: &[u8]) -> R<Effect> {
        // The prefix must be one of the last WIN, and fit the shape's table.
        let h = Reader { b, p: 0 }.u(4).ok_or("parse")? as usize;
        if h >= self.an.len() || h + WIN < self.an.len() {
            return Err("anchor");
        }
        let ((a, root), (n, r)) = (self.an[h], *self.an.last().unwrap());
        let late = &self.late[self.late.len() - (n - a)..];
        if a > 1 << 10 + p.de {
            return Err("table class too small");
        }
        // Check the posting, with the sketch for F_J and the records after the prefix.
        let ef = verify(p, b, &root, &|co, r, g| off(Defense::Sketch) || self.sk.check(co, r, g, a, late))?;
        // Nullifiers must be new and distinct.
        let mut s = HashSet::new();
        if !off(Defense::Nf) && ef.nf.iter().any(|x| self.nf.contains(x) || !s.insert(x)) {
            return Err("nullifier");
        }
        // Public payments; no account may go negative.
        let mut ac = self.acct.clone();
        for (x, v) in &ef.pay {
            let t = ac.entry(*x).or_default();
            *t += v;
            if *t < 0 && !off(Defense::Acct) {
                return Err("account");
            }
        }
        self.acct = ac;
        // Take the public amounts from pool, store nullifiers, append records and the new prefix.
        self.pool -= ef.pay.iter().map(|x| x.1).sum::<i64>();
        self.nf.extend(&ef.nf);
        let rows = &ef.rows;
        self.sk.add(n, rows);
        self.late.extend(rows);
        self.an.push((n + rows.len(), hh("root", &[bytes(&r), bytes(rows)])));
        let keep = n + rows.len() - self.an[self.an.len().saturating_sub(WIN)].0;
        self.late.drain(..self.late.len() - keep);
        Ok(ef)
    }
}
