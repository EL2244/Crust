//! The aggregator: it runs a batch session among the wallets, computes F_J by the pass over the
//! table, and proves the algebraic checks of the posted slots by the argument Sigma (sumchecks,
//! commitments to messages at one or two levels, out-of-domain answers and column openings).
use crate::{authority, field::*, host::*, oracle::*, program::*, relation::*};
use rayon::prelude::*;

/// Grinding bits of the sumcheck, batching, weighting and adding challenges of Sigma.
pub const GS: u32 = 12;
/// Position of the first wire in a row built by srow: after the slot weight, lin,
/// the 12 answer weights and the 12 answer forms.
pub const HD: usize = 26;
/// The first state of the session: it hashes the parameters, the header hdr, the prefix root,
/// the slots' digests d and their bundle-start flags.
pub fn start(p: &Params, hdr: &[u8], root: &Dg, c: &[Clear]) -> Dg {
    hh(
        "start",
        &[
            format!("{:?}", p).as_bytes(),
            hdr,
            bytes(root),
            bytes(&c.iter().map(|c| c.d).collect::<Vec<_>>()),
            &c.iter().map(|c| c.pre.fl & 1).collect::<Vec<_>>(),
        ],
    )
}

/// Splits the slots into bundles: a bundle starts at slot 0 and at every slot whose flag marks
/// the first slot of a bundle.
pub fn bundles(c: &[Clear]) -> Vec<std::ops::Range<usize>> {
    let s: Vec<_> = (0..=c.len()).filter(|&i| i == 0 || i == c.len() || c[i].pre.fl & 1 == 1).collect();
    s.windows(2).map(|w| w[0]..w[1]).collect()
}

/// Two out-of-domain points for message o, drawn from st: each is a slot point zeta in L^lg
/// and the powers (kappa, kappa^2, ..., kappa^w_o).
pub fn ood(p: &Params, o: usize, st: &Dg) -> Vec<(Vec<L>, Vec<L>)> {
    let mut x = Xof::new("ood", st);
    (0..2)
        .map(|_| {
            let z = x.l();
            let mut c = ONE;
            (
                x.ls(p.lg),
                (0..p.ws()[o])
                    .map(|_| {
                        c = c * z;
                        c
                    })
                    .collect(),
            )
        })
        .collect()
}

/// Step 2 of Sigma: the weights that fold all checks of a slot into one, namely the linear checks
/// (multiplier and interpolation equations at the query points, zero-sum check, linear part of
/// the check at alpha) and the weights of the nonlinear and table terms.
pub struct Batching {
    /// eq(upsilon, h) for each slot h, set to 0 for slots that are not posted.
    pub el: Vec<L>,
    /// Weights on the coefficients of z, on the values of P, and on the coefficients of u.
    pub w: [Vec<L>; 3],
    /// Weights on the cells of the opened columns, point by point.
    pub cw: Vec<L>,
    /// Weight of the zero-sum check.
    gs: L,
    /// Weights of the table terms of the two inputs.
    pub be: [L; 2],
    /// Weights at alpha of the gate constraints, the byte checks and the ledger row.
    wt: [L; 3],
}

/// Draws the batching challenge of step 2 from st and computes the weights; live marks the
/// posted slots (the set I).
pub fn lin(p: &Params, co: &Challenges, st: &Dg, live: &[bool]) -> Batching {
    let mut x = Xof::new("gamma", st);
    let mut el = eqv(&x.ls(p.lg), ONE);
    for i in 0..p.n {
        if !live[i] {
            el[i] = Z
        }
    }
    let (la, lm, o, gs) = (lagf(M + 1, co.al), lagf(M, co.al), p.t + 1, x.l());
    let (mut wz, mut wu, mut cw) = (vec![Z; p.k + p.s], vec![Z; p.k], vec![]);
    // At each query point: a weights the interpolation equation, b the multiplier equation.
    for &q in &co.pos {
        let (a, b, y) =
            (x.l() * !off(Defense::Col) as u64, x.l() * !off(Defense::Pin) as u64, tb().fd.basis(11, q));
        for j in 0..wz.len() {
            wz[j] += b * y[j];
            if j < p.k {
                wu[j] += a * y[j]
            }
        }
        let mut c = vz(3);
        for j in 0..co.c.len() {
            c[j % 3] = (L4(c[j % 3]) + L4(co.c[j]).mk(bk(y[j / 3]))).0
        }
        let c = wds(&mut c);
        cw.extend((0..LN).map(|l| {
            if l < M {
                a * la[l] + b * c[l]
            } else {
                let h = (l - M) / 4;
                (if h < 2 { a * la[M] * [ONE, L(0, 1)][h] + b * c[M + h] } else { b }) * (1 << (l - M) % 4)
            }
        }))
    }
    // The linear constraints, read through u, and the masks' weights at alpha.
    for l in 0..M {
        for &(j, b) in &co.lam[l] {
            wu[o + j] += b * lm[l]
        }
    }
    for (j, b) in mkw(co.al).iter().enumerate() {
        wu[o + p.om + j] += *b
    }
    // P at alpha by Lagrange over its NP values, plus gs on the values of the zero-sum check.
    let mut wp = lagf(NP, co.al);
    wp[..M].iter_mut().for_each(|w| *w += gs);
    Batching { el, w: [wz, wp, wu], cw, gs, be: [co.cm[0] * lm[ML], co.cm[1] * lm[ML]], wt: co.wts(&lm) }
}

/// The part of a slot's combined check that reads its clear data: the opened columns cols, and
/// gs times the constant lc plus the public values pb weighted by co.cm.
pub fn pubi(co: &Challenges, li: &Batching, c: &Clear, cols: &[u16]) -> L {
    let (mut a, t) = (Acc::default(), tb());
    for (x, y) in li.cw.iter().zip(cols) {
        a.mack(*x, t.e(*y))
    }
    a.mac(li.gs, co.lc + dot(&co.cm, &c.pb));
    a.red()
}

/// A slot's row for the slot sumcheck of step 4: its weight el, the linear form on z, P and u,
/// the 12 answer weights oe, the 12 forms <kappa powers, message> at the out-of-domain points,
/// u's coefficients at the cell places, the six fold forms and the slot's clear coefficients lk.
pub fn srow(
    p: &Params,
    co: &Challenges,
    li: &Batching,
    od: &[(Vec<L>, Vec<L>)],
    el: L,
    oe: &[L],
    m: [&[L]; 6],
    lk: &[L],
) -> Vec<L> {
    let mut r = vec![el, dot(&li.w[0], m[0]) + dot(&li.w[1], m[4]) + dot(&li.w[2], m[5])];
    r.extend(oe);
    r.extend((0..12).map(|j| dot(&od[j].1, m[j / 2])));
    r.extend(&m[5][p.t + 1..][..p.om]);
    r.extend(co.qs(&m[1..4].concat()));
    r.extend(lk);
    r
}

/// The polynomial g of step 4 on four lanes of a row x: the weighted answer forms plus el times
/// (lin, the nonlinear constraints and ka * be * eq(rt, e) for both inputs); ka weights the
/// table claim and rt is r_0. The clear-data term pubi is not included.
pub fn comb(p: &Params, co: &Challenges, li: &Batching, ka: L, rt: &[L], x: &[L4]) -> L4 {
    let w = &x[HD..];
    let mut a = Acc4::default();
    for j in 2..14 {
        a.mac(x[j], x[j + 12])
    }
    let e = |s: usize| {
        rt.iter().zip(&w[OE + s * p.de..]).fold(bc(ka * li.be[s]), |e, (r, w)| e * (bc(ONE + *r) + *w))
    };
    a.mac(x[0], x[1] + nonlin(p, co, w, &w[p.om..], li.wt.map(bc)) + e(0) + e(1));
    a.red()
}

/// comb at a single row over L.
pub fn comb1(p: &Params, co: &Challenges, li: &Batching, ka: L, rt: &[L], x: &[L]) -> L {
    un(comb(p, co, li, ka, rt, &x.iter().map(|x| bc(*x)).collect::<Vec<_>>()))[0]
}

/// Step 5 of Sigma: draws weights rh on the values v_i (lin, 12 answer forms, u's cells, six fold
/// forms) and returns them with the weights Y that they induce on the wires of each message.
pub fn wire(
    p: &Params,
    co: &Challenges,
    li: &Batching,
    od: &[(Vec<L>, Vec<L>)],
    st: &Dg,
) -> (Vec<L>, Vec<Vec<L>>) {
    let r = Xof::new("wire", st).ls(19 + p.om);
    let mut w: Vec<_> = p.ws().iter().map(|&n| vec![Z; n]).collect();
    let mut ad = |o: usize, at: usize, c: L, v: &[L]| {
        for (a, b) in w[o][at..].iter_mut().zip(v) {
            *a += c * *b
        }
    };
    for i in 0..3 {
        ad([0, 4, 5][i], 0, r[0], &li.w[i])
    }
    for j in 0..12 {
        ad(j / 2, 0, r[1 + j], &od[j].1)
    }
    ad(5, p.t + 1, ONE, &r[13..13 + p.om]);
    for j in 0..6 {
        ad(1 + j % 3, j / 3 * (AR[j % 3] - 1), r[13 + p.om + j], &co.lq[QO[j % 3]..QO[j % 3 + 1]])
    }
    (r, w)
}

/// Concatenates the committed messages, each padded to a multiple of 2^lp wires.
pub fn pack(p: &Params, v: &[Vec<L>]) -> Vec<L> {
    let mut o = vec![];
    for i in 0..6 {
        if !p.clr[i] {
            o.extend(&v[i]);
            o.resize(o.len().next_multiple_of(1 << p.lp), Z)
        }
    }
    o
}

/// Query points: t indices of dep bits drawn from st, sorted and deduplicated.
pub fn pcs_q(t: usize, dep: usize, st: &Dg) -> Vec<usize> {
    let mut x = Xof::new("q", st);
    let mut q: Vec<_> = (0..t).map(|_| (x.u() >> (64 - dep)) as usize).collect();
    q.sort();
    q.dedup();
    q
}

/// The adding challenge of step 7 at st: returns the weights of the two evaluation claims at
/// (rs, ra), the weight ka of u_1 against u_0, and every claim on the level-2 array as a weight
/// and one factor pair per bit: the evaluation, the two out-of-domain answers o2, and one per
/// query point in q.
pub fn claims(p: &Params, st: &Dg, rs: &[L], o2: &[L], q: &[usize]) -> (Vec<L>, L, Vec<(L, Vec<(L, L)>)>) {
    let mut x = Xof::new("l2", st);
    let (ra, ka, nb) = (x.ls(1), x.l(), p.lg + p.lp);
    let e = |r: &[L]| r.iter().map(|r| (ONE + *r, *r)).collect::<Vec<_>>();
    let mut c = vec![(ONE, e(&[rs, &ra].concat())), (x.l(), e(&o2[..nb + 1])), (x.l(), e(&o2[nb + 1..]))];
    for &i in q {
        c.push((x.l(), (0..=nb).map(|b| (ONE, if b < nb { k(tb().kd.at(b, i)) } else { ka })).collect()))
    }
    (eqv(&ra, ONE), ka, c)
}

/// Expands a weight s and one factor pair per bit into the array s * prod_b f_b(bit b).
pub fn tens(s: L, f: &[(L, L)]) -> Vec<L> {
    let mut t = vec![s; 1 << f.len()];
    for (b, x) in f.iter().enumerate() {
        for i in 0..1 << b {
            t[i + (1 << b)] = t[i] * x.1;
            if x.0 != ONE {
                t[i] = t[i] * x.0
            }
        }
    }
    t
}

/// Sum of two vectors.
pub fn vadd(a: Vec<L>, b: Vec<L>) -> Vec<L> {
    a.iter().zip(&b).map(|(x, y)| *x + *y).collect()
}

/// One sumcheck round of degree 2 on sum f*w: sends the round polynomial at 0 and at the point 2,
/// draws r with GS grinding bits, and fixes the lowest variable of f and w at r.
fn r2(tr: &mut ProverTranscript, f: &mut Vec<L>, w: &mut Vec<L>) -> L {
    let (mut a, mut b) = (Acc::default(), Acc::default());
    for (x, y) in f.chunks(2).zip(w.chunks(2)) {
        a.mac(x[0], y[0]);
        b.mac(x[0] + (x[0] + x[1]) * 2, y[0] + (y[0] + y[1]) * 2)
    }
    tr.send(&[a.red(), b.red()]);
    let r = Xof::new("r", &tr.coin(GS)).l();
    *f = fold(f, r);
    *w = fold(w, r);
    r
}

/// Leaf of the tree under R_0 at point x: hashes x and every slot's leaf digest there.
pub fn pleaf(x: usize, d: &[Dg]) -> Dg {
    hh("pos", &[bytes(&[x as u32]), bytes(d)])
}

/// Rows committed at one level of Sigma: m holds the slots' messages (empty at level 2), and cw the
/// coefficients, nr words per coefficient over 2^lm coefficients. The codeword is hashed coset by coset and not stored.
#[derive(Default)]
pub struct Committed {
    pub m: Vec<Vec<L>>,
    cw: Vec<V>,
    nr: usize,
    lm: usize,
    mk: MerkleTree,
}

/// Commits to nr rows of 2^lm coefficients, row(r, x) being word r of coefficient x, on a domain
/// of 2^(lm+lr) points (rate 2^-lr); o names the message and tweaks the hashes.
fn commit(lm: usize, lr: usize, o: usize, nr: usize, row: impl Fn(usize, usize) -> u64 + Sync) -> Committed {
    // Lay out the rows coefficient by coefficient.
    let w = (nr + 7) / 8;
    let mut cw = vz(w << lm);
    cw.par_chunks_mut(w).enumerate().for_each(|(x, c)| {
        for r in 0..nr {
            wds(c)[r] = row(r, x)
        }
    });
    // Encode each coset of 2^lm points by an additive FFT, and hash its columns into leaves.
    let mut l = vec![[0; 4]; 1 << lm + lr];
    l.par_chunks_mut(1 << lm).enumerate().for_each(|(b, d)| {
        let mut a = cw.clone();
        tb().kd.fft(&mut a, lm, b << lm, false);
        for (j, d) in d.chunks_mut(16).enumerate() {
            md16(&[nr as u64; 4], 8 + o as u32, (b << lm) + 16 * j, w, &a[16 * j * w..], d)
        }
    });
    Committed { m: vec![], cw, nr, lm, mk: MerkleTree::new(o as u32, l) }
}

impl Committed {
    /// Appends the columns of nr words at all the query points q, then the tree's sibling digests;
    /// nothing for a message sent in the clear.
    fn open(&self, q: &[usize], b: &mut Vec<u8>) {
        if self.nr > 0 {
            let w = (self.nr + 7) / 8;
            b.extend(
                q.par_iter()
                    .flat_map(|&x| {
                        let mut a = vec![Acc4::default(); w];
                        for (c, y) in self.cw.chunks(w).zip(tb().kd.basis(self.lm, x)) {
                            for i in 0..w {
                                a[i].mk(L4(c[i]), bk(y))
                            }
                        }
                        bytes(&a.iter().map(|a| a.red()).collect::<Vec<_>>())[..8 * self.nr].to_vec()
                    })
                    .collect::<Vec<u8>>(),
            );
            b.extend(bytes(&self.mk.open(q)))
        }
    }
}

/// Test switch for a cheating aggregator in Sigma: 0 honest; 6 a false slot claim
/// carried through every sumcheck, to the last column check (two levels) or to the evaluation
/// claims (one level); 7 the same, ending at the other check; 5 false values v_i only; 1 also adjusts
/// the row values y_r; 2 also adjusts the pair; 3 adjusts the pair in what is sent but not in the
/// level-2 commitment; 4 and 8 a false first or second half of the last pair at level 2, and 12 a false
/// second half of the first pair, with the right evaluation; 16 and 20 a false out-of-domain answer
/// at level 2, and 24 + 4j a false answer j at level 1.
pub static LIE: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
/// Test switch: leaf digests that replace the first digests of slot 0 before R_0 is built.
pub static MIX: std::sync::Mutex<Option<Vec<Dg>>> = std::sync::Mutex::new(None);
/// A finished batch session: what the aggregator keeps to prove and post it.
pub struct Session {
    pub p: Params,
    /// Header: height of the prefix, log batch size, payee of fees.
    pub hdr: Vec<u8>,
    /// Transcript state at the end of the session.
    pub st: Dg,
    /// Transcript bytes, with the paths under R_0 at the query points.
    pub buf: Vec<u8>,
    pub co: Challenges,
    /// Per message (z, three folds, P, u) its level-1 commitment, or an empty one if sent in clear.
    pub or: Vec<Committed>,
    /// The out-of-domain points, two per message.
    pub od: Vec<(Vec<L>, Vec<L>)>,
    pub cl: Vec<Clear>,
    /// Each slot's opened columns, or None if it dropped out.
    pub cols: Vec<Option<Vec<u16>>>,
    /// Each slot's leaf digests at the query points.
    pub dg: Vec<Vec<Dg>>,
    pub fj: Vec<L>,
    /// Test switch: a table whose contraction is posted in place of that of fj.
    pub shown: Option<Vec<L>>,
    /// Count of the bytes that one wallet uploads.
    pub up: usize,
    /// Times: R_0, pass over the table, commitments, grinding, expanding challenges.
    pub tm: [f64; 5],
}

/// Test hook for a cheating aggregator: called with a round code (11 after nf and y, 12 after the
/// device proofs, 40 after F_J, 50+o after message o), the wallets, the challenges, and F_J or the
/// first slot's message o.
pub type Hook<'a> = &'a (dyn Fn(usize, &mut [Host], &Challenges, &mut Vec<L>) + Sync);
/// Runs f on every wallet in parallel, adding its thread time to the wallet's timer t.
fn par<T: Send>(hs: &mut [Host], t: usize, f: impl Fn(usize, &mut Host) -> T + Sync) -> Vec<T> {
    hs.par_iter_mut()
        .enumerate()
        .map(|(i, h)| {
            let a = Instant::th();
            let r = f(i, h);
            h.tm[t] += Instant::th() - a;
            r
        })
        .collect()
}

/// Runs the batch session with the wallets hs against the prefix of len records of tb, with root
/// root; auth is a wallet's check of F_J, and hook a test hook.
pub fn session(
    p: &Params,
    hdr: Vec<u8>,
    root: &Dg,
    tb: &Table,
    len: usize,
    hs: &mut [Host],
    auth: &(dyn Fn(&Challenges, &[L]) -> bool + Sync),
    hook: Hook,
) -> Session {
    // Step 1: each wallet commits, giving its leaf digests at all N points.
    let mut ds = par(hs, 0, |_, h| h.commit());
    if let Some(d) = MIX.lock().unwrap().take() {
        ds[0][..d.len()].copy_from_slice(&d)
    }
    // Running count of the bytes that one wallet uploads.
    let mut up = 200 + 32 * ds[0].len();
    let mut tm = [0.; 5];
    let a = Instant::now();
    let mut cl: Vec<Clear> = hs.iter().map(|h| h.cl.clone()).collect();
    // R_0: a tree whose leaf at x hashes x and every slot's digest at x.
    let mut l = vec![[0; 4]; 1 << p.ln];
    l.par_chunks_mut(16).enumerate().for_each(|(b, o)| {
        let mut t = vec![[0; 4]; 16 * p.n];
        for i in 0..p.n {
            for j in 0..16 {
                t[j * p.n + i] = ds[i][b * 16 + j]
            }
        }
        for j in 0..16 {
            o[j] = pleaf(b * 16 + j, &t[j * p.n..][..p.n])
        }
    });
    let r0 = MerkleTree::new(98, l);
    // The first state absorbs R_0; the multipliers are drawn from it without grinding.
    let mut tr = ProverTranscript { st: start(p, &hdr, root, &cl), buf: vec![], gt: 0. };
    tr.send(&r0.root());
    tm[0] = a.elapsed().as_secs_f64();
    let (mut co, a) = (Challenges::default(), Instant::th());
    co.pin(p, &tr.st);
    co.pinx();
    tm[4] = Instant::th() - a;
    let (mut or, mut od, mut fj) = (vec![], vec![], vec![]);
    // Message o is z (0), fold message 1 to 3, P (4) or u (5), each followed by its challenge.
    for o in 0..6 {
        if o == 1 {
            // Step 3, after the record challenge: each wallet publishes nf and y, and receives the edge
            // MACs of its two neighbors in the bundle's ring.
            let mut mc = vec![];
            for b in bundles(&cl) {
                for i in 0..b.len() {
                    mc.push([
                        hs[b.start + (i + b.len() - 1) % b.len()].mac(&co, 1, 1),
                        hs[b.start + (i + 1) % b.len()].mac(&co, 0, 0),
                    ])
                }
            }
            par(hs, 2, |i, h| {
                if h.tags(&co, mc[i]).is_none() {
                    h.drop = 0;
                    h.cl.pb = vec![Z; NPUB]
                }
            });
            hook(11, hs, &co, &mut fj);
            cl = hs.iter().map(|h| h.cl.clone()).collect();
            // Ideal signatures of honest slots over the state and their bundle's public data.
            for b in bundles(&cl) {
                for i in b.clone() {
                    if hs[i].honest {
                        cl[i].sig = tsig(&cl[i].pre.msg, &amsg(&co.st, &cl[b.clone()], i - b.start))
                    }
                }
            }
            // With devices, each wallet attaches its device's proof, and the coefficients checked from it.
            if p.dev {
                let ms: Vec<Dg> = bundles(&cl)
                    .iter()
                    .flat_map(|b| (0..b.len()).map(|i| amsg(&co.st, &cl[b.clone()], i)))
                    .collect();
                par(hs, 8, |i, h| h.cl.na = authority::sign(&h.key, &ms[i], h.it.gam));
                hook(12, hs, &co, &mut fj);
                par(hs, 2, |i, h| h.cl.cf = authority::check(&h.cl.na, &ms[i]).unwrap_or_default());
                for i in 0..p.n {
                    (cl[i].na, cl[i].cf) = (hs[i].cl.na.clone(), hs[i].cl.cf.clone())
                }
                up += authority::CORE
            }
            // The public data of every slot, posted or not, with its device proof, enter the state.
            abs(&mut tr.st, bytes(&cl.iter().map(|c| c.pa()).collect::<Vec<_>>()));
            up += 8 * CT
        }
        if o == 4 {
            // Step 4 begins with the pass over the table for F_J; an honest wallet that cannot
            // authenticate F_J drops out.
            let a = Instant::now();
            fj = tb.top(p, &co, len);
            tm[1] = a.elapsed().as_secs_f64();
            hook(40, hs, &co, &mut fj);
            par(hs, 4, |_, h| {
                if h.honest && !auth(&co, &fj) {
                    h.drop = 0
                }
            });
        }
        // Collect message o; a wallet that refuses drops out and contributes zeros.
        let mut m = par(hs, [1, 3, 3, 3, 5, 6][o], |_, h| {
            match o {
                0 => h.pin(&co),
                4 => h.quick(&co, &fj),
                5 => h.line(&co),
                _ => h.fold(&co, o - 1),
            }
            .unwrap_or_else(|| {
                h.drop = 0;
                vec![Z; p.ws()[o]]
            })
        });
        up += m[0].len() * if o == 0 { 8 } else { 16 };
        hook(50 + o, hs, &co, &mut m[0]);
        // Send message o in the clear, or commit to it at level 1 of Sigma and send the answers
        // sum_h eq(zeta, h) <kappa powers, m_{o,h}> at two out-of-domain points.
        let a = Instant::now();
        let h = 1 + (o > 0) as usize;
        let (mut c, d);
        if p.clr[o] {
            if o == 0 {
                tr.send(&m.iter().flatten().map(|x| x.0).collect::<Vec<_>>())
            } else {
                tr.send(&m.concat())
            }
            c = Committed::default();
            d = vec![(vec![Z; p.lg], vec![]); 2]
        } else {
            c = commit(p.lg + p.lp, p.lr, o, (p.ws()[o] + (1 << p.lp) - 1 >> p.lp) * h, |r, x| {
                m[x % p.n].get((r / h << p.lp) + x / p.n).map_or(0, |a| if r % h == 0 { a.0 } else { a.1 })
            });
            tr.send(&c.mk.root());
            d = ood(p, o, &tr.st);
            let l = LIE.load(std::sync::atomic::Ordering::Relaxed) as usize;
            let lie = |i: usize| k((l == 24 + 8 * o + 4 * i) as u64);
            let answer = |(r, z): &(Vec<L>, Vec<L>)| {
                dot(&eqv(r, ONE), &m.iter().map(|x| dot(x, z)).collect::<Vec<_>>())
            };
            tr.send(&[answer(&d[0]) + lie(0), answer(&d[1]) + lie(1)])
        }
        c.m = m;
        tm[2] += a.elapsed().as_secs_f64();
        od.extend(d);
        or.push(c);
        // The challenge after message o, with its grinding bits.
        let (st, a) = (tr.coin(p.gr()[o]), Instant::th());
        co.next(p, o, &st);
        tm[4] += Instant::th() - a
    }
    // Step 6: the wallets open their columns at the query points; the paths under R_0 follow.
    let cols = par(hs, 6, |_, h| h.cols(&co));
    up += 2 * LN * p.t;
    tr.buf.extend(bytes(&r0.open(&co.pos)));
    tm[3] = tr.gt;
    Session {
        p: p.clone(),
        hdr,
        st: tr.st,
        buf: tr.buf,
        dg: ds.iter().map(|d| co.pos.iter().map(|&q| d[q]).collect()).collect(),
        co,
        or,
        od,
        cl,
        cols,
        fj,
        shown: None,
        up,
        tm,
    }
}

/// Recomputes a slot's leaf digests at the points pos from its opened columns c, keyed by its d.
pub fn leafs(d: &Dg, pos: &[usize], c: &[u16]) -> Vec<Dg> {
    let mut v = vz(NV * pos.len());
    for (i, c) in c.chunks(LN).enumerate() {
        hs(&mut v)[i * NV * 32..][..LN].copy_from_slice(c)
    }
    let mut o = vec![[0; 4]; pos.len()];
    for (j, o) in o.chunks_mut(16).enumerate() {
        mdx(
            d,
            T_COL,
            std::array::from_fn(|i| *pos.get(16 * j + i).unwrap_or(&0) as u32),
            NV,
            &v[16 * j * NV..],
            o,
        )
    }
    o
}

/// The state after the posted set I (live) and the posted columns enter it.
pub fn livest(st: &Dg, live: &[bool], cols: &[u16]) -> Dg {
    hh("live", &[bytes(st), bytes(live), bytes(cols)])
}

impl Session {
    /// The six messages of slot i.
    fn ms(&self, i: usize) -> [&[L]; 6] {
        std::array::from_fn(|o| &self.or[o].m[i][..])
    }

    /// The aggregator's direct check of every slot, with the batching challenge drawn from a secret
    /// key: the slot has t columns and, with devices, a proof that was checked, the leaves match, the
    /// combined algebraic check holds against F_J, and d is not repeated.
    pub fn check(&self, key: &Dg) -> Vec<bool> {
        let (p, co) = (&self.p, &self.co);
        let li = lin(p, co, key, &vec![true; p.n]);
        (0..p.n)
            .into_par_iter()
            .map(|i| {
                (|| {
                    let c = self.cols[i].as_ref()?;
                    if c.len() != LN * co.pos.len() || p.dev && self.cl[i].cf.is_empty() {
                        return None;
                    }
                    let lk = self.cl[i].lk();
                    let r = srow(p, co, &li, &self.od, ONE, &[Z; 12], self.ms(i), &lk);
                    // Table term: sum over the inputs of be times F~_J at the top bits read from u.
                    let t =
                        (0..2).fold(Z, |a, s| a + li.be[s] * mle(&self.fj, &r[HD + s * p.de + OE..][..p.de]));
                    Some(
                        leafs(&self.cl[i].d, &co.pos, c) == self.dg[i]
                            && comb1(p, co, &li, Z, &[], &r) + pubi(co, &li, &self.cl[i], c) == t
                            && self.cl[..i].iter().all(|x| x.d != self.cl[i].d),
                    )
                })() == Some(true)
            })
            .collect()
    }

    /// Proves the checks of the posted slots (live) by Sigma, and returns the transcript bytes and four
    /// times; it can be rerun for a smaller posted set.
    pub fn prove(&self, live: &[bool]) -> (Vec<u8>, [f64; 4]) {
        let (p, co) = (&self.p, &self.co);
        let a = Instant::now();
        // The posted set I and its columns enter the state; then the batching challenge of step 2.
        let cs: Vec<u16> =
            (0..p.n).filter(|&i| live[i]).flat_map(|i| self.cols[i].as_ref().unwrap().clone()).collect();
        let mut tr = ProverTranscript { st: livest(&self.st, live, &cs), buf: self.buf.clone(), gt: 0. };
        let li = lin(p, co, &tr.coin(GS), live);
        // Step 3: W(x) = sum of el * be * eq(e, x) over slots and inputs, with e the top bits read
        // from u, built from the two halves of x.
        let h = p.de / 2;
        let ev = |lo: bool| {
            let t: Vec<Vec<L>> = (0..2 * p.n)
                .into_par_iter()
                .map(|j| {
                    let e = &self.or[5].m[j / 2][p.t + 1 + j % 2 * p.de + OE..][..p.de];
                    if lo {
                        eqv(&e[..h], ONE)
                    } else {
                        eqv(&e[h..], li.el[j / 2] * li.be[j % 2])
                    }
                })
                .collect();
            (0..t[0].len())
                .into_par_iter()
                .map(|x| t.iter().map(|r| r[x]).collect::<Vec<L>>())
                .collect::<Vec<_>>()
        };
        let (el, eh) = (ev(true), ev(false));
        let mut w: Vec<L> =
            (0..1usize << p.de).into_par_iter().map(|x| dot(&eh[x >> h], &el[x & (1 << h) - 1])).collect();
        // Table sum T, then de rounds of degree 2 to r_0; at round lb-10 the contraction of F_J is
        // sent, and at the end W(r_0).
        let mut f = self.fj.clone();
        let ts = dot(&f, &w);
        tr.send(&[ts]);
        let mut rt = vec![];
        for l in 0..p.de {
            if l == p.lb - 10 {
                match &self.shown {
                    None => tr.send(&f),
                    Some(g) => tr.send(&rt.iter().fold(g.clone(), |g, r| fold(&g, *r))),
                }
            }
            rt.push(r2(&mut tr, &mut f, &mut w))
        }
        tr.send(&w);
        let t0 = a.elapsed().as_secs_f64();
        // Step 4: weights for the answers and (kl[12]) for the table claim, and each slot's row.
        let kl = Xof::new("kappa", &tr.coin(GS)).ls(13);
        let oe: Vec<_> = (0..12).map(|j| eqv(&self.od[j].0, kl[j])).collect();
        let mut x: Vec<Vec<L>> = (0..p.n)
            .into_par_iter()
            .map(|i| {
                srow(
                    p,
                    co,
                    &li,
                    &self.od,
                    li.el[i],
                    &oe.iter().map(|e| e[i]).collect::<Vec<_>>(),
                    self.ms(i),
                    &if live[i] { self.cl[i].lk() } else { vec![Z; NL] },
                )
            })
            .collect();
        let mut rs = vec![];
        // lg rounds of degree D+1 over the slots, each sending the round polynomial at D+1 points
        // other than 1, down to the mixture at r_1.
        for _ in 0..p.lg {
            let g = x
                .par_chunks(2)
                .map(|c| {
                    (0..5)
                        .flat_map(|q| {
                            let e = l4([0, 1, 2, 3].map(|j| k(4 * q + j + (q + j > 0) as u64)));
                            un(comb(
                                p,
                                co,
                                &li,
                                kl[12],
                                &rt,
                                &c[0]
                                    .iter()
                                    .zip(&c[1])
                                    .map(|(a, b)| bc(*a) + bc(*a + *b).mk(e))
                                    .collect::<Vec<_>>(),
                            ))
                        })
                        .take(D + 1)
                        .collect()
                })
                .reduce(|| vec![Z; D + 1], vadd);
            tr.send(&g);
            let r = Xof::new("r", &tr.coin(GS)).l();
            rs.push(r);
            x = x
                .par_chunks(2)
                .map(|c| c[0].iter().zip(&c[1]).map(|(a, b)| *a + r * (*b + *a)).collect())
                .collect()
        }
        let (e, lie, t1) =
            (eqv(&rs, ONE), LIE.load(std::sync::atomic::Ordering::Relaxed), a.elapsed().as_secs_f64());
        // With committed messages: the mixture of each message at r_1, packed.
        if p.tq > 0 {
            let mut v = pack(
                p,
                &self
                    .or
                    .iter()
                    .map(|o| {
                        (0..o.m[0].len())
                            .into_par_iter()
                            .map(|j| {
                                let mut a = Acc::default();
                                for i in 0..p.n {
                                    a.mac(e[i], o.m[i][j])
                                }
                                a.red()
                            })
                            .collect()
                    })
                    .collect::<Vec<_>>(),
            );
            // The values v_i: lin, the 12 answer forms, u's cells and the six fold forms; LIE may falsify
            // them.
            let (mut fm, dv) = (
                [&x[0][1..2], &x[0][14..HD + p.om + 6]].concat(),
                if lie == 6 || lie == 7 {
                    [
                        rs.iter().fold(
                            (0..p.n).filter(|&i| live[i]).fold(ts, |a, i| {
                                a + comb1(
                                    p,
                                    co,
                                    &li,
                                    Z,
                                    &[],
                                    &srow(
                                        p,
                                        co,
                                        &li,
                                        &self.od,
                                        li.el[i],
                                        &[Z; 12],
                                        self.ms(i),
                                        &self.cl[i].lk(),
                                    ),
                                ) + li.el[i] * pubi(co, &li, &self.cl[i], self.cols[i].as_ref().unwrap())
                            }),
                            |d, r| d * lag(0, D as u64 + 2, *r)[1],
                        ) * x[0][0].inv(),
                        Z,
                    ]
                } else if lie % 4 > 0 {
                    [x[0][2], x[0][0]]
                } else {
                    [Z; 2]
                },
            );
            fm[0] += dv[0];
            fm[1] += dv[1];
            // The lie keeps the last sumcheck check true.
            tr.send(&fm);
            // Step 5: weights on the values, lp rounds of degree 2, and the row values y_r.
            let (rh, w) = wire(p, co, &li, &self.od, &tr.coin(GS));
            let mut w = pack(p, &w);
            let ra: Vec<L> = (0..p.lp).map(|_| r2(&mut tr, &mut v, &mut w)).collect();
            let dy =
                ra.iter().fold(dot(&rh, &dv) * w[0].inv() * (lie != 5) as u64, |d, r| d * lag(0, 3, *r)[1]);
            v[0] += dy;
            tr.send(&v);
            rs.extend(ra);
            // Step 6: the row challenge and the pair u_0, u_1 of row combinations.
            let (c, ml) = (p.rows(&tr.st), p.n << p.lp);
            let w0: Vec<L> = (0..2 * ml)
                .into_par_iter()
                .map(|y| {
                    let (h, x, mut a) = (y / ml, y % ml, Acc::default());
                    for o in 0..6 {
                        for (m, c) in
                            self.or[o].m[x % p.n].iter().skip(x / p.n).step_by(1 << p.lp).zip(c[o].chunks(2))
                        {
                            a.mac(c[h], *m)
                        }
                    }
                    a.red()
                })
                .collect();
            let mut wv = w0.clone();
            if lie > 1 && lie < 4 || lie == 7 && p.l2 == 0 {
                for h in 0..2 {
                    wv[h * ml] += c[0][h] * dy * eq(&rs, &vec![Z; rs.len()]).inv()
                }
            }
            if lie == 12 {
                wv[ml] += rs[0];
                wv[ml + 1] += ONE + rs[0]
            }
            // One level: send the pair. Two levels (step 7): commit to it at level 2, then send its
            // answers at two out-of-domain points.
            let (mut c2, mut o2, n2) = (None, vec![], 1 << p.l2);
            if p.l2 == 0 {
                tr.send(&wv)
            } else {
                let s = if lie == 3 { &w0 } else { &wv };
                let c = commit(p.l2, p.r2, 6, 4 * ml / n2, |r, x| {
                    let a = s[r / 2 * n2 + x];
                    if r % 2 == 0 {
                        a.0
                    } else {
                        a.1
                    }
                });
                tr.send(&c.mk.root());
                c2 = Some(c);
                o2 = Xof::new("ood2", &tr.st).ls(2 * (p.lg + p.lp + 1));
                let (a, b) = o2.split_at(o2.len() / 2);
                tr.send(&[mle(&wv, a) + k((lie == 16) as u64), mle(&wv, b) + k((lie == 20) as u64)])
            }
            // The query challenge, and the columns and paths of every committed message.
            let q = pcs_q(p.tq, p.lg + p.lp + p.lr, &tr.coin(p.gq));
            for o in &self.or {
                o.open(&q, &mut tr.buf)
            }
            // Level 2: adding challenge, l2 rounds, one value per row, row challenge, pair, openings.
            if let Some(c2) = c2 {
                let cs = claims(p, &tr.coin(GS), &rs, &o2, &q);
                let mut om = cs.2.par_iter().map(|(s, f)| tens(*s, f)).reduce(|| vec![Z; 2 * ml], vadd);
                let mut f = wv.clone();
                let ra: Vec<_> = (0..p.l2).map(|_| r2(&mut tr, &mut f, &mut om)).collect();
                let (rr, df) = (
                    ra[0],
                    ra.iter().fold(
                        dot(&cs.0, &c[0]) * dy * om[0].inv() * (lie == 6 || lie == 7) as u64,
                        |d, r| d * lag(0, 3, *r)[1],
                    ),
                );
                let nf = f.len();
                f[0] += df;
                tr.send(&f);
                let c = Xof::new("rows2", &tr.st).ls(2 * f.len());
                let mut u: Vec<L> = (0..2 * n2)
                    .map(|y| {
                        let mut a = Acc::default();
                        for r in 0..nf {
                            a.mac(c[2 * r + y / n2], wv[r * n2 + y % n2])
                        }
                        a.red()
                    })
                    .collect();
                for h in 0..2 * (lie != 7) as usize {
                    u[h * n2] += c[h] * df * eq(&ra, &vec![Z; p.l2]).inv()
                }
                if lie == 4 || lie == 8 {
                    let h = (lie == 8) as usize * n2;
                    u[h] += rr;
                    u[h + 1] += ONE + rr
                }
                tr.send(&u);
                c2.open(&pcs_q(p.t2, p.l2 + p.r2, &tr.coin(p.gq)), &mut tr.buf)
            }
        }
        let t2 = a.elapsed().as_secs_f64();
        (tr.buf, [t0, t1 - t0, t2 - t1 - tr.gt, tr.gt])
    }

    /// The posting: the header; for each posted slot its statement, nullifiers, note commitments,
    /// out-edge tag if any, device proof, deposit signature if any, and opened columns; for each
    /// dropped slot its flag byte, d, the digest of its public data and its leaf digests at the
    /// query points; and last the shared part sh.
    pub fn block(&self, live: &[bool], sh: &[u8]) -> Vec<u8> {
        let mut b = self.hdr.clone();
        for i in 0..self.p.n {
            let c = &self.cl[i];
            if live[i] {
                b.extend(c.pre.by());
                b.extend(bytes(&c.w(2, CT - 2)));
                if off(Defense::Live) {
                    b.extend(bytes(&c.d));
                    b.extend(bytes(&c.pb[CT..=CT]))
                }
                if c.pre.fl & 4 > 0 {
                    b.extend(bytes(&c.pb[CT + 1..CT + 2]))
                }
                b.extend(&c.na);
                if c.pre.vb < 0 {
                    b.extend(bytes(&c.sig))
                }
                b.extend(bytes(self.cols[i].as_ref().unwrap()))
            } else {
                b.push(c.pre.fl & 1);
                b.extend(bytes(&[c.d, c.pa()]));
                b.extend(bytes(&self.dg[i]))
            }
        }
        b.extend(sh);
        b
    }
}
