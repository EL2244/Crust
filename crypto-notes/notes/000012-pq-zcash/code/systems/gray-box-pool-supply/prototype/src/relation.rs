//! Parameters, the challenges of a session, the fixed code of the relation (the ledger constraints
//! around the program), the table of records and the private sketch.
use crate::{field::*, oracle::*, program::*};
use rayon::prelude::*;
use std::arch::x86_64::*;
use std::sync::{
    atomic::{AtomicU32, Ordering::Relaxed},
    Arc,
};

/// Test switch: the Defense that a test has disabled, to show that an attack then succeeds.
/// It holds Defense::None (0) otherwise.
pub static DISABLED: AtomicU32 = AtomicU32::new(0);
/// True if the test switch DISABLED names the defense m.
pub fn off(m: Defense) -> bool {
    DISABLED.load(Relaxed) == m as u32
}

/// Names of the defenses that a test can switch off through DISABLED; None switches off nothing.
#[derive(Clone, Copy, Debug)]
pub enum Defense {
    /// Switches off nothing.
    None,
    /// The V-gate constraint p y^2 = y, which forces y = 0 where p = 0.
    Vz,
    /// The byte checks x' = x^16 and (x')^16 = x on the key bytes of s, k, ak and sk.
    Byte,
    /// The random record challenge chi: it becomes the fixed words 7, 8, and so on.
    Chi,
    /// The constraint S_in * (1/S_in) = 1, which keeps the in-edge carry nonzero.
    Sinv,
    /// The dummies' random term eta' in the nullifier: it becomes zero.
    Eta,
    /// The position factor i in the nullifier term i*eta: it becomes 1.
    NoI,
    /// The weight of the class word in rho_0, so that the lookup no longer reads it.
    Class,
    /// The random weight of the balance constraint: it becomes 1.
    Const,
    /// The bit checks b^2 = b on the 52 amount bits of each output.
    Range,
    /// The constraint d(V+1) = 0, which makes a dummy input worth nothing.
    Dv,
    /// The constraint that the slack on y-hat is zero unless the input is a dummy.
    Dz,
    /// The constraints that tie the in- and out-edge tags to the carries and pads.
    Edge,
    /// The validator's rule that a bundle is posted whole, with d and in-edge tags recomputed.
    Live,
    /// The interpolation equation u = W(alpha) at the query points.
    Col,
    /// The validator's check of the posted contraction of F_J against its sketch.
    Sketch,
    /// The validator's check that nullifiers are new and distinct.
    Nf,
    /// The rule that list 3 reads only the lookup's index bits; off, a free cell becomes bit 39 of i.
    Hi,
    /// The binding of deposit signatures and device proofs to the record challenge's state and bundle.
    Sig,
    /// The honest wallet's check of its neighbors' edge MACs before it publishes its tags.
    Mac,
    /// The outputs' headers in the slot's digest d.
    Hdr,
    /// The device term, which ties ak to the device's proof.
    Y,
    /// The multiplier equation z = f_0 + sum c_l f_l at the query points.
    Pin,
    /// The binding of the device's retry token to the statement (msg, amounts, flags, class).
    Tok,
    /// The binding of the device's message to all slots of the bundle, and its refusal of foreign slots.
    Own,
    /// The device's proof in the hash of the slot's public data, which catches a proof made late.
    Late,
    /// The column check of Sigma's opened pair at the query points.
    Pcs,
    /// The binding of a wallet's keys to the setup digest, class word and device flag.
    Bind,
    /// The V-gate constraint p^2 y = p, which forces py = 1 where p is not 0.
    Vp,
    /// The P-gate constraints y = p.
    Pg,
    /// The wiring of a program row's input cells to constants (Wc), to the byte cells of s, k and sk
    /// (Wk), to the index bits (Wi), to nk (Wn) and to earlier rows (Wr).
    Wc,
    Wk,
    Wi,
    Wn,
    Wr,
    /// The constraint a = wd(a_0 + R(nk, ak, mode)) on an input's address.
    Addr,
    /// The constraint that the byte cells of ak equal the output of list 4, or the device's copy.
    Ak,
    /// The bit check on the dummy flag d.
    Dbit,
    /// The bit checks on the index bits.
    Bits,
    /// The four steps of an output's range product.
    Prod,
    /// The nullifiers and note commitments in the state before the first fold challenge.
    Pub,
    /// The verifier's check of grinding bits, in the session, in Sigma and in the device's proof.
    Grind,
    /// The check that the hidden leaves of the device's proof are those of its second challenge.
    Delta,
    /// The last check of the sumcheck over the folded table.
    Sum,
    /// The evaluation claims on the pair that Sigma sends in the clear.
    Eval,
    /// The validator's checks on the fee and the public amount.
    Amount,
    /// The validator's checks on the batch size in the header and on the slots' flag bytes.
    Form,
    /// The validator's check that the digests d are distinct.
    Dup,
    /// The validator's check that a transparent account covers its deposits.
    Acct,
}

/// Multiplier of eta in the nullifier term i*eta of the record at position i: i itself,
/// or 1 when the NoI switch is set.
pub fn fi(i: usize) -> u64 {
    if off(Defense::NoI) {
        1
    } else {
        i as u64
    }
}

/// Number m of witness rows: RI+1 program rows per input (the list-4 row shared), plus the last row.
pub const M: usize = 2 * RI + 2;
/// Index of the last witness row, which holds the cells of the fixed code (the ledger row).
pub const ML: usize = M - 1;
/// Cells per column: the m rows, then 8 cells for g (an element of L) and 4 for f_0 (a word).
pub const LN: usize = M + 12;
/// Number of 32-lane vectors that hold one column.
pub const NV: usize = (LN + 31) / 32;
/// Number of coefficients of P, (D+1)m+1.
pub const NP: usize = (D + 1) * M + 1;
/// Fold sizes A_1, A_2, A_3 of the shape.
pub const AR: [usize; 3] = [16, 8, 8];
/// Offsets of each fold's quotient values in the list of all quotient values (A_l-1 per fold).
pub const QO: [usize; 4] = [0, 15, 22, 29];
/// Layout of the last witness row. Input s starts at s*IW: words of its address a, V (IV), chi-hat
/// (IC), the dummy bit d (ID), the slack added to y-hat on a dummy (IZ), the 10 low index bits (IB)
/// and the fold pads (IP); its last cell is read only under the Hi switch. Output s starts at
/// O0+s*OW: a'', M'' (OM), 52 amount bits and four partial products (OB). At SI: the edge words
/// S_in, S_out, 1/S_in, the pads nu_in and nu_out, the device's element gam, and a copy of ak;
/// the top index bits at OE.
pub const IV: usize = 4 * NA;
pub const IC: usize = IV + 4;
pub const ID: usize = IC + 4 * NE;
pub const IZ: usize = ID + 1;
pub const IB: usize = IZ + 4 * NY;
pub const IP: usize = IB + 10;
pub const IW: usize = IP + 233;
pub const OM: usize = 4 * NA;
pub const OB: usize = OM + 4 * NY;
pub const OW: usize = OB + 68;
pub const O0: usize = 2 * IW;
pub const SI: usize = O0 + 2 * OW;
pub const OE: usize = SI + 36 + AK;
/// The byte-check columns TW..TW+2NB end before OE.
const _: () = assert!(TW + 2 * NB <= OE);
/// Length of a slot's clear scalars: gamma^net, the two edge flags, the device's coefficients,
/// padded with zeros.
pub const NL: usize = 36;
/// (row, column) of byte number n of the keys; that cell holds x and the next holds x^16 for the
/// byte check. Bytes 0..64 are s, then k of the two inputs, then ak at BA and sk at BA+AK.
pub fn bcell(n: usize) -> (usize, usize) {
    (n / NB, TW + 2 * (n % NB))
}

/// Byte checks per program row.
pub const NB: usize = 10;
/// Byte number of the first byte of ak; the spending key sk follows at BA+AK.
pub const BA: usize = 64 + 2 * KL;
/// Index of y in a record (class word, chi, y).
pub const Y0: usize = 1 + NE;
/// Layout of a slot's public vector and of the ledger weights cm: 0..2 the lookup claims,
/// 2..10 the nullifier words, CY the two note commitments, CT and CT+1 the edge tags, CT+2 the
/// device term; NPUB is its length.
pub const CY: usize = 10;
pub const CT: usize = CY + 2 * NY;
pub const NPUB: usize = CT + 3;
/// Parameter set of a batch: the relation's dimensions and those of the argument Sigma.
#[derive(Clone, Debug)]
pub struct Params {
    /// The program, the matrix R and the class word.
    pub sy: Arc<Setup>,
    /// Slots carry the device's proof, and ak is the device's key, copied into the last row.
    pub dev: bool,
    /// log2 of the batch size n.
    pub lg: usize,
    pub n: usize,
    /// Number D_e of top index bits.
    pub de: usize,
    /// log2 of the validator's sketch length; Sigma posts F_J contracted over its lowest lb-10
    /// variables.
    pub lb: usize,
    /// log2 of the number N of evaluation points.
    pub ln: usize,
    /// Grinding bits z_x of the query points.
    pub g0: u32,
    /// Number t of query points.
    pub t: usize,
    /// Coefficients per row, ell.
    pub k: usize,
    /// Degree tau of the multipliers.
    pub s: usize,
    /// Cells used per row: OE plus the 2D_e copied top index bits.
    pub om: usize,
    /// Packing parameter kappa_2 of Sigma.
    pub lp: usize,
    /// log2 of the inverse rate at level 1 of Sigma.
    pub lr: usize,
    /// Query count t_1 at level 1.
    pub tq: usize,
    /// Grinding bits z_q of Sigma's query challenges.
    pub gq: u32,
    /// k_2 of level 2; 0 means one level.
    pub l2: usize,
    /// log2 of the inverse rate at level 2.
    pub r2: usize,
    /// Query count t_2 at level 2.
    pub t2: usize,
    /// Which of the six messages (z, three fold messages, P, u) are sent in the clear.
    pub clr: [bool; 6],
}

impl Params {
    /// Builds a set for 2^lg slots, a table of 2^lrows records (D_e = lrows-10), 2^ln points and
    /// g0 grinding bits on the query points. force makes only the second fold message clear and
    /// requires two levels; otherwise the Sigma layout with the fewest estimated bytes is chosen.
    pub fn new(
        sy: &Arc<Setup>,
        dev: bool,
        lg: usize,
        lrows: usize,
        ln: usize,
        g0: u32,
        force: bool,
    ) -> Params {
        let de = lrows - 10;
        assert!(de <= D);
        let om = OE + 2 * de;
        // Smallest t from 10, with ell and the least tau >= 50 that bound the multiplier term,
        // such that the query term reaches 128+lg-g0 bits.
        let nn = (1u64 << ln) as f64;
        let lam = 128.0 + lg as f64;
        let lc = |m: usize| (0..m).map(|i| ((nn - i as f64) / (i + 1) as f64).log2()).sum::<f64>();
        let mut t = 10;
        let (k, s) = loop {
            let k = om + 8 * (D + 1) + t + 1;
            let s = (50..)
                .find(|s| (s + 1) as f64 * (64. - ((M + 2) as f64).log2()) >= lam + lc(k + 2 * s + 1))
                .unwrap();
            let used = ((1usize << ln) / t * t) as f64;
            if t as f64 * (used / (k + 3 * s + t) as f64).log2() >= lam - g0 as f64 {
                break (k, s);
            }
            t += 1
        };
        assert!(k + s <= 2048);
        let mut p = Params {
            sy: sy.clone(),
            dev,
            lg,
            n: 1 << lg,
            de,
            lb: 17.min(lrows - 4),
            ln,
            g0,
            t,
            k,
            s,
            om,
            lp: 0,
            lr: 0,
            tq: 0,
            gq: g0 - 2,
            l2: 0,
            r2: 0,
            t2: 0,
            clr: [true; 6],
        };
        // Estimated bytes of each message sent in the clear, and query counts per rate.
        let by = |o: usize| (8 << (o > 0) as usize) as f64;
        let ws = p.ws();
        let cb = |o: usize| (ws[o] << lg) as f64 * by(o);
        let mut best: f64 = if force { f64::MAX } else { (0..6).map(cb).sum() };
        let ud = std::env::var("UNIQUE").is_ok();
        let tf = |r: usize| {
            ((130.0 - g0 as f64)
                / if ud {
                    1.0 - (1.0 + 0.5f64.powi(r as i32)).log2()
                } else {
                    r as f64 / 2.0 - 1.05f64.log2()
                })
            .ceil()
        };
        let path = |t: f64, d: usize| 32.0 * t * (d as f64 - t.log2() + 0.6);
        // Search packing, rates and level 2 for the fewest bytes.
        for lp in 0..10 {
            for lr in 3..9 {
                let tq = tf(lr);
                let tb = |o: usize| {
                    tq * (ws[o] + (1 << lp) - 1 >> lp) as f64 * by(o)
                        + path(tq, lg + lp + lr)
                        + (16 * (ws[o] >> lp) + 80) as f64
                };
                let clr: [bool; 6] = std::array::from_fn(|o| if force { o == 2 } else { cb(o) < tb(o) });
                let b: f64 = (0..6).map(|o| if clr[o] { cb(o) } else { tb(o) }).sum::<f64>()
                    + (16 * om + 36 * lp + 308) as f64;
                if lg + lr > 16 || lg + lp < 4 || lg + lp + lr > 23 {
                    continue;
                }
                for l2 in force as usize..=lg + lp {
                    for r2 in 4..11 {
                        let c = if l2 == 0 {
                            (32usize << lg + lp) as f64
                        } else {
                            (tf(r2) + 1.0) * (32usize << lg + lp - l2) as f64
                                + path(tf(r2), l2 + r2)
                                + ((32 << l2) + 36 * l2 + 80) as f64
                        };
                        if b + c < best && lg + lp + r2 <= 24 && (l2 == 0 || l2 > 3) {
                            best = b + c;
                            (p.lp, p.lr, p.tq, p.l2, p.r2, p.t2, p.clr) =
                                (lp, lr, tq as usize, l2, r2, tf(r2) as usize, clr)
                        }
                    }
                }
            }
        }
        p
    }

    /// Row challenge of Sigma from state st: two elements of L per row of each committed message,
    /// none for clear ones.
    pub fn rows(&self, st: &Dg) -> Vec<Vec<L>> {
        let mut x = Xof::new("rows", st);
        (0..6)
            .map(
                |o| {
                    if self.clr[o] {
                        vec![]
                    } else {
                        x.ls(2 * (self.ws()[o] + (1 << self.lp) - 1 >> self.lp))
                    }
                },
            )
            .collect()
    }

    /// Lengths of the six messages: z (words), the fold messages, P and u (elements of L).
    pub fn ws(&self) -> [usize; 6] {
        [self.k + self.s, 30, 14, 14, NP, self.k]
    } // z (K), three folds, P, u (L)
    /// Grinding bits of the challenge after message o: record challenge, rho_1..rho_3 (the last with
    /// beta), alpha, query points.
    pub fn gr(&self) -> [u32; 6] {
        let l = self.lg as u32;
        [l + 16, l + 5, l + 4, l + 5, l + 9, self.g0]
    }

    /// Column of index bit j of input s: the low 10 in the last row at IB, the top ones at OE.
    pub fn bit(&self, s: usize, j: usize) -> usize {
        if j < 10 {
            s * IW + IB + j
        } else {
            OE + s * self.de + j - 10
        }
    }
}

/// All challenges of a session, and weights derived from them.
#[derive(Clone, Default)]
pub struct Challenges {
    /// Coefficients of the multipliers c_1..c_r (r = m+2): coefficient j of c_(l+1) is y_j a_j^l.
    pub c: Vec<V>,
    /// The multipliers evaluated at the first 2048 points of the domain.
    pub cx: Vec<V>,
    /// The state from which the record challenge was drawn.
    pub st: Dg,
    pub chi: Vec<u64>,
    /// eta', the dummies' term.
    pub eta: Vec<u64>,
    /// The edge challenge epsilon of the tags between slots.
    pub ex: Vec<L>,
    /// rho_0, the weights that reduce a record to one element.
    pub xr: Vec<L>,
    /// rho_1..rho_3.
    pub rho: Vec<L>,
    /// Lagrange weights that evaluate q_l at rho_l from its values at A_l..2A_l-2.
    pub lq: Vec<L>,
    /// Two weights per cell for the emitted gate constraints, then the byte-check weights.
    pub gt: Vec<L>,
    /// Weights beta of the ledger constraints: first as the public vector (see CY), then others from NPUB.
    pub cm: Vec<L>,
    /// Per-row weights of the gate and of the byte-check constraints.
    pub br: Vec<L>,
    /// Per row, the weights of cells in all linear constraints.
    pub lam: Vec<Vec<(usize, L)>>,
    /// Constant term of the linear constraints.
    pub lc: L,
    /// alpha.
    pub al: L,
    /// The t query points.
    pub pos: Vec<usize>,
}

impl Challenges {
    /// Draws the multipliers from state st.
    pub fn pin(&mut self, p: &Params, st: &Dg) {
        let mut x = Xof::new("pin", st);
        self.c = vz(3 * (p.s + 1));
        for c in wds(&mut self.c).chunks_mut(24) {
            let (mut y, a) = (x.k(), x.k());
            for l in 0..M + 2 {
                c[l] = y;
                y = km(y, a)
            }
        }
    }

    /// Evaluates the multipliers at the first 2048 points.
    pub fn pinx(&mut self) {
        self.cx = self.c.clone();
        self.cx.resize(3 * 2048, bc(Z).0);
        tb().fd.fft(&mut self.cx, 11, 0, false)
    }

    /// Draws the challenge after message o from state st: record challenge (chi, eta', epsilon,
    /// rho_0), rho_l (and beta after the last fold), alpha outside K, or one query point per stratum.
    pub fn next(&mut self, p: &Params, o: usize, st: &Dg) {
        let mut x = Xof::new("coin", st);
        match o {
            0 => {
                self.st = *st;
                self.chi = (0..NE).map(|i| if off(Defense::Chi) { i as u64 + 7 } else { x.k() }).collect();
                self.eta = if off(Defense::Eta) { vec![0; 4] } else { x.d().to_vec() };
                self.ex = x.ls(1);
                self.xr = x.ls(RW);
                if off(Defense::Class) {
                    self.xr[0] = Z
                }
            }
            1..=3 => {
                let r = x.l();
                self.rho.push(r);
                let a = AR[o - 1] as u64;
                self.lq.extend(lag(a, a - 1, r));
                if o == 3 {
                    self.glue(p, &mut x)
                }
            }
            4 => {
                while self.al.1 == 0 {
                    self.al = x.l()
                }
            }
            _ => {
                let w = (1u64 << p.ln) / p.t as u64;
                self.pos = (0..p.t as u64)
                    .map(|i| loop {
                        let u = x.u();
                        if u < u64::MAX / w * w {
                            break (i * w + u % w) as usize;
                        }
                    })
                    .collect()
            }
        }
    }

    /// <rho_0, T> for a record T.
    pub fn psi(&self, r: &Row) -> L {
        dotk(&self.xr, r)
    }

    /// Weights of the 1024 low positions in F_J: products of the Lagrange values of the three digits
    /// at rho_1, rho_2, rho_3.
    pub fn wt(&self) -> Vec<L> {
        let l: Vec<_> = (0..3).map(|i| lag(0, AR[i] as u64, self.rho[i])).collect();
        (0..1024).map(|i| l[0][i & 15] * l[1][i >> 4 & 7] * l[2][i >> 7]).collect()
    }

    /// Draws beta: gate, byte-check and row weights, ledger weights cm, and the weights lam and
    /// constant lc of all linear constraints (wiring, a = wd(a0 + R(nk, ak, mode)), exports).
    fn glue(&mut self, p: &Params, x: &mut Xof) {
        // Draw the weights; a switch zeroes or fixes some of them.
        let (pi, mut lam, mut lc) = (&p.sy.pi, vec![vec![Z; p.om]; M], Z);
        self.gt = x.ls(2 * TW + 2 * NB);
        self.br = x.ls(2 * M);
        self.br[ML] = Z;
        self.br[M + ML] = Z;
        if p.dev {
            self.br[2 * RI] = Z
        }
        let mut cm = x.ls(NPUB + 300);
        if !p.dev || off(Defense::Y) {
            cm[CT + 2] = Z
        }
        if off(Defense::Vz) {
            for c in 0..TW {
                self.gt[2 * c + 1] = Z
            }
        }
        for o in &pi.ops {
            if o.t == 5 && off(Defense::Pg) || o.t == 6 && off(Defense::Vp) {
                self.gt[2 * o.c as usize] = Z
            }
        }
        if off(Defense::Byte) {
            self.gt[2 * TW..].fill(Z)
        }
        if off(Defense::Edge) {
            cm[CT] = Z;
            cm[CT + 1] = Z
        }
        if off(Defense::Const) {
            cm[NPUB] = ONE
        }
        if off(Defense::Sinv) {
            cm[NPUB + 1] = Z
        }
        // Linear constraints of each input.
        let mut ad = |c: (usize, usize), v: L| lam[c.0][c.1] += v;
        for s in 0..2 {
            let e = |n: usize, i: usize| {
                let (r, c) = pi.exp[n][i];
                (if r == RI { 2 * RI } else { s * RI + r }, c)
            };
            // Wiring: each input cell of a program row equals its source.
            for r in 0..RI + (s == 1 && !p.dev) as usize {
                for j in 0..NIN {
                    let m = match pi.wire[r][j] {
                        Source::C(_) => Defense::Wc,
                        Source::R(..) => Defense::Wr,
                        Source::I(2, _) => Defense::Wi,
                        Source::I(4, _) => Defense::Wn,
                        Source::I(..) => Defense::Wk,
                    };
                    let b = if off(m) { Z } else { x.l() };
                    ad((s * RI + r, j), b);
                    match pi.wire[r][j] {
                        Source::C(c) => lc += b * emb(c),
                        Source::R(q, c) => ad((s * RI + q, c), b),
                        Source::I(n, i) => match n {
                            0 => ad(bcell(32 * s + i), b),
                            1 => ad(bcell(64 + KL * s + i), b),
                            3 => ad(bcell(BA + AK + i), b),
                            2 => {
                                for t in 8 * i..(8 * i + 8).min(10 + p.de) {
                                    ad((ML, p.bit(s, t)), b * emb(1 << t % 8))
                                }
                                if i == 4 && off(Defense::Hi) {
                                    ad((ML, s * IW + IW - 1), b * emb(128))
                                }
                            }
                            _ => ad(e(1, i), b),
                        },
                    }
                }
            }
            // Address words: a = wd(a0 + R(nk, ak, mode)).
            for w in 0..NA {
                let b = if off(Defense::Addr) { Z } else { x.l() };
                for i in 0..4 {
                    ad((ML, s * IW + 4 * w + i), b * (1 << i))
                }
                for i in 8 * w..8 * w + 8 {
                    let b = b * bb(i % 8);
                    ad(e(0, i), b);
                    let r = &p.sy.r[i];
                    for j in 0..32 + AK {
                        ad(if j < 32 { e(1, j) } else { bcell(BA - 32 + j) }, b * emb(r[j]))
                    }
                    lc += b * km(emb(r[32 + AK]), emb(1 + p.dev as u16))
                }
            }
            // The class word and the mask M enter the lookup claim, the output of G_3 the nullifier.
            lc += cm[s] * self.xr[0] * p.sy.cls;
            for i in 0..8 * NY {
                ad(e(2, i), cm[s] * self.xr[Y0 + i / 8] * bb(i % 8))
            }
            for i in 0..32 {
                ad(e(3, i), cm[2 + 4 * s + i / 8] * bb(i % 8))
            }
            // ak bytes equal the output of list 4, or the device key's copy.
            if s == 1 {
                for i in 0..AK {
                    let b = if off(Defense::Ak) { Z } else { x.l() };
                    ad(bcell(BA + i), b);
                    ad(if p.dev { (ML, SI + 36 + i) } else { e(4, i) }, b)
                }
            }
        }
        self.lam = lam.iter().map(|r| r.iter().cloned().enumerate().filter(|x| x.1 != Z).collect()).collect();
        self.lc = lc;
        self.cm = cm
    }

    /// weights of program gates, byte checks and the ledger row at a point with Lagrange values l
    pub fn wts(&self, l: &[L]) -> [L; 3] {
        [dot(&self.br[..M], l), dot(&self.br[M..], l), l[ML]]
    }

    /// The fold-message parts of q_l(rho_l), for two inputs and three folds, from fold messages m.
    pub fn qs(&self, m: &[L]) -> Vec<L> {
        (0..6)
            .map(|j| {
                let (s, l) = (j / 3, j % 3);
                dot(&self.lq[QO[l]..QO[l + 1]], &m[2 * QO[l] + s * (AR[l] - 1)..])
            })
            .collect()
    }
}

/// Packs four cells into a word.
#[inline]
fn w4(c: &[L4]) -> L4 {
    let mut a = Acc4::default();
    for i in 1..4 {
        a.mk(c[i], bk(1 << i))
    }
    a.red() + c[0]
}

/// Packs eight cells into an element of L.
fn w8(c: &[L4]) -> L4 {
    w4(c) + w4(&c[4..]) * bc(L(0, 1))
}

/// N consecutive words.
fn ws<const N: usize>(c: &[L4]) -> [L4; N] {
    std::array::from_fn(|i| w4(&c[4 * i..]))
}

/// Random combination of the constraints on four lanes of witness values w, without public and table
/// terms: gates by wt[0], byte checks by wt[1], the last row by wt[2]. ex: the six q_l(rho_l) parts,
/// gamma^net, the in- and out-edge flags, the device's 32 coefficients and its constant.
pub fn nonlin(p: &Params, co: &Challenges, w: &[L4], ex: &[L4], wt: [L4; 3]) -> L4 {
    let (mut r, one, mut n) = (Acc4::default(), bc(ONE), NPUB + 2);
    let c = |i: usize| bc(co.cm[i]);
    let mut z = |r: &mut Acc4, m: Defense, x: L4| {
        if !off(m) {
            r.mac(c(n), x)
        }
        n += 1
    };
    let (si, so) = (w4(&w[SI..]), w4(&w[SI + 4..]));
    let (mut vi, mut vo) = (si, so * ex[6]);
    let chi: [L4; NE] = std::array::from_fn(|i| bk(co.chi[i]));
    // Each input: claim phi_J, dummy constraints, index bits, nullifier.
    for s in 0..2 {
        let x = &w[s * IW..];
        let (v, ch, dl, sl) = (w4(&x[IV..]), ws::<NE>(&x[IC..]), x[ID], ws::<NY>(&x[IZ..]));
        let t = tag(v, &ws::<NA>(x), &ch);
        let (mut f, mut ix) = (Acc4::default(), Acc4::default());
        vi = vi * v;
        for j in 0..NE {
            f.mac(ch[j], bc(co.xr[1 + j]))
        }
        for j in 0..NY {
            f.mac(t[j] + sl[j], bc(co.xr[Y0 + j]));
            z(&mut r, Defense::Dz, sl[j] * (dl + one))
        }
        z(&mut r, Defense::Dbit, dl.sq() + dl);
        z(&mut r, Defense::Dv, dl * (v + one));
        for l in 0..3 {
            let (mut q, mut b, o) = (Acc4::default(), Acc4::default(), [0, 4, 7, 10]);
            for i in QO[l]..QO[l + 1] {
                q.mac(bc(co.lq[i]), w8(&x[IP + 8 * i..]))
            }
            for j in o[l]..o[l + 1] {
                b.mk(x[IB + j], bk(1 << j - o[l]))
            }
            f.mac(b.red() + bc(co.rho[l]), q.red() + ex[3 * s + l])
        }
        for j in 0..10 + p.de {
            let b = w[p.bit(s, j)];
            z(&mut r, Defense::Bits, b.sq() + b);
            ix.mk(b, bk(1 << j))
        }
        let ix = if off(Defense::NoI) { one } else { ix.red() };
        r.mac(c(s), f.red());
        for j in 0..4 {
            r.mac(c(2 + 4 * s + j), ix * ch[j] + dl.mk(bk(co.eta[j])))
        }
        // Each output: range product in four steps and note commitment; then its edge tag.
        let x = &w[O0 + s * OW..];
        let (mut pr, mut g) = (one, 2);
        for j in 0..52 {
            let b = x[OB + j];
            z(&mut r, Defense::Range, b.sq() + b);
            pr = pr * (one + b.mk(bk(g ^ 1)));
            g = km(g, g);
            if j % 13 == 12 {
                let q = w4(&x[OB + 52 + j / 13 * 4..]);
                z(&mut r, Defense::Prod, q + pr);
                pr = q
            }
        }
        vo = vo * pr;
        let t = tag(pr, &ws::<NA>(x), &chi);
        for j in 0..NY {
            r.mac(c(CY + s * NY + j), t[j] + w4(&x[OM + 4 * j..]))
        }
        let e = [si, so][s];
        r.mac(c(CT + s), ex[7 + s] * (w8(&w[SI + 12 + 8 * s..]) + e * bc(co.ex[0]) + e + one) + e + one)
    }
    // Device term, unless both inputs are dummies.
    if p.dev {
        let mut a = Acc4::default();
        for i in 0..AK {
            a.mac(ex[9 + i], w[SI + 36 + i])
        }
        r.mac(c(CT + 2), (one + w[ID] * w[IW + ID]) * (a.red() + w8(&w[SI + 28..]) + ex[41]))
    }
    // Balance, 1/S_in, byte checks, and the weighted sum.
    r.mac(c(NPUB), vi + vo);
    r.mac(c(NPUB + 1), si * w4(&w[SI + 8..]) + one);
    let mut b = Acc4::default();
    for j in 0..2 * NB {
        b.mac(bc(co.gt[2 * TW + j]), w[TW + j].sq().sq().sq().sq() + w[TW + (j ^ 1)])
    }
    wt[0] * p.sy.pi.emit(&p.sy.ec, &co.gt, w) + wt[1] * b.red() + wt[2] * r.red()
}

/// Weights at x of the 8(D+1) mask cells in P: v(x)^j times the basis element of the cell,
/// where v vanishes on the m interpolation points and j is the mask's number.
pub fn mkw(x: L) -> Vec<L> {
    let v = (0..M as u16).fold(ONE, |a, l| a * (x + k(emb(l))));
    let mut c = ONE;
    (0..8 * (D + 1))
        .map(|i| {
            if i > 0 && i % 8 == 0 {
                c = c * v
            }
            c * [ONE, L(0, 1)][i / 4 % 2] * (1 << i % 4)
        })
        .collect()
}

/// The table of records as the aggregator holds it; positions 0 and >= len read as zero, positions
/// below base hold synthetic records.
#[derive(Default, Clone)]
pub struct Table {
    /// y words of up to 2^22 synthetic positions.
    pub pool: Arc<Vec<V>>,
    /// Number of synthetic positions.
    pub base: usize,
    /// Records appended by postings.
    pub real: Vec<Row>,
}

impl Table {
    /// A table with base synthetic positions.
    pub fn new(base: usize) -> Table {
        let mut v = vz(base.next_power_of_two().min(1 << 22) * NY / 8);
        v.par_chunks_mut(1024).enumerate().for_each(|(i, c)| {
            let mut x = Xof::new("synthetic", &[i as u64; 4]);
            wds(c).iter_mut().for_each(|w| *w = x.u())
        });
        Table { pool: Arc::new(v), base, real: vec![] }
    }

    pub fn len(&self) -> usize {
        self.base + self.real.len()
    }

    /// Mixing constant for synthetic records.
    fn tw(i: usize) -> u64 {
        (i as u64 + 1).wrapping_mul(0x9E3779B97F4A7C15)
    }

    /// Record at position i of a prefix of length len; a synthetic record has class word 1, chi shared
    /// by its 1024 positions, and y from the buffer.
    #[inline]
    pub fn row(&self, i: usize, len: usize) -> Row {
        if i >= len || i == 0 {
            return [0; RW];
        }
        if i >= self.base {
            return self.real[i - self.base];
        }
        let y = unsafe { (self.pool.as_ptr() as *const u64).add((i & 0x3fffff) * NY) };
        std::array::from_fn(|j| {
            if j == 0 {
                1
            } else if j <= NE {
                Self::tw(i >> 10 << 4 | j)
            } else {
                unsafe { *y.add(j - NE - 1) ^ Self::tw(i >> 22) }
            }
        })
    }

    /// F_J of the prefix of length len: for each top-bits value, the wt-weighted sum of psi over its
    /// 1024 positions.
    pub fn top(&self, p: &Params, co: &Challenges, len: usize) -> Vec<L> {
        let wt = co.wt();
        let n = 128 * NY;
        let (mut a, mut b) = (vz(n), vz(n));
        for i in 0..8 * n {
            let w = wt[i / NY] * co.xr[Y0 + i % NY];
            wds(&mut a)[i] = w.0;
            wds(&mut b)[i] = w.1
        }
        (0..1usize << p.de)
            .into_par_iter()
            .map(|x| {
                // Block 0 and blocks that reach base: record by record.
                if x == 0 || x + 1 << 10 > self.base {
                    let mut s = Acc::default();
                    for i in x << 10..len.min(x + 1 << 10) {
                        s.mac(wt[i & 1023], co.psi(&self.row(i, len)))
                    }
                    s.red()
                } else {
                    // Synthetic block: y terms in bulk; class and chi once, since the weights sum to 1.
                    unsafe {
                        let (mut s, mut t, c) =
                            (bc(Z).0, bc(Z).0, _mm512_set1_epi64(Self::tw(x >> 12) as i64));
                        for ((y, a), b) in self.pool[(x & 4095) * n..][..n].iter().zip(&a).zip(&b) {
                            let y = _mm512_xor_si512(*y, c);
                            s = _mm512_ternarylogic_epi64(
                                s,
                                _mm512_clmulepi64_epi128(y, *a, 0),
                                _mm512_clmulepi64_epi128(y, *a, 17),
                                0x96,
                            );
                            t = _mm512_ternarylogic_epi64(
                                t,
                                _mm512_clmulepi64_epi128(y, *b, 0),
                                _mm512_clmulepi64_epi128(y, *b, 17),
                                0x96,
                            )
                        }
                        un(std::mem::transmute::<_, Acc4>(A3(s, t)).red())
                            .iter()
                            .fold(dotk(&co.xr[..=NE], &self.row(x << 10, len)), |a, b| a + *b)
                    }
                }
            })
            .collect()
    }
}

/// Accumulator from two halves.
#[allow(non_snake_case)]
fn A3(a: V, b: V) -> [V; 3] {
    [a, b, bc(Z).0]
}

/// Private sketch: S[lo] = sum over hi of c_hi T_{hi 2^lb + lo}, with secret coefficients c_hi.
#[derive(Clone)]
pub struct Sketch {
    /// Secret key of the coefficients.
    key: Dg,
    pub lb: usize,
    pub s: Vec<[L; RW]>,
}

impl Sketch {
    /// Coefficients c_hi for hi = a..a+n.
    fn coef(&self, a: usize, n: usize) -> Vec<L> {
        let mut v = vec![Z; n];
        hb(&self.key, T_PRF, n, |i| (a + i) as u32, |_| [0; 8], |i, o| v[i] = L(o[0], o[1]));
        v
    }

    /// Sketch of all records of table t.
    pub fn new(key: Dg, lb: usize, t: &Table) -> Sketch {
        let mut k = Sketch { key: hh("sketch", &[bytes(&key), bytes(&[lb, RW])]), lb, s: vec![] };
        let n = t.len();
        let c = k.coef(0, (n >> lb) + 1);
        let mut s = vec![[Z; RW]; 1 << lb];
        s.par_chunks_mut(16).enumerate().for_each(|(b, o)| {
            let mut a = [[Acc::default(); RW]; 16];
            for h in 0..c.len() {
                for j in 0..16 {
                    let r = t.row((h << lb) + b * 16 + j, n);
                    for e in 0..RW {
                        a[j][e].mack(c[h], r[e])
                    }
                }
            }
            for j in 0..16 {
                o[j] = a[j].map(|x| x.red())
            }
        });
        k.s = s;
        k
    }

    /// Adds the records appended at positions i onwards.
    pub fn add(&mut self, i: usize, rows: &[Row]) {
        let h = i >> self.lb;
        let c = self.coef(h, (i + rows.len() >> self.lb) - h + 1);
        for (j, r) in rows.iter().enumerate() {
            for e in 0..RW {
                self.s[i + j & (1 << self.lb) - 1][e] += c[(i + j >> self.lb) - h] * r[e]
            }
        }
    }

    /// Checks a posted contraction g of F_J for the prefix of length a, with the lowest lb-10 top
    /// variables fixed at r; late are the records appended after that prefix.
    pub fn check(&self, co: &Challenges, r: &[L], g: &[L], a: usize, late: &[Row]) -> bool {
        let n = g.len().max((a + late.len() >> self.lb) + 1);
        let (wt, e, c) = (co.wt(), eqv(r, ONE), self.coef(0, n));
        let w6: Vec<L> = wt.iter().flat_map(|w| co.xr.iter().map(|x| *w * *x)).collect();
        let mut s = dot(&self.s.chunks(1024).map(|b| dot(b.as_flattened(), &w6)).collect::<Vec<_>>(), &e);
        // Remove the late records' share. They may lie beyond the end of the shape's table.
        for (j, x) in late.iter().enumerate() {
            let i = a + j;
            s += co.psi(x) * wt[i & 1023] * e[(i & (1 << self.lb) - 1) >> 10] * c[i >> self.lb]
        }
        s == dot(g, &c)
    }
}
