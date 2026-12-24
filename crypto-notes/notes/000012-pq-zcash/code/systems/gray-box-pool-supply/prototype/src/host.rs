//! A wallet's keys and scan, its side of a batch session (Host), and the stateless device
//! that approves spends.
use crate::{authority, field::*, oracle::*, program::*, relation::*};
use std::collections::*;

/// An input of a slot: a note of an address, or a dummy.
#[derive(Clone, Default)]
pub struct Note {
    /// The address's seed s.
    pub s: Vec<u16>,
    /// The note's key k, whose output under G_2 is the note commitment's mask.
    pub k: Vec<u16>,
    /// The amount v.
    pub v: u64,
    /// The record's position i in the table.
    pub i: usize,
    /// Marks a dummy input (the bit d of the relation).
    pub dl: bool,
}

/// A dummy input: uniform s and k, amount 0, and a nearly uniform position from 1 to len-1, where
/// len is the table's length.
pub fn dummy(x: &mut Xof, len: usize) -> Note {
    Note { s: x.by(32), k: x.by(KL), v: 0, i: 1 + x.u() as usize % (len - 1), dl: true }
}

/// An account's keys.
#[derive(Clone)]
pub struct Wallet {
    /// The viewing seed vs, from which address seeds s are derived.
    pub vs: Dg,
    /// The spending key sk, as 32 byte cells.
    pub ask: Vec<u16>,
    /// The authorization key ak.
    pub ak: Vec<u16>,
    /// Whether ak is the device's public key rather than G_4(sk).
    pub dev: bool,
    /// The device's key, or a keyless placeholder.
    pub key: authority::Key,
}

impl Wallet {
    /// The account of `seed` under setup sy. vs, sk and the device key come from an XOF on a hash of
    /// the seed, the class word, the dev flag, the setup digest and the device's parameter set (on the
    /// seed alone if the Bind defense is off). ak is G_4(sk) through the program, or the device key's
    /// public bytes if dev.
    pub fn new(sy: &Setup, seed: u64, dev: bool) -> Wallet {
        let mut x = Xof::new(
            "seed",
            &if off(Defense::Bind) {
                [seed; 4]
            } else {
                hh("wallet", &[bytes(&[seed, sy.cls, dev as u64]), bytes(&sy.dg), authority::SET])
            },
        );
        let (vs, ask) = (x.d(), x.by(32));
        let key = if dev { authority::keygen(&mut x) } else { authority::keyless(&mut x) };
        Wallet {
            vs,
            ak: if dev { key.ka.iter().map(|x| *x as u16).collect() } else { sy.ak(&ask) },
            ask,
            dev,
            key,
        }
    }

    /// The seed s of address number j, hashed from vs and j.
    pub fn s(&self, j: u64) -> Vec<u16> {
        Xof::new("s", &hh("s", &[bytes(&self.vs), bytes(&[j])])).by(32)
    }

    /// Address number j, (a, ck), computed through the program.
    pub fn addr(&self, sy: &Setup, j: u64) -> Address {
        sy.addr(&self.s(j), &self.ak, self.dev, &mut rows0()).0
    }

    /// Restore from the seed: the unspent notes of addresses 0..w among the real records (positions
    /// from tb.base). For each record it derives k from ck and the record's header in hd, reads V off
    /// the first word of y, and keeps the note if the class word and y match and its nullifier is not
    /// in nf.
    pub fn scan(&self, sy: &Setup, w: u64, tb: &Table, hd: &[Vec<u8>], nf: &HashSet<Dg>) -> Vec<Note> {
        let (mut o, mut r) = (vec![], rows0());
        for j in 0..w {
            let s = self.s(j);
            let (a, nk) = sy.addr(&s, &self.ak, self.dev, &mut r);
            for (q, e) in tb.real.iter().enumerate() {
                let k = nkey(&a.ck, &hd[q]);
                let m = sy.mask(&k, &mut r);
                let v = m[0] ^ e[Y0];
                if e[0] == sy.cls
                    && rowy(&m, v, &a.a, &e[1..]) == e[Y0..]
                    && !nf.contains(&sy.nf(&nk, &k, tb.base + q, &e[1..])[..])
                {
                    o.push(Note { s: s.clone(), k, v: exponent(v).unwrap(), i: tb.base + q, dl: false })
                }
            }
        }
        o
    }
}

/// A slot's statement. fl has bits 1 (first slot of a bundle), 2 (in-edge), 4 (out-edge) and
/// 8 (public amount). ci is the intent's digest, hd the two outputs' headers of HL bytes, vb the
/// public exit (a deposit if negative) and msg the transparent account that it moves.
#[derive(Clone, Default)]
pub struct Statement {
    pub fl: u8,
    pub ci: Dg,
    pub hd: Vec<u8>,
    pub fee: u32,
    pub vb: i64,
    pub msg: Dg,
}

impl Statement {
    /// Byte encoding: the flags with bit 16 set, ci, hd and fee, and vb and msg only if bit 8 is set.
    pub fn by(&self) -> Vec<u8> {
        [
            &[self.fl | 16],
            bytes(&self.ci),
            &self.hd,
            bytes(&[self.fee]),
            &bytes(&[self.vb])[..self.fl as usize & 8],
            &bytes(&self.msg)[..4 * (self.fl as usize & 8)],
        ]
        .concat()
    }

    /// The slot's digest before bundling: a hash of the setup digest, the prefix height h, the class
    /// word, the dev flag and the encoded statement (headers left out if the Hdr defense is off).
    pub fn d0(&self, p: &Params, h: u32) -> Dg {
        let mut q = self.clone();
        if off(Defense::Hdr) {
            q.hd.clear()
        }
        hh("d0", &[bytes(&p.sy.dg), bytes(&[h, p.sy.cls as u32, p.dev as u32]), &q.by()])
    }

    /// Public values that the constraints read: gamma^net with net = vb + fee, and the two edge flags.
    pub fn lk(&self) -> Vec<L> {
        vec![
            k(gp(self.vb as i128 + self.fee as i128)),
            k(self.fl as u64 >> 1 & 1),
            k(self.fl as u64 >> 2 & 1),
        ]
    }
}

/// The digest d of each slot of a bundle: a hash of its pre-digest with the list of all of them.
pub fn ds(d0: &[Dg]) -> Vec<Dg> {
    d0.iter().map(|d| hh("d", &[bytes(d), bytes(d0)])).collect()
}

/// A slot's clear data. d is its digest and pre its statement. pb holds the public values in the
/// order of the constraint weights: two zeros, the two nullifiers (4 words each), the two note
/// commitments y (NY words each), the in- and out-edge tags, and one zero. sig is a deposit's
/// signature, na the device's proof and cf the coefficients that its check returns.
#[derive(Clone, Default)]
pub struct Clear {
    pub d: Dg,
    pub pre: Statement,
    pub pb: Vec<L>,
    pub sig: Dg,
    pub na: Vec<u8>,
    pub cf: Vec<L>,
}

impl Clear {
    /// Hash of d and the public values pb.
    pub fn pd(&self) -> Dg {
        hh("pub", &[bytes(&self.d), bytes(&self.pb)])
    }

    /// Hash of pd and the device's proof (the proof is left out if the Late defense is off, and all
    /// of it if Pub is).
    pub fn pa(&self) -> Dg {
        if off(Defense::Pub) {
            return [0; 4];
        }
        hh("pub+core", &[bytes(&self.pd()), &self.na[..self.na.len() * !off(Defense::Late) as usize]])
    }

    /// The statement's public values followed by cf, padded with zeros to NL.
    pub fn lk(&self) -> Vec<L> {
        let mut v = [self.pre.lk(), self.cf.clone()].concat();
        v.resize(NL, Z);
        v
    }

    /// The low K-words of the public values pb[a..a+n].
    pub fn w(&self, a: usize, n: usize) -> Vec<u64> {
        self.pb[a..a + n].iter().map(|x| x.0).collect()
    }
}

/// The message that the device's proof and a deposit's signature bind: a hash of the state st
/// of the record challenge and pd of every slot of the bundle b; j is the slot. With the Sig
/// defense off it is d alone, and with the Own defense off only slot j's pd enters.
pub fn amsg(st: &Dg, b: &[Clear], j: usize) -> Dg {
    if off(Defense::Sig) {
        b[j].d
    } else {
        hh(
            "auth",
            &[
                bytes(st),
                bytes(
                    &b.iter()
                        .enumerate()
                        .filter(|x| x.0 == j || !off(Defense::Own))
                        .map(|c| c.1.pd())
                        .collect::<Vec<_>>(),
                ),
            ],
        )
    }
}

/// Stand-in for a signature by transparent account acct on m: a hash of both.
pub fn tsig(acct: &Dg, m: &Dg) -> Dg {
    hh("ideal signature", &[bytes(acct), bytes(m)])
}

/// What the device is shown for a slot.
#[derive(Clone, Default)]
pub struct Intent {
    /// The outputs' addresses and amounts.
    pub out: Vec<(Address, u64)>,
    /// Per edge, gamma to the carried value, or 1 without an edge.
    pub s: [u64; 2],
    /// Per edge, the pad derived from the pair key, or 0 without an edge.
    pub nu: [L; 2],
    /// Randomness hashed into the digest ci.
    pub r: Dg,
    /// An element of L that the device's proof carries and the witness holds.
    pub gam: L,
}

impl Intent {
    /// Digest of r, x, the edge values s and the outputs.
    pub fn dg(&self, r: &Dg, x: &[u8]) -> Dg {
        hh(
            "intent",
            &[
                bytes(r),
                x,
                bytes(&self.s),
                &self
                    .out
                    .iter()
                    .flat_map(|o| [bytes(&o.0.ck), bytes(&o.0.a), bytes(&[o.1])].concat())
                    .collect::<Vec<_>>(),
            ],
        )
    }
}

/// The stateless device; all slots of the bundle b must be its own, with intents it. It rebuilds
/// the record challenge from st and checks each slot's d (prefix height h), ci, note commitments y
/// and edge tags against its intent. It accepts on an earlier token tok that matches and has not
/// expired, or if press (the user) approves the payees other than own address 0 and the
/// statements. It then proves for each own slot, and returns the retry token and its expiry.
pub fn device(
    w: &Wallet,
    p: &Params,
    h: u32,
    st: &Dg,
    b: &mut [Clear],
    it: &[Intent],
    tok: Option<(Dg, u32)>,
    press: &dyn Fn(&[(Vec<u64>, u64)], &[Statement]) -> bool,
) -> Result<(Dg, u32), &'static str> {
    // Record challenge and the bundle's digests.
    let mut co = Challenges::default();
    co.next(p, 0, st);
    let (own, mut sh, mut t) = (w.addr(&p.sy, 0), vec![], b[0].w(2, 4));
    let d = ds(&b.iter().map(|c| c.pre.d0(p, h)).collect::<Vec<_>>());
    // Check each slot against its intent; collect payees and the data of the token.
    for (j, (c, i)) in b.iter().zip(it).enumerate() {
        if c.d != d[j] || c.pre.ci != i.dg(&i.r, bytes(&i.nu)) {
            return Err("d");
        }
        for o in 0..2 {
            let (a, v) = &i.out[o];
            if v >> 52 > 0
                || c.w(CY + o * NY, NY)
                    != rowy(
                        &p.sy.mask(&nkey(&a.ck, &c.pre.hd[o * HL..][..HL]), &mut rows0()),
                        gp(*v as _),
                        &a.a,
                        &co.chi,
                    )
            {
                return Err("row");
            }
            if *a != own {
                sh.push((a.a.clone(), *v))
            }
            if c.pre.fl >> 1 + o & 1 == 1 && c.pb[CT + o] != i.nu[o] + co.ex[0] * i.s[o] {
                return Err("tag");
            }
        }
        let q = &c.pre;
        t.extend(i.dg(
            &[0; 4],
            bytes(&if off(Defense::Tok) {
                vec![q.vb as u64 + q.fee as u64]
            } else {
                [&q.msg[..], &[q.vb as u64, q.fee as u64, q.fl as u64, p.sy.cls]].concat()
            }),
        ))
    }
    // Every slot of the bundle must have an intent.
    if it.len() < b.len() && !off(Defense::Own) {
        return Err("foreign slot");
    }
    // Approve by a matching, unexpired token (expiry h + 8 when new) or by the user.
    let e = tok.map_or(h + 8, |x| x.1);
    let t = (hh("token", &[bytes(&w.ask), bytes(&t), bytes(&[e])]), e);
    if !(if tok.is_some() {
        tok == Some(t) && h <= e
    } else {
        press(&sh, &b.iter().map(|c| c.pre.clone()).collect::<Vec<_>>())
    }) {
        return Err("not confirmed");
    }
    // Prove for each own slot.
    for j in 0..it.len() {
        b[j].na = authority::sign(&w.key, &amsg(st, b, j), it[j].gam)
    }
    Ok(t)
}

/// A wallet's side of a batch session for one slot.
#[derive(Clone)]
pub struct Host {
    pub p: Params,
    /// Coefficients of all lines, read by c(l, j): rows f_1..f_m (lines 0..M), g (M..M+8) and f_0
    /// (M+8..LN).
    pub cf: Vec<V>,
    pub it: Intent,
    /// Pair keys of the in- and out-edge.
    pub ek: [Dg; 2],
    /// Each input's neighbors: the 1024 records of its block.
    pub nb: Vec<Vec<Row>>,
    /// Each input's current folded table of neighbors.
    pub tt: Vec<Vec<L>>,
    /// Each input's index in its folded table.
    pub q: [usize; 2],
    pub cl: Clear,
    /// The fold messages sent so far.
    pub m: Vec<L>,
    /// The next answer to give: 0 z, 1 nf and y, 2 to 4 the fold messages, 5 P, 6 u, 7 the columns.
    pub round: usize,
    /// An honest wallet checks edge tags and refuses a nonzero sum e in step 4; test adversaries clear it.
    pub honest: bool,
    /// The answer number (as in round) from which the wallet stops answering; 0 makes it drop out.
    pub drop: usize,
    /// Query points allowed beyond t.
    pub extra: usize,
    /// Whether step 4 adds the sum e to P's first value.
    pub adjust: bool,
    /// The sum e found in step 4.
    pub err: L,
    pub key: authority::Key,
    /// CPU times of the steps.
    pub tm: [f64; 9],
}

/// Coefficients, in lambda = Lambda_0(Z), of the multilinear extension of the table f (F_J) at
/// e + lambda g, variable by variable. On the top-bit cells W(Z) moves along such a line, with e
/// the bits and g the bits plus g's coordinates.
fn mlep(f: &[L], e: &[L], g: &[L]) -> Vec<L> {
    let mut s = f.to_vec();
    for l in 0..e.len() {
        let w = l + 1;
        let mut d = vec![Z; s.len() / (2 * w) * (w + 1)];
        let b = e[l];
        for (c, r) in s.chunks_exact(2 * w).zip(d.chunks_exact_mut(w + 1)) {
            let (x, y) = c.split_at(w);
            let mut t = Z;
            for j in 0..w {
                r[j] = t + if b == Z {
                    x[j]
                } else if b == ONE {
                    y[j]
                } else {
                    x[j] + b * (x[j] + y[j])
                };
                t = g[l] * (y[j] + x[j])
            }
            r[w] = t
        }
        s = d
    }
    s
}

/// One column: the LN lines' values at a point, padded to 32 NV cells.
pub type Col = [u16; 32 * NV];
impl Host {
    /// Sets up a slot: its intent and statement, all randomness drawn from x, and the witness.
    /// ins are the inputs and out the outputs; vb is the public exit (a deposit if negative) and msg
    /// its transparent account; ed gives per edge the carried value and pair key; (h, len) are the
    /// prefix's height and length; tp is a cheat in the witness (0 for none).
    pub fn new(
        p: &Params,
        x: &mut Xof,
        w: &Wallet,
        ins: [&Note; 2],
        out: [(&Address, u64); 2],
        fee: u32,
        vb: i64,
        msg: Dg,
        ed: [Option<(i64, Dg)>; 2],
        tb: &Table,
        (h, len): (u32, usize),
        tp: u8,
    ) -> Host {
        // Intent and statement.
        let a0 = Instant::th();
        let sy = &p.sy;
        let it = Intent {
            out: out.iter().map(|o| (o.0.clone(), o.1)).collect(),
            s: ed.map(|e| e.map_or(1, |e| gp(e.0 as _))),
            nu: ed.map(|e| e.map_or(Z, |e| Xof::new("nu", &e.1).l())),
            r: x.d(),
            gam: x.l(),
        };
        let mu = it.gam;
        let pre = Statement {
            fl: 1 | (ed[0].is_some() as u8) << 1 | (ed[1].is_some() as u8) << 2 | ((vb != 0) as u8) << 3,
            ci: it.dg(&it.r, bytes(&it.nu)),
            hd: (0..2 * HL).map(|_| x.u() as u8).collect(),
            fee,
            vb,
            msg: if vb != 0 { msg } else { [0; 4] },
        };
        // Session state; neighbors are read from the prefix.
        let mut s = Host {
            p: p.clone(),
            cf: vz(NV * 2048),
            ek: ed.map(|e| e.map_or([0; 4], |e| e.1)),
            nb: ins.iter().map(|n| (0..1024).map(|j| tb.row((n.i & !1023) + j, len)).collect()).collect(),
            tt: vec![],
            q: ins.map(|n| n.i & 1023),
            cl: Clear { d: ds(&[pre.d0(p, h)])[0], pre, ..Default::default() },
            it,
            m: vec![],
            round: 0,
            honest: true,
            drop: 99,
            extra: 0,
            adjust: false,
            err: Z,
            key: if ins[0].dl && ins[1].dl { authority::keyless(x) } else { w.key.clone() },
            tm: [0.; 9],
        };
        // Uniform cells: all lines at blinding and mask coefficients; at cell coefficients the row ML,
        // g and f_0; beyond ell, f_0 only.
        let o = p.t + 1;
        for j in 0..p.k + p.s {
            let mut u = 0;
            for l in (if j >= p.k {
                M + 8
            } else if j < o || j >= o + p.om {
                0
            } else {
                ML
            })..LN
            {
                if u < 1 << 16 {
                    u = x.u() as u128 | 1 << 64
                }
                *s.c(l, j) = u as u16;
                u >>= 16
            }
        }
        // Make each of the first eight mask cells sum to zero over the rows, through row 0.
        for j in p.om..p.om + 8 {
            *s.w(0, j) ^= (0..M).fold(0, |a, l| a ^ *s.w(l, j))
        }
        // Each input: lists 1 to 3 (list 4 on sk with input 1, unless dev), its cells, index bits, its
        // output's cells and the edge values.
        let mut r = rows0();
        for (z, n) in ins.iter().enumerate() {
            let (a, nk) = sy.addr(&n.s, &w.ak, p.dev, &mut r);
            let m = sy.mask(&n.k, &mut r);
            let mut i = ib(n.i);
            if tp == 4 {
                i[4] = 128
            }
            sy.pi.cone(2, [&nk, &n.k, &i, &nk, &nk], &mut r, tp);
            if z == 1 && !p.dev {
                sy.pi.cone(3, [&w.ask; 5], &mut r, 0)
            }
            for l in 0..RI + z {
                for j in 0..TW {
                    *s.w(z * RI + l, j) = r[l][j]
                }
            }
            let (e, v, q) = (tb.row(n.i, len), gp(n.v as _), z * IW);
            s.by(32 * z, &n.s);
            s.by(64 + KL * z, &n.k);
            s.put(q, &a.a);
            s.put(q + IV, &[v]);
            s.put(q + IC, &e[1..=NE]);
            *s.w(ML, q + ID) = n.dl as u16;
            *s.w(ML, q + IW - 1) = (tp == 4) as u16;
            s.put(
                q + IZ,
                &rowy(&m, v, &a.a, &e[1..])
                    .iter()
                    .zip(&e[Y0..])
                    .map(|(a, b)| (a ^ b) * n.dl as u64)
                    .collect::<Vec<_>>(),
            );
            for j in 0..10 + p.de {
                for l in (if j < 10 { ML } else { 0 })..M {
                    *s.w(l, p.bit(z, j)) = (n.i >> j & 1) as u16
                }
            }
            let (a, v) = out[z];
            s.put(O0 + z * OW, &a.a);
            s.put(O0 + z * OW + OM, &sy.mask(&nkey(&a.ck, &s.cl.pre.hd[z * HL..][..HL]), &mut rows0()));
            s.val(z, v);
            let (e, nu) = (s.it.s[z], s.it.nu[z]);
            s.put(SI + 4 * z, &[e]);
            s.put(SI + 12 + 8 * z, &[nu.0, nu.1])
        }
        // Byte cells of ak and sk, the device's copy of ak, the inverse in-edge carry, and gam.
        s.by(BA, &w.ak);
        if p.dev {
            for i in 0..AK {
                *s.w(ML, SI + 36 + i) = w.ak[i]
            }
        }
        s.by(BA + AK, &w.ask);
        s.put(SI + 8, &[ki(s.it.s[0])]);
        s.put(SI + 28, &[mu.0, mu.1]);
        s.tm[7] = Instant::th() - a0;
        s
    }

    /// Coefficient j of line l.
    #[inline]
    pub fn c(&mut self, l: usize, j: usize) -> &mut u16 {
        &mut hs(&mut self.cf)[(l / 32 * 2048 + j) * 32 + l % 32]
    }

    /// Cell j of row l, which follows the t+1 blinding coefficients.
    #[inline]
    pub fn w(&mut self, l: usize, j: usize) -> &mut u16 {
        self.c(l, self.p.t + 1 + j)
    }

    /// Writes words, four cells each, into row ML from cell j.
    pub fn put(&mut self, j: usize, v: &[u64]) {
        for (i, x) in v.iter().flat_map(|x| toc(*x)).enumerate() {
            *self.w(ML, j + i) = x
        }
    }

    /// Reads n words from row ML at cell j.
    pub fn get(&mut self, j: usize, n: usize) -> Vec<u64> {
        (0..n).map(|i| wc(&[0, 1, 2, 3].map(|e| *self.w(ML, j + 4 * i + e)))).collect()
    }

    /// Writes the bytes v, each with its x^16 for the byte check, to the byte cells from n.
    pub fn by(&mut self, n: usize, v: &[u16]) {
        for (i, x) in v.iter().enumerate() {
            let (l, j) = bcell(n + i);
            *self.w(l, j) = *x;
            *self.w(l, j + 1) = (0..4).fold(*x, |y, _| tb().m(y, y))
        }
    }

    /// Output o's 52 amount bits b_j and four partial products gamma^(v mod 2^13, 2^26, 2^39, 2^64).
    pub fn val(&mut self, o: usize, v: u64) {
        let q = O0 + o * OW + OB;
        for j in 0..52 {
            *self.w(ML, q + j) = (v >> j & 1) as u16
        }
        self.put(q + 52, &[13, 26, 39, 64].map(|b| gp(v as i128 & (1 << b) - 1)))
    }

    /// Column of coefficient j.
    fn col(a: &[V], j: usize) -> Col {
        unsafe { std::mem::transmute::<[V; NV], Col>(std::array::from_fn(|i| a[i * 2048 + j])) }
    }

    /// Coefficient j of g.
    pub fn g(&self, j: usize) -> L {
        wl(&Self::col(&self.cf, j)[M..])
    }

    /// Accepts answer r only if it is the next one and comes before drop, and then advances round.
    fn turn(&mut self, r: usize) -> Option<()> {
        if r >= self.drop || r != self.round {
            return None;
        }
        self.round += 1;
        Some(())
    }

    /// All lines evaluated on the 2048 points from offset o of the domain.
    fn enc(&self, o: usize) -> Vec<V> {
        let mut a = self.cf.clone();
        a.chunks_mut(2048).for_each(|a| tb().fft(a, o));
        a
    }

    /// Step 1: the leaf digests at all 2^ln points, keyed by d.
    pub fn commit(&self) -> Vec<Dg> {
        let mut o = vec![[0; 4]; 1 << self.p.ln];
        for (b, o) in o.chunks_mut(2048).enumerate() {
            let a = self.enc(b * 2048);
            for (i, o) in o.chunks_mut(16).enumerate() {
                let c: [V; 16 * NV] = std::array::from_fn(|j| a[j % NV * 2048 + i * 16 + j / NV]);
                md16(&self.cl.d, T_COL, b * 2048 + i * 16, NV, &c, o)
            }
        }
        o
    }

    /// Step 2: the coefficients of z = f_0 + sum c_l f_l, by evaluation and interpolation.
    pub fn pin(&mut self, co: &Challenges) -> Option<Vec<L>> {
        self.turn(0)?;
        let (a, t) = (self.enc(0), tb());
        let mut z: Vec<V> = (0..2048)
            .map(|x| {
                let c = Self::col(&a, x);
                let (mut s, e) =
                    (Acc::default(), unsafe { &*(co.cx.as_ptr().add(3 * x) as *const [u64; 24]) });
                for l in 0..M {
                    s.mack(k(e[l]), t.e(c[l]))
                }
                for l in 0..2 {
                    s.mack(k(e[M + l]), wc(&c[M + 4 * l..]))
                }
                bc(s.red() + k(wc(&c[M + 8..]))).0
            })
            .collect();
        t.fd.fft(&mut z, 11, 0, true);
        Some(z[..self.p.k + self.p.s].iter().map(|x| un(L4(*x))[0]).collect())
    }

    /// Tag for edge e: a hash of the pair key, the record challenge's state and its edge challenge, and
    /// role. Zero before step 2 is answered.
    pub fn mac(&self, co: &Challenges, e: usize, role: usize) -> Dg {
        if self.round < 1 {
            return [0; 4];
        }
        hh("edge", &[bytes(&self.ek[e]), bytes(&co.st), bytes(&co.ex), &[role as u8]])
    }

    /// Step 3: the public values: edge tags, the nullifiers nf = wd G_3 + i eta(chi^) + d eta', and the
    /// outputs' note commitments y under chi. macs are the neighbors' tags, checked if honest.
    pub fn tags(&mut self, co: &Challenges, macs: [Dg; 2]) -> Option<()> {
        self.turn(1)?;
        let mut b = vec![Z; NPUB];
        // Per side s: edge tag, input nullifier, output note commitment.
        for s in 0..2 {
            if self.cl.pre.fl >> 1 + s & 1 == 1 {
                if self.honest && !off(Defense::Mac) && macs[s] != self.mac(co, s, 1 - s) {
                    return None;
                }
                let n = self.get(SI + 12 + 8 * s, 2);
                b[CT + s] = L(n[0], n[1]) + co.ex[0] * self.get(SI + 4 * s, 1)[0]
            }
            let i = (0..10 + self.p.de).fold(0, |a, j| a ^ km(emb(*self.w(ML, self.p.bit(s, j))), 1 << j));
            let i = fi(i as usize);
            let n = wb(&self.p.sy.clone().pi.exp[3]
                .iter()
                .map(|&(r, c)| *self.w(s * RI + r, c))
                .collect::<Vec<_>>());
            let (e, dl) = (self.get(s * IW + IC, 4), emb(*self.w(ML, s * IW + ID)));
            for j in 0..4 {
                b[2 + 4 * s + j] = k(n[j] ^ km(i, e[j]) ^ km(dl, co.eta[j]))
            }
            let q = O0 + s * OW;
            for (j, y) in rowy(&self.get(q + OM, NY), self.get(q + OW - 4, 1)[0], &self.get(q, NA), &co.chi)
                .iter()
                .enumerate()
            {
                b[CY + s * NY + j] = k(*y)
            }
        }
        self.cl.pb = b;
        Some(())
    }

    /// Fold message l+1, for l from 0: per input, the pads plus the quotient q_(l+1) at the points
    /// a..2a-2 with a = A_(l+1), after reducing records by rho_0 (l = 0) or folding the tables by rho_l.
    pub fn fold(&mut self, co: &Challenges, l: usize) -> Option<Vec<L>> {
        self.turn(l + 2)?;
        let a = AR[l];
        if l == 0 {
            self.tt = self.nb.iter().map(|n| n.iter().map(|r| co.psi(r)).collect()).collect()
        } else {
            let (b, lr) = (AR[l - 1], lag(0, AR[l - 1] as u64, co.rho[l - 1]));
            for s in 0..2 {
                self.tt[s] = self.tt[s].chunks(b).map(|c| dot(c, &lr)).collect();
                self.q[s] /= b
            }
        }
        let lx: Vec<_> = (0..a - 1).map(|j| lag(0, a as u64, k((a + j) as u64))).collect();
        let mut o = vec![];
        for s in 0..2 {
            let (b, pd) = (self.q[s] % a, self.get(s * IW + IP + 8 * QO[l], 2 * a - 2));
            let t = &self.tt[s][self.q[s] - b..][..a];
            for j in 0..a - 1 {
                o.push(L(pd[2 * j], pd[2 * j + 1]) + (dot(t, &lx[j]) + t[b]) * ki((a + j ^ b) as u64))
            }
        }
        self.m.extend(&o);
        Some(o)
    }

    /// Step 4: P at the points emb(0..NP), from the witness, the fold messages, the public values and
    /// fj, the F_J that the caller has authenticated. Its sum over the first M points with the public
    /// terms is e; an honest wallet refuses if e is nonzero.
    pub fn quick(&mut self, co: &Challenges, fj: &[L]) -> Option<Vec<L>> {
        self.turn(5)?;
        let (p, t) = (self.p.clone(), tb());
        let (o, nw) = (p.t + 1, p.k - p.t - 1);
        let nb = (nw + 31) / 32;
        // Rows and g at cell coefficients, and the linear weights lam applied to them.
        let (mut rw, mut g) = (vz(M * nb), vec![]);
        let mut lm = vec![vec![Acc::default(); M + 1]; M];
        for j in 0..nw {
            let c = Self::col(&self.cf, o + j);
            for l in 0..M {
                hs(&mut rw)[l * nb * 32 + j] = c[l]
            }
            g.push(wl(&c[M..]))
        }
        for l in 0..M {
            for &(j, b) in &co.lam[l] {
                let c = Self::col(&self.cf, o + j);
                for q in 0..M {
                    lm[l][q].mack(b, t.e(c[q]))
                }
                lm[l][M].mac(b, g[j])
            }
        }
        let lm: Vec<Vec<L>> = lm.iter().map(|r| r.iter().map(|a| a.red()).collect()).collect();
        // Table term of each input.
        let mp: Vec<_> = (0..2)
            .map(|s| {
                let e: Vec<L> = (0..p.de).map(|j| k(t.e(*self.w(ML, OE + s * p.de + j)))).collect();
                mlep(fj, &e, &(0..p.de).map(|j| e[j] + g[OE + s * p.de + j]).collect::<Vec<_>>())
            })
            .collect();
        // Fold forms and public values.
        let ex: Vec<L4> = [co.qs(&self.m), self.cl.lk()].concat().iter().map(|x| bc(*x)).collect();
        // Evaluate four points at a time: W, masks' term, nonlinear, linear and table terms.
        let (mut r, mut f, mut w) = (vec![], vz(4 * nb), vec![bc(Z); nw]);
        static LG: std::sync::OnceLock<Vec<[Vec<L>; 3]>> = std::sync::OnceLock::new();
        for x in LG
            .get_or_init(|| {
                (0..NP as u16 + 3 & !3)
                    .map(|x| {
                        let x = k(emb(x));
                        [lagf(M + 1, x), lagf(M, x), mkw(x)]
                    })
                    .collect()
            })
            .chunks(4)
        {
            f.fill(bc(Z).0);
            for q in 0..4 {
                for l in 0..M {
                    let c = t.c(toc(x[q][0][l].0)[0]);
                    for (a, b) in f[q * nb..][..nb].iter_mut().zip(&rw[l * nb..]) {
                        *a = vm(*a, *b, c)
                    }
                }
            }
            let (h, v) = (hs(&mut f), |f: &dyn Fn(usize) -> L| l4([f(0), f(1), f(2), f(3)]));
            let l0 = v(&|q| x[q][0][M]);
            for j in 0..nw {
                w[j] = bc(g[j]).mk(l0) + l4([0, 1, 2, 3].map(|q| k(t.e(h[q * nb * 32 + j]))))
            }
            let mut a = Acc4::default();
            for j in p.om..nw {
                a.mac(w[j], v(&|q| x[q][2][j - p.om]))
            }
            let wt = [0, 1, 2, 3].map(|q| co.wts(&x[q][1]));
            r.extend(un(a.red()
                + nonlin(&p, co, &w, &ex, [0, 1, 2].map(|i| v(&|q| wt[q][i])))
                + v(&|q| {
                    let x = &x[q];
                    (0..M).fold(
                        x[1][ML] * (co.cm[0] * hor(&mp[0], x[0][M]) + co.cm[1] * hor(&mp[1], x[0][M])),
                        |s, l| s + x[1][l] * dot(&lm[l], &x[0]),
                    )
                })))
        }
        // The sum e over the M interpolation points, with the constant and public terms.
        r.truncate(NP);
        let e = r[..M].iter().fold(co.lc + dot(&co.cm, &self.cl.pb), |a, b| a + *b);
        if self.honest && e != Z {
            return None;
        }
        self.err = e;
        if self.adjust {
            r[0] += e
        }
        Some(r)
    }

    /// Step 5: the coefficients of u = W(alpha); refuses alpha in K.
    pub fn line(&mut self, co: &Challenges) -> Option<Vec<L>> {
        self.turn(6)?;
        if co.al.1 == 0 {
            return None;
        }
        let (la, t) = (lagf(M + 1, co.al), tb());
        Some(
            (0..self.p.k)
                .map(|j| {
                    let (c, mut a) = (Self::col(&self.cf, j), Acc::default());
                    for l in 0..M {
                        a.mack(la[l], t.e(c[l]))
                    }
                    a.mac(la[M], wl(&c[M..]));
                    a.red()
                })
                .collect(),
        )
    }

    /// Step 6: the columns at the query points; refuses more than t + extra points.
    pub fn cols(&mut self, co: &Challenges) -> Option<Vec<u16>> {
        self.turn(7)?;
        if co.pos.len() > self.p.t + self.extra {
            return None;
        }
        let t = tb();
        Some(
            co.pos
                .iter()
                .flat_map(|&x| {
                    let mut a = self.cf.clone();
                    for i in (0..11).rev() {
                        let c = t.c(toc(t.fd.at(i, x))[0]);
                        for v in 0..NV {
                            for j in v * 2048..v * 2048 + (1 << i) {
                                a[j] = vm(a[j], a[j + (1 << i)], c)
                            }
                        }
                    }
                    Self::col(&a, 0)[..LN].to_vec()
                })
                .collect(),
        )
    }
}

/// Joins the hosts' slots into one bundle: clears the first-slot flag of all but the first and
/// recomputes each d over the bundle at prefix height h.
pub fn bundle(hs: &mut [Host], h: u32) {
    for x in &mut hs[1..] {
        x.cl.pre.fl &= !1
    }
    for (j, d) in ds(&hs.iter().map(|x| x.cl.pre.d0(&x.p, h)).collect::<Vec<_>>()).iter().enumerate() {
        hs[j].cl.d = *d
    }
}
