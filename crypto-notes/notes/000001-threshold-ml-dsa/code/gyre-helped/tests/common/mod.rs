//! A dealer for the tests of signing. It makes the key material that key generation would leave, from a stock key and
//! fresh K_i, and groups of attempts whose lane values follow the circuit's formulas, with each helper's points on
//! random polynomials through the lanes. It hides nothing, and serves tests alone.
//!
//! In most tests the *twin* of a refusal is the same run without the lie, which must pass, so that the
//! refusal has no other cause. Where a test says so, its twin is a nearby run that ends in another way.
#![allow(dead_code)]
use gyre_helped::circuit::Ready;
use gyre_helped::extension::F11;
use gyre_helped::field::{Q, add, mul, of_signed, sub};
use gyre_helped::finish::Session;
use gyre_helped::hand_off::{Handed, Request, Sender, collect, shown};
use gyre_helped::key::{HelperKey, HolderKey, N1, N2, Public, SET, V_E, V_LEN, sigma};
use gyre_helped::pack::{lane, point, weights};
use gyre_helped::sign::Signer;
use gyre_helped::wire::Abort;
use mldsa::{Stream, Xof};

const Y0: i64 = 523776;
const GAMMA2: i64 = 261888;

/// The shape of the key's own geometry: helpers m, corrupt helpers h and lanes k.
pub fn shape_of(public: &Public) -> [usize; 3] {
    [public.helpers(), public.corrupt(), public.lanes()]
}

/// Values from a label and a number.
pub struct Tape(Stream);

impl Tape {
    /// The tape of a label and a number.
    pub fn new(label: &str, number: u64) -> Tape {
        Tape(Xof::shake256().with(b"test/tape").with(label.as_bytes()).with(&number.to_le_bytes()).finish())
    }

    /// A uniform element of F_q.
    pub fn value(&mut self) -> u32 {
        loop {
            let mut b = [0u8; 4];
            self.0.squeeze(&mut b[..3]);
            let v = u32::from_le_bytes(b) & 0x7f_ffff;
            if v < Q {
                return v;
            }
        }
    }

    /// n uniform elements.
    pub fn values(&mut self, n: usize) -> Vec<u32> {
        (0..n).map(|_| self.value()).collect()
    }

    /// A value below a small bound.
    pub fn below(&mut self, bound: u32) -> u32 {
        let mut b = [0u8; 4];
        self.0.squeeze(&mut b);
        u32::from_le_bytes(b) % bound
    }

    /// 32 bytes.
    pub fn bytes(&mut self) -> [u8; 32] {
        let mut b = [0u8; 32];
        self.0.squeeze(&mut b);
        b
    }

    /// 64 bytes, as a digest.
    pub fn digest(&mut self) -> [u8; 64] {
        let mut b = [0u8; 64];
        self.0.squeeze(&mut b);
        b
    }

    /// A uniform element of F.
    pub fn ext(&mut self) -> F11 {
        F11::at(&self.values(11), 0)
    }
}

/// The shape of a key: T of N holders, m helpers with h corrupt, k lanes, and whether the helpers are the holders
/// (setting A) or other parties (setting B).
#[derive(Clone, Copy, Debug)]
pub struct Shape {
    pub t: usize,
    pub n: usize,
    pub m: usize,
    pub h: usize,
    pub k: usize,
    pub same: bool,
}

impl Shape {
    /// Setting A at T of N, h = T - 1, with k lanes.
    pub fn a(t: usize, n: usize, k: usize) -> Shape {
        Shape { t, n, m: n, h: t - 1, k, same: true }
    }
}

/// What a dealer knows: the public data, the secrets, and each party's key material in parts.
pub struct Dealt {
    pub shape: Shape,
    pub public: Public,
    pub s1: Vec<u32>,
    pub k: Vec<Vec<F11>>,
    s1_shares: Vec<Vec<u32>>,
    sigma_shares: Vec<Vec<Vec<F11>>>,
    helper_points: Vec<Vec<Vec<F11>>>,
    pair: Vec<Vec<[u8; 32]>>,
}

/// Shamir shares of degree t - 1 at the points 1..=n of each secret value.
fn shamir(secret: &[u32], t: usize, n: usize, tape: &mut Tape) -> Vec<Vec<u32>> {
    let coefficients: Vec<Vec<u32>> = (1..t).map(|_| tape.values(secret.len())).collect();
    (0..n)
        .map(|j| {
            let x = point(j);
            (0..secret.len())
                .map(|c| {
                    let mut v = 0;
                    for e in (0..coefficients.len()).rev() {
                        v = add(mul(v, x), coefficients[e][c]);
                    }
                    add(mul(v, x), secret[c])
                })
                .collect()
        })
        .collect()
}

fn flat(v: &[F11]) -> Vec<u32> {
    v.iter().flat_map(|e| e.0).collect()
}

fn unflat(v: &[u32]) -> Vec<F11> {
    (0..v.len() / 11).map(|i| F11::at(v, 11 * i)).collect()
}

/// A stock key from a fixed seed, its K_i, shares and points, and pair keys.
pub fn deal(shape: Shape, label: &str) -> Dealt {
    let mut tape = Tape::new(label, 0);
    let (mut pk, mut sk) = (vec![0u8; SET.pk_len()], vec![0u8; SET.sk_len()]);
    assert!(mldsa::keygen(SET, &tape.bytes(), &mut pk, &mut sk));
    let parts = mldsa::encode::sk_decode(SET, &sk);
    let stock = mldsa::PublicKey::expand(SET, &pk).unwrap();
    let mut a_s1 = [[0u32; 256]; 6];
    stock.a.times(&parts.s1[..5], &mut a_s1);
    let mut t = Vec::with_capacity(N2);
    for r in 0..6 {
        for j in 0..256 {
            t.push(add(a_s1[r][j], parts.s2[r][j]));
        }
    }
    let kid = tape.digest();
    let public =
        Public::new(&parts.rho, &t, &kid, [shape.n, shape.t, shape.m, shape.h, shape.k, shape.k]).unwrap();
    assert_eq!(*public.pk(), pk, "the public data encodes the stock key");
    let s1: Vec<u32> = (0..N1).map(|c| parts.s1[c / 256][c % 256]).collect();
    let k: Vec<Vec<F11>> = (0..shape.n).map(|_| (0..V_LEN).map(|_| tape.ext()).collect()).collect();
    let big_sigma = sigma(&public, &s1);
    let s1_shares = shamir(&s1, shape.t, shape.n, &mut tape);
    // sigma_shares[i][j]: holder j's share of sigma_i.
    let mut sigma_shares = Vec::new();
    for i in 0..shape.n {
        let s: Vec<F11> = (0..256).map(|p| k[i][V_E + p].times(big_sigma[p])).collect();
        let shares = shamir(&flat(&s), shape.t, shape.n, &mut tape);
        sigma_shares.push(shares.iter().map(|v| unflat(v)).collect());
    }
    // helper_points[a][i]: helper a's point of K_i + Z r_i.
    let mut helper_points = vec![Vec::new(); shape.m];
    for i in 0..shape.n {
        let secret = flat(&k[i]);
        let r: Vec<Vec<u32>> = (0..shape.h).map(|_| tape.values(secret.len())).collect();
        for a in 0..shape.m {
            let x = point(a);
            let mut z = 1;
            for s in 0..shape.k {
                z = mul(z, sub(x, lane(s)));
            }
            let v: Vec<u32> = (0..secret.len())
                .map(|c| {
                    let mut rx = 0;
                    for e in (0..shape.h).rev() {
                        rx = add(mul(rx, x), r[e][c]);
                    }
                    add(secret[c], mul(z, rx))
                })
                .collect();
            helper_points[a].push(unflat(&v));
        }
    }
    let parties = if shape.same { shape.n } else { shape.n + shape.m };
    let mut pair = vec![vec![[0u8; 32]; parties]; parties];
    for p in 0..parties {
        for q in p..parties {
            let key = tape.bytes();
            pair[p][q] = key;
            pair[q][p] = key;
        }
    }
    Dealt { shape, public, s1, k, s1_shares, sigma_shares, helper_points, pair }
}

impl Dealt {
    /// The party number of helper a.
    fn helper_party(&self, a: usize) -> usize {
        if self.shape.same { a } else { self.shape.n + a }
    }

    /// Holder j's share of s1.
    pub fn s1_share(&self, j: usize) -> &[u32] {
        &self.s1_shares[j]
    }

    /// Holder j's key.
    pub fn holder(&self, j: usize) -> HolderKey {
        let sigma = (0..self.shape.n).map(|i| self.sigma_shares[i][j].clone()).collect();
        let holders = (0..self.shape.n).map(|i| self.pair[j][i]).collect();
        let helpers = (0..self.shape.m).map(|a| self.pair[j][self.helper_party(a)]).collect();
        HolderKey::from_parts(
            &self.public,
            j,
            self.s1_shares[j].clone(),
            sigma,
            self.k[j].clone(),
            holders,
            helpers,
        )
        .unwrap()
    }

    /// Helper a's key.
    pub fn helper(&self, a: usize) -> HelperKey {
        let holders = (0..self.shape.n).map(|j| self.pair[self.helper_party(a)][j]).collect();
        HelperKey::from_parts(
            &self.public,
            a,
            self.helper_points[a].clone(),
            holders,
            self.helper_pair_keys(a),
        )
        .unwrap()
    }

    /// Helper a's pair keys with each helper, for the batches.
    pub fn helper_pair_keys(&self, a: usize) -> Vec<[u8; 32]> {
        (0..self.shape.m).map(|b| self.pair[self.helper_party(a)][self.helper_party(b)]).collect()
    }

    /// A signer for each holder.
    pub fn signers(&self) -> Vec<Signer> {
        (0..self.shape.n).map(|j| Signer::new(self.holder(j))).collect()
    }
}

/// The values of one lane in the clear.
#[derive(Clone)]
pub struct Lane {
    pub xi: Vec<u32>,
    pub x: Vec<u32>,
    pub e: Vec<u32>,
    pub m: Vec<u32>,
    pub d: Vec<u32>,
}

/// A batch: rid, each helper's groups, the lanes in the clear and the public part of each group.
pub struct Batch {
    pub rid: [u8; 64],
    pub groups: Vec<Vec<Ready>>,
    pub lanes: Vec<Vec<Lane>>,
    pub shown: Vec<Vec<u8>>,
}

/// One lane by the circuit's formulas (section 1 of the proof file).
fn one_lane(public: &Public, tape: &mut Tape) -> Lane {
    let xi = tape.values(N1);
    let m: Vec<i64> = (0..N1).map(|_| tape.below(9) as i64 - 4 + 9 * (tape.below(64) as i64 - 32)).collect();
    let mp: Vec<i64> = (0..N2).map(|_| tape.below(9) as i64 - 4 + 9 * tape.below(2) as i64 - 5).collect();
    let u: Vec<u32> = (0..N2).map(|_| tape.below(16)).collect();
    let r = tape.values(N2);
    let y: Vec<u32> = (0..N1).map(|c| of_signed(xi[c] as i64 / 8 - Y0 - m[c])).collect();
    let mut yp = [[0u32; 256]; 5];
    for c in 0..N1 {
        yp[c / 256][c % 256] = y[c];
    }
    let mut ay = [[0u32; 256]; 6];
    public.stock().a.times(&yp, &mut ay);
    let mut x = Vec::with_capacity(N2);
    let mut d = Vec::with_capacity(N2);
    let mut e = Vec::with_capacity(N2);
    for c in 0..N2 {
        let inner = add(ay[c / 256][c % 256], of_signed(mp[c] + GAMMA2));
        let xc = add(mul(16, inner), u[c]);
        let dc = sub(xc, r[c]);
        let theta = (Q - dc + 512) / 1024;
        let wrap = (r[c] / 1024 >= theta) as u32;
        x.push(xc);
        d.push(dc);
        e.push((r[c] % 16 + 32 - u[c] - wrap) % 16);
    }
    Lane { xi, x, e, m: m.iter().map(|&v| of_signed(v)).collect(), d }
}

/// Each helper's points of a polynomial of the given degree through the lane values, the rest drawn at the first
/// helpers.
fn points(table: &[Vec<u32>], lanes: &[u32], tape: &mut Tape, free: usize) -> Vec<u32> {
    let mut nodes = lanes.to_vec();
    nodes.extend((0..free).map(|_| tape.value()));
    table.iter().map(|row| row.iter().zip(&nodes).fold(0, |s, (w, v)| add(s, mul(*w, *v)))).collect()
}

/// A batch of groups, each of k lanes.
pub fn prepare(dealt: &Dealt, label: &str, count: usize) -> Batch {
    let (public, shape) = (&dealt.public, dealt.shape);
    let mut tape = Tape::new(label, 1);
    let d = public.degree();
    let all: Vec<u32> = (0..shape.m).map(point).collect();
    let table = |degree: usize| {
        let mut nodes: Vec<u32> = (0..shape.k).map(lane).collect();
        nodes.extend((0..degree + 1 - shape.k).map(point));
        weights(&nodes, &all)
    };
    let (low, high) = (table(d), table(2 * d));
    let mut groups: Vec<Vec<Ready>> = (0..shape.m).map(|_| Vec::new()).collect();
    let (mut lanes, mut shown_list) = (Vec::new(), Vec::new());
    for _ in 0..count {
        let group: Vec<Lane> = (0..shape.k).map(|_| one_lane(public, &mut tape)).collect();
        let mut per = vec![(Vec::new(), Vec::new(), Vec::new(), Vec::new()); shape.m];
        for c in 0..N1 {
            let xi =
                points(&low, &group.iter().map(|l| l.xi[c]).collect::<Vec<_>>(), &mut tape, d + 1 - shape.k);
            let m = points(
                &high,
                &group.iter().map(|l| l.m[c]).collect::<Vec<_>>(),
                &mut tape,
                2 * d + 1 - shape.k,
            );
            for a in 0..shape.m {
                per[a].0.push(xi[a]);
                per[a].3.push(m[a]);
            }
        }
        for c in 0..N2 {
            let x =
                points(&low, &group.iter().map(|l| l.x[c]).collect::<Vec<_>>(), &mut tape, d + 1 - shape.k);
            let e =
                points(&low, &group.iter().map(|l| l.e[c]).collect::<Vec<_>>(), &mut tape, d + 1 - shape.k);
            for a in 0..shape.m {
                per[a].1.push(x[a]);
                per[a].2.push(e[a]);
            }
        }
        for (a, (xi, x, e, m)) in per.into_iter().enumerate() {
            let d = group.iter().map(|l| l.d.clone()).collect();
            groups[a].push(Ready { xi, x, e, m, d, void: vec![false; shape.k], kid: dealt.public.kid() });
        }
        shown_list.push(shown(groups[0].last().unwrap()));
        lanes.push(group);
    }
    Batch { rid: tape.digest(), groups, lanes, shown: shown_list }
}

/// A sender for each helper, from a batch.
pub fn senders(dealt: &Dealt, batch: &mut Batch) -> Vec<Sender> {
    let groups = std::mem::take(&mut batch.groups);
    groups
        .into_iter()
        .enumerate()
        .map(|(a, g)| {
            Sender::from_parts(
                &dealt.public,
                dealt.helper(a),
                dealt.public.kid(),
                batch.rid,
                shape_of(&dealt.public),
                g,
            )
            .unwrap()
        })
        .collect()
}

/// A request for the named groups, signers and senders, with a fresh nonce of each signer.
pub fn request(
    dealt: &Dealt,
    signers: &mut [Signer],
    groups: &[u32],
    s: &[u32],
    h: &[u32],
    label: &str,
    n: u64,
) -> Request {
    let nonces = s
        .iter()
        .map(|&j| signers[j as usize].nonce(&Tape::new(label, 1000 + n * 64 + j as u64).bytes()).unwrap())
        .collect();
    Request {
        groups: groups.to_vec(),
        signers: s.to_vec(),
        nonces,
        level: dealt.public.level() as u32,
        senders: h.to_vec(),
    }
}

/// The public part of the named groups.
pub fn shown_of(batch: &Batch, groups: &[u32]) -> Vec<u8> {
    groups.iter().flat_map(|&g| batch.shown[g as usize].clone()).collect()
}

/// A whole hand-off: the senders' messages, the coordinator's collection and each signer's take.
pub fn hand_off(
    dealt: &Dealt,
    batch: &Batch,
    senders: &mut [Sender],
    signers: &mut [Signer],
    request: &Request,
) -> Result<(Handed, Vec<usize>), Abort> {
    let bytes = request.encode();
    let mut replies = Vec::new();
    for &a in &request.senders {
        replies.push(senders[a as usize].hand_off(&dealt.public, &bytes)?);
    }
    let handed = collect(&dealt.public, &batch.rid, &shown_of(batch, &request.groups), &bytes, &replies)?;
    let mut lens = replies.iter().map(|r| r.len()).collect::<Vec<_>>();
    for (q, &j) in request.signers.iter().enumerate() {
        signers[j as usize].take(&dealt.public, &handed.takes[q])?;
    }
    lens.dedup();
    Ok((handed, lens))
}

/// The messages of one round from the named signers.
pub fn round(
    signers: &mut [Signer],
    s: &[u32],
    step: impl Fn(&mut Signer) -> Result<Vec<u8>, Abort>,
) -> Result<Vec<Vec<u8>>, Abort> {
    s.iter().map(|&j| step(&mut signers[j as usize])).collect()
}

/// The lengths of one attempt's messages.
#[derive(Clone, Copy, Debug, Default)]
pub struct Bytes {
    pub round1: usize,
    pub round2: usize,
    pub round3: usize,
}

/// Signs the formatted message on lane s of the group at place p, with honest parties; Failed if the test fails.
pub fn attempt(
    dealt: &Dealt,
    handed: &Handed,
    signers: &mut [Signer],
    place: usize,
    s: usize,
    formatted: &[u8],
) -> Result<(Vec<u8>, Bytes), Abort> {
    let public = &dealt.public;
    let ids = handed.request.signers.clone();
    let (mut session, one) = Session::open(public, handed, place, s, formatted)?;
    let r1 = round(signers, &ids, |p| p.round1_among(public, &ids, formatted, &one))?;
    let two = session.round_two(&r1)?;
    let r2 = round(signers, &ids, |p| p.round2(public, &two))?;
    let (psi, psi2) = session.sum_two(public, &r2)?;
    let (three, passes) = session.claim_two(public, &psi, &psi2)?;
    if !passes {
        // Each signer ends the attempt too, and sends nothing.
        for &j in &ids {
            let p = &mut signers[j as usize];
            assert_eq!(p.round3(public, &three), Err(Abort::Failed));
        }
        return Err(Abort::Failed);
    }
    let r3 = round(signers, &ids, |p| p.round3(public, &three))?;
    let sig = session.finish(public, &r3)?;
    Ok((sig, Bytes { round1: r1[0].len(), round2: r2[0].len(), round3: r3[0].len() }))
}
