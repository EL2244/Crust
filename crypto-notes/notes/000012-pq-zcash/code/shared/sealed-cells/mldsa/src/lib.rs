//! The ML-DSA-87 check Vf(kd, msg) in a region, and the authority proof A of the standard-parts design.
pub mod behind;
pub mod device;
use base::{bytes, chk, hint, hk_in, on, words, Dg, A};
use flat::{Form, SignatureCheck};
use prover::circuit::*;
use prover::region::Region;
use rows::native::{self, S87};
use rows::{stock, Gad};
use std::sync::{Arc, OnceLock};

pub const ALG: u64 = 2;
pub const TEXT: &[u8; 32] = b"pq shielded test ML-DSA-87 key 1";
pub const CTX: &[u8; 6] = rows::CTX;
/// The bytes 0 and 6, then the context.
pub const CX: u64 = u64::from_le_bytes([0, 6, CTX[0], CTX[1], CTX[2], CTX[3], CTX[4], CTX[5]]);

/// The shapes of A for r = 1 to 4.
pub const SHAPES: [&str; 4] = [
    "11,52,1,1,8,1,298,6,13,38,19,4,13,24,20@71",
    "12,52,1,1,8,1,550,6,13,43,19,4,13,26,21@71",
    "12,52,1,1,8,1,401,6,13,46,21,5,13,25,20@71",
    "13,52,1,1,8,1,527,6,14,42,21,5,13,26,21@71",
];

/// The same with the seeded pin.
pub const PINNED: [&str; 4] = [
    "11,52,1,1,8,1,304,6,13,38,19,4,12,16,19/62,488,4@71",
    "12,52,1,1,8,1,296,6,13,43,20,5,12,16,19/63,483,3@71",
    "12,52,1,1,8,1,416,6,13,47,19,5,12,17,19/79,673,4@71",
    "13,52,1,1,8,1,528,6,14,42,20,5,14,15,21/106,1408,4@71",
];
/// A with three checks on the adder ring.
pub const ADDER: &str = "13,52,1,1,8,1,739,6,14,45,21,5,13,28,17@71";

/// How the ring equation is checked, and so how the key is laid out.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Ring {
    /// The product lane, on standard keys.
    Product,
    /// The product lane, with one public matrix for all keys.
    Shared,
    /// Adders in the bit lane, on standard keys.
    Adder,
}
impl Ring {
    fn variant(self) -> usize {
        match self {
            Ring::Product => 6,
            Ring::Shared => 5,
            Ring::Adder => 2,
        }
    }
    /// One check alone, for key digests, witnesses and runs outside a proof.
    pub fn single(self) -> &'static Gad {
        static G: [OnceLock<Gad>; 3] = [const { OnceLock::new() }; 3];
        G[self as usize].get_or_init(|| {
            let mut g = Gad::new(S87, self.variant(), false);
            g.r.place(&Shape::parse(SHAPES[3]));
            g
        })
    }
    pub fn alg(self) -> u64 {
        ALG + self as u64
    }
    /// kd = KH_mlk([alg], text, tr, Exp(vk))
    pub fn key_digest(self, vk: &[u8]) -> Dg {
        self.digest_of(&self.single().key_words(&native::key(&S87, vk)))
    }
    /// The digest of the words tr and Exp.
    pub fn digest_of(self, key: &[u64]) -> Dg {
        values::kh("mlk", &[&[self.alg()][..], &words(TEXT), key].concat())
    }
    /// The input words of a check. None unless Verify accepts and the signature is outside Out.
    pub fn witness(self, vk: &[u8], msg: &Dg, sig: &[u8]) -> Option<Witness> {
        let fits = vk.len() == 2592 && sig.len() == S87.siglen();
        (fits && stock::verify(&S87, vk, CTX, &bytes(msg), sig) && !out(sig)).then_some(())?;
        let w = self.unchecked(&native::key(&S87, vk), msg, &native::sig_decode(&S87, sig)?)?;
        let key: Vec<u64> = self.single().hashed().iter().map(|i| w.words[*i as usize]).collect();
        Some(Witness { verified: Some((self.digest_of(&key), *msg)), ..w })
    }
    /// The same from bytes that Verify may refuse.
    pub fn forced(self, vk: &[u8], msg: &Dg, sig: &[u8]) -> Option<Witness> {
        self.unchecked(&native::key(&S87, vk), msg, &native::sig_decode(&S87, sig)?)
    }
    /// The same words with no test of validity.
    pub fn unchecked(self, key: &native::Key, msg: &Dg, sig: &native::Sg) -> Option<Witness> {
        let g = self.single();
        let mut w = g.blank();
        w[g.usew() as usize] = CX;
        g.put_key(&mut w, key);
        Some(Witness::of(g.wit(&w, key, msg, sig)?))
    }
}
/// Whether SampleInBall reads past 136 bytes.
pub fn out(sig: &[u8]) -> bool {
    native::ball(S87.tau, &native::h(&sig[..S87.ct], 136)).is_none()
}

/// The words of one check, word 0 included.
#[derive(Clone, Default)]
pub struct Witness {
    pub words: Arc<Vec<u64>>,
    /// The key digest and message on which Verify accepted.
    verified: Option<(Dg, Dg)>,
}
impl Witness {
    pub fn of(words: Vec<u64>) -> Witness {
        Witness { words: Arc::new(words), verified: None }
    }
}

/// r checks in one region, placed for a shape.
pub struct MlDsa {
    pub ring: Ring,
    pub r: usize,
    pub region: Arc<Region>,
}
impl MlDsa {
    pub fn new(ring: Ring, r: usize, shape: &str) -> MlDsa {
        let mut g = Gad::rows(S87, ring.variant(), false, r);
        g.r.place(&Shape::parse(shape));
        MlDsa { ring, r, region: Arc::new(g.r) }
    }
}
impl SignatureCheck for MlDsa {
    type Witness = Witness;
    fn alg(&self) -> u64 {
        self.ring.alg()
    }
    fn copies(&self) -> bool {
        false
    }
    /// Outside a proof the check runs alone. In a proof its words join the region, which runs after the last check.
    fn check(&self, c: &mut Cx, j: usize, w: &Witness, kd: &Dv, msg: &Dv) {
        let g = self.ring.single();
        let mut own = if w.words.is_empty() { g.blank() } else { w.words.to_vec() };
        if c.mode == Mode::Native {
            chk(c, "ml.region", |c| c.ok &= g.r.check(&mut own));
        } else {
            c.rw[1 + j * g.span..][..g.span].copy_from_slice(&own[1..]);
        }
        let glued = |c: &mut Cx, i: u32| match c.mode {
            Mode::Native => c.ck(own[i as usize]),
            _ => c.wire(i as usize + j * g.span),
        };
        let key: Vec<Kv> = g.hashed().into_iter().map(|i| glued(c, i)).collect();
        let signed: Vec<Kv> = (g.msg..g.msg + 4).map(|i| glued(c, i)).collect();
        let cx = glued(c, g.usew());
        let head: Vec<Kv> = [&[self.alg()][..], &words(TEXT)].concat().iter().map(|x| c.ck(*x)).collect();
        let free = hint("ml.key.words", &key.iter().map(Kv::v).collect::<Vec<_>>());
        let key = if on("ml.key.words") { A::W(&key) } else { A::N(&free) };
        let digest = hk_in(c, "mlk", &[A::W(&head), key]).1;
        chk(c, "ml.key", |c| c.eqd(&digest, kd));
        chk(c, "ml.msg", |c| (0..4).for_each(|i| c.eqk(&signed[i], &msg[i])));
        chk(c, "ml.ctx", |c| {
            let k = c.ck(CX);
            c.eqk(&cx, &k)
        });
    }
    fn valid(&self, w: &Witness, kd: &Dg, msg: &Dg) -> bool {
        w.verified == Some((*kd, *msg))
    }
    fn end(&self, c: &mut Cx) {
        if c.mode != Mode::Native {
            let was = c.ok;
            c.run_region();
            if !on("ml.region") {
                c.ok = was;
            } else if was && !c.ok {
                base::need("ml.region", false);
            }
        }
    }
}
impl flat::ap::Signer for MlDsa {
    fn key_digest(&self, seed: &Dg) -> Dg {
        self.ring.key_digest(&device::Keys::new(self.ring, seed, b"", &base::Z).vk)
    }
    fn sign(&self, seed: &Dg, msg: &Dg, fresh: &Dg) -> Witness {
        let k = device::Keys::new(self.ring, seed, b"", &base::Z);
        self.ring.witness(&k.vk, msg, &k.sign(&base::Z, msg, fresh).unwrap()).unwrap()
    }
}

/// Digests of the region for r = 1 to 4, and the key digest of the key from the seed [1; 4].
const REGIONS: [Dg; 4] = [
    [0x76c052dec808a8af, 0xde5a1aac878a2e2a, 0xf6fb99b7c3ed612b, 0x7a673faa83889f4c],
    [0x6fa658a3cb7e8bf5, 0xc3807ec2f8deb835, 0x9cea83ebab3ed2b4, 0x6e6f251bd39c29db],
    [0xa43a6abf9cf90983, 0x5e182ab4322441bd, 0xa4f8592db016fdb7, 0x54ba7d913fc3a72d],
    [0x9fd17a23ccde5762, 0xaf3badf06a18f6cb, 0xa9b43dc3b61c44bc, 0x6317af396d9c6db9],
];
const KD: Dg = [0x6636d0895e70c29a, 0x1247aec9231362ad, 0x42e906d85203f5f1, 0xa0c92b063ccfe13d];
/// Start-up: the region's digest and one pair (vk, kd) against stored values.
pub fn stored_values_hold(q: &Region) -> bool {
    REGIONS.contains(&q.digest()) && device::Keys::new(Ring::Product, &[1; 4], b"", &base::Z).kd == KD
}

/// A with r checks, as a row of the registry.
pub fn entry(id: usize, ring: Ring, r: usize, shape: &str) -> (step::Entry, Arc<MlDsa>) {
    let s = Arc::new(MlDsa::new(ring, r, shape));
    let mut e = flat::entry(id, shape, Form::standard(r), s.clone());
    e.region = Some(s.region.clone());
    (e, s)
}
