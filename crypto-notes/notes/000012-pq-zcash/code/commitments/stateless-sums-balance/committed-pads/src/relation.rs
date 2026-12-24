//! The late proof for committed pads with listed hashes: statement, witness and circuit.
use base::{andc, hk, hk_in, Dg, Rng, A};
use prover::circuit::{Circuit, Cx, Kv, Mode, Shape, Witness};

/// Values lie in [-2^51, 2^51), and are committed as v + 2^51.
pub const OFFSET: u64 = 1 << 51;

/// A 256-bit salt and a 64-bit word.
#[derive(Clone, Copy)]
pub struct Opening {
    pub salt: Dg,
    pub word: u64,
}

impl Opening {
    fn words(&self) -> [u64; 5] {
        let s = self.salt;
        [s[0], s[1], s[2], s[3], self.word]
    }
}

/// What party i of k knows: its value, and one pad for each partner, in the order of the roster.
#[derive(Clone)]
pub struct Secrets {
    pub i: usize,
    pub value: Opening,
    pub pads: Vec<Opening>,
}

/// What the verifier reads: the advert, the padded value and the listed hashes of this party's pairs.
#[derive(Clone)]
pub struct Statement {
    pub i: usize,
    pub advert: Dg,
    pub z: u64,
    pub listed: Vec<Dg>,
}

impl Secrets {
    pub fn sample(k: usize, i: usize, rng: &mut Rng) -> Secrets {
        let value = Opening { salt: rng.dg(), word: rng.below(2 * OFFSET) };
        let pads = (1..k).map(|_| Opening { salt: rng.dg(), word: rng.dg()[0] }).collect();
        Secrets { i, value, pads }
    }

    /// z = v + (pads of later partners) - (pads of earlier partners), modulo 2^64.
    pub fn statement(&self) -> Statement {
        let mut z = self.value.word.wrapping_sub(OFFSET);
        for (j, p) in self.pads.iter().enumerate() {
            z = if j < self.i { z.wrapping_sub(p.word) } else { z.wrapping_add(p.word) };
        }
        Statement {
            i: self.i,
            advert: hk("value", &self.value.words()),
            z,
            listed: self.pads.iter().map(|p| hk("pair", &p.words())).collect(),
        }
    }
}

fn header(k: usize, i: usize) -> u64 {
    (k as u64) << 32 | i as u64
}

impl Statement {
    /// The proof's public words: a digest of the statement, which the circuit recomputes.
    pub fn public(&self) -> [u64; 8] {
        let mut w = vec![header(self.listed.len() + 1, self.i), self.z.wrapping_add(OFFSET)];
        w.extend(self.advert);
        w.extend(self.listed.iter().flatten());
        let d = hk("statement", &w);
        [1, d[0], d[1], d[2], d[3], 0, 0, 0]
    }
}

/// Every call is keyed BLAKE3 under a public key that names its domain, with 32 bytes of output.
fn constrain(c: &mut Cx, s: &Secrets) {
    let (value, advert) = hk_in(c, "value", &[A::N(&s.value.words())]);
    let high = andc(c, &value[4], !(2 * OFFSET - 1));
    c.eqk(&high, &Kv::default());
    let mut sum = value[4].clone();
    let mut listed = vec![];
    for (j, p) in s.pads.iter().enumerate() {
        let (pad, digest) = hk_in(c, "pair", &[A::N(&p.words())]);
        listed.extend(digest);
        // x - r = x + !r + 1
        let minus = (j < s.i) as u64;
        let (term, carry) = (pad[4].xor(&c.ck(minus.wrapping_neg())), c.ck(minus));
        sum = c.alu(&sum, &term, &carry).0;
    }
    let head = [c.ck(header(s.pads.len() + 1, s.i)), sum];
    let digest = hk_in(c, "statement", &[A::W(&head), A::W(&advert), A::W(&listed)]).1;
    c.publish(&digest);
}

/// Hash calls in the circuit for k parties, the simulation trapdoor included.
pub fn calls(k: usize) -> usize {
    let mut c = Cx::native();
    constrain(&mut c, &Secrets::sample(k, 0, &mut Rng::new(0)));
    c.n.hash
}

pub fn circuit(shape: &Shape, k: usize, i: usize) -> Circuit {
    let mut c = Cx::new(Mode::Setup, shape);
    constrain(&mut c, &Secrets::sample(k, i, &mut Rng::new(0)));
    c.finish().1.unwrap()
}

pub fn witness(shape: &Shape, s: &Secrets) -> Witness {
    let mut c = Cx::new(Mode::Witness, shape);
    constrain(&mut c, s);
    c.finish().0
}
