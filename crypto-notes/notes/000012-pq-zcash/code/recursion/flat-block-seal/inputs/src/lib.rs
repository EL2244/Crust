//! The verifier of the BLAKE3 wallet proof as a layered circuit, for the seal's cost model.
pub mod backward;
pub mod call;
pub mod claims;
pub mod form;
pub mod trace;

use prover::{circuit::*, hash::*, prove::*};

/// Identifier of the sample wallet circuit.
pub const ID: u64 = 5;
/// The main shape (1,466 calls) and the largest (1,679 calls).
pub const MAIN: &str = "11,49,1,1,8,0,512,6,12,48,18,4,12,28,19";
pub const LARGEST: &str = "12,49,1,1,8,0,128,6,13,48,19,4,13,28,19,3,12,24,13";

/// A chain of Merkle steps with private positions that fills the shape.
pub fn sample(c: &mut Cx, sh: &Shape, seed: u64, id: u64) {
    c.id = id % 256;
    let mut acc = c.digest(&[seed, 2, 3, 4]);
    let zero = c.ck(0);
    for i in 0..(sh.cap() - sh.zb() - 1) as u64 {
        let p = acc[0].v() % 3;
        let (e1, e2) = (c.bit(p == 1), c.bit(p == 2));
        c.enforce(e1.f(), e2.f(), zero.f());
        let t = c.ck(tweak(T_APP, 0, id, i));
        acc = c.node(&t, &acc, &e1, &e2, [&[i, seed, 1, 2], &[9, 9, seed, i]]);
    }
    for i in 0..4 {
        c.public(1 + i, &acc[i]);
    }
}

pub fn wallet_circuit(sh: &Shape, id: u64) -> Circuit {
    let mut c = Cx::new(Mode::Setup, sh);
    sample(&mut c, sh, 1, id);
    c.finish().1.unwrap()
}

/// Public words and proof of the sample circuit.
pub fn wallet_proof(ci: &Circuit, key: &Dg, seed: u64, id: u64) -> ([u64; 8], Vec<u64>) {
    let mut c = Cx::new(Mode::Witness, &ci.sh);
    sample(&mut c, &ci.sh, seed, id);
    let w = c.finish().0;
    (w.x, prove(ci, key, w, &[seed; 4], false).unwrap())
}

/// xorshift64*, for test positions and weights.
pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545F4914F6CDD1D)
    }
}
