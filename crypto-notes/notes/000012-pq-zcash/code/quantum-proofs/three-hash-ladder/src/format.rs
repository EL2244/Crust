//! Formats, and the rules L1, L3, L4 and L5 as tests on them.
use crate::block::KECCAK;
use base::Dg;
use prover::circuit::*;
use prover::hash::kx;
use prover::verify::{fmt, verify_in, Tr};
use std::collections::HashSet;

/// The number of the ladder's table of formats, in the tag of every key.
const TABLE: u64 = 3;

/// A shape of shapes.txt by name.
pub fn shape(name: &str) -> &'static str {
    let list = include_str!("../shapes.txt");
    list.lines().find_map(|l| l.strip_prefix(name)?.strip_prefix(' ')).expect("a listed shape")
}

/// A shape for a table of Keccak blocks, which meets rule L4 and whose verifier follows rule L5. The base's hash
/// gadgets refuse such a table, so no circuit on it contains a round of BLAKE3 (rule L1).
pub fn keccak_shape(s: &str) -> Shape {
    let s = Shape { block: &KECCAK, half: true, ..Shape::parse(s) };
    assert!(last_words(&s) > 0, "rule L4");
    s
}

/// A circuit with the parameters of its proof.
pub struct Format {
    pub circuit: Circuit,
    /// the circuit digest, of this format alone or of all that one block proof takes
    pub reg: Dg,
    /// gates of the circuit; hash counts blocks
    pub gates: Count,
}

impl Format {
    pub fn new(shape: &Shape, id: u64, build: impl FnOnce(&mut Cx)) -> Format {
        let mut c = Cx::new(Mode::Setup, shape);
        c.id = id;
        build(&mut c);
        base::failed();
        let gates = c.n.clone();
        let mut circuit = c.finish().1.unwrap();
        circuit.kdf = Kdf::Tagged(TABLE);
        Format { reg: circuit.vk, circuit, gates }
    }
    pub fn shape(&self) -> &Shape {
        &self.circuit.sh
    }
    pub fn witness(&self, build: impl FnOnce(&mut Cx)) -> Witness {
        let mut c = Cx::new(Mode::Witness, self.shape());
        c.id = self.circuit.id;
        build(&mut c);
        base::failed();
        c.finish().0
    }
    /// None if the witness fails, or if the attempt meets challenges that are not good.
    pub fn prove(&self, w: Witness, seed: &Dg) -> Option<Vec<u64>> {
        prover::prove::prove(&self.circuit, &self.reg, w, seed, false)
    }
    /// For tests: proves whatever the table holds.
    pub fn force(&self, w: Witness, seed: &Dg) -> Option<Vec<u64>> {
        let mut d = prover::prove::Dbg { force: true, ..Default::default() };
        prover::prove::prove_dbg(&self.circuit, &self.reg, w, seed, false, &mut d)
    }
    pub fn public(&self, digest: &Dg) -> [u64; 8] {
        [1, digest[0], digest[1], digest[2], digest[3], self.circuit.id, 0, 0]
    }
    pub fn verify(&self, digest: &Dg, proof: &[u64]) -> bool {
        let (mut c, x) = (Cx::native(), self.public(digest));
        let (reg, x) = (c.cd(&self.reg), std::array::from_fn(|i| c.ck(x[i + 1])));
        verify_in(&mut c, &self.circuit, reg, &x, proof);
        c.ok
    }
    /// The verifier's gates: hash counts calls of the oracle, and read is the proof's length in words.
    pub fn verifier(&self) -> Count {
        let mut c = Cx::native();
        verify_in(&mut c, &self.circuit, Default::default(), &Default::default(), &[]);
        c.n
    }
    /// Every key under which the proof calls BLAKE3: one for each height of a tree, the root, and each step.
    pub fn keys(&self) -> Vec<Dg> {
        let mut c = Cx::native();
        let (vk, rank) = (c.cd(&self.reg), c.ck(0));
        let [tree, transcript] = Tr::of(&mut c, &self.circuit, vk, &rank).keys();
        (0..32).map(|i| kx(&tree, i)).chain((0..1024).map(|i| kx(&transcript, i))).collect()
    }
}

/// Publishes a digest as the public input, beside the circuit's identifier.
pub fn publish(c: &mut Cx, d: &Dv) {
    (0..4).for_each(|i| c.public(1 + i, &d[i]));
}

/// L3
pub fn keys_are_distinct(formats: &[&Format]) -> bool {
    let all: Vec<Dg> = formats.iter().flat_map(|f| f.keys()).collect();
    all.iter().collect::<HashSet<_>>().len() == all.len()
}
/// The w of L4: masked words in the last block of a leaf of the first tree.
pub fn last_words(s: &Shape) -> usize {
    (s.rows + 11) % 8
}
/// Compressions in all trees of a proof, opened or not. With the transcript this is bounded by the nu of Theorem 1.
pub fn tree_compressions(s: &Shape) -> usize {
    s.lv.iter().enumerate().map(|(l, v)| (v.t << v.d) * (fmt(s, l).blocks() + 1)).sum()
}
