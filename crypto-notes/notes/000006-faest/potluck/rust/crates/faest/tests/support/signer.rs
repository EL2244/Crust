//! A signer that can break one rule while all hashes of its signature stay consistent.

use faest::challenge::{Chall3, LastHash};
use faest::params::DEGREE;
use faest::vole::{self, Commitment};
use faest::{PublicKey, Scheme, Variant, hash, owf, quicksilver};
use std::sync::Arc;
use tf_core::{BitMatrix, Gf128};

#[derive(Clone)]
pub struct Signer {
    pub key: PublicKey,
    pub witness: BitMatrix,
    pub root: Gf128,
    pub iv_pre: hash::Iv,
    /// Changes the corrections or the leaf commitments before they are hashed.
    pub tamper: Arc<dyn Fn(&mut Commitment)>,
    /// What is added to `u` tilde before it is hashed.
    pub u_error: [Gf128; 4],
    /// What is added to the proof coefficients before they are hashed.
    pub a_error: [Gf128; DEGREE],
    /// The value that the signer grinds for, which should be zero.
    pub grinding_bits: u128,
    /// Whether the signer grinds for an opening of at most `t_open` nodes, or for a longer one.
    pub fits: bool,
    /// Whether the signature nonetheless has the right form (grinding bits cleared, the opening cut).
    pub tidy: bool,
    /// A vector and the leaf in it that the signer grinds to hide.
    pub hide: Option<(usize, usize)>,
    /// Where the search for a counter starts.
    pub first_counter: u32,
}

impl Signer {
    pub fn honest(scheme: Scheme, k: [u8; 16], x: [u8; 16]) -> Self {
        Self {
            key: PublicKey { scheme, x, y: owf::evaluate(&scheme.params, &k, &x) },
            witness: owf::extend_witness(&scheme.params, &k, &x),
            root: Gf128::ONE,
            iv_pre: [1; 16],
            tamper: Arc::new(|_| ()),
            u_error: Default::default(),
            a_error: Default::default(),
            grinding_bits: 0,
            fits: true,
            tidy: false,
            hide: None,
            first_counter: 0,
        }
    }

    pub fn sign(&self, message: &[u8]) -> Vec<u8> {
        let (key, Scheme { params, variant }) = (&self.key, self.key.scheme);
        let mu = key.mu(message);
        let label = key.label_for(&mu);
        let iv = hash::iv(&self.iv_pre, &label);

        let mut commitment =
            vole::commit(&params, self.root, &vole::derive_u_hi(&params, self.root, &iv), &iv);
        (self.tamper)(&mut commitment);
        let Commitment { tree, c, c_mult, correlation } = commitment;
        let com = hash::commitment(&params, &tree.leaf_commitments);
        let chall1 = hash::chall1(&label, &com, &c, &c_mult, &self.iv_pre);
        let (mut check, d) = (correlation.hash(&chall1), self.witness.clone() ^ &correlation.u);
        check.u.iter_mut().zip(self.u_error).for_each(|(u, error)| *u ^= error);
        let chall2 = hash::chall2(&chall1, &check, &d);
        let coefficients = quicksilver::coefficients(key, &self.witness, &correlation.v);
        let mut a = quicksilver::respond(&chall2, &coefficients, &correlation);
        a.iter_mut().zip(self.a_error).for_each(|(a, error)| *a ^= error);

        let wanted = |output| {
            let ground = u128::from_le_bytes(output);
            let bits = ground & (u128::MAX >> params.w_grind());
            let chall3 = Chall3::from_bytes(&params, bits.to_le_bytes()).unwrap();
            (ground >> params.n_delta() == self.grinding_bits
                && self.hide.is_none_or(|(i, j)| chall3.hidden_leaf(i) == j)
                && chall3.fits() == self.fits)
                .then_some((output, chall3))
        };
        let last = LastHash::new(variant, &chall2, &a, &mu);
        let found = match self.first_counter {
            0 => last.search(wanted),
            first => (first..=u32::MAX).find_map(|ctr| Some((ctr, wanted(last.output(ctr))?))),
        };
        let (ctr, (output, chall3)) = found.unwrap();

        let mut a = encode(&a[1..]);
        if variant == Variant::Prime {
            a.iter_mut().zip(mu).for_each(|(byte, mask)| *byte ^= mask);
        }
        let head = [c.to_bytes(), c_mult.to_bytes(), encode(&check.u), d.to_bytes(), a].concat();
        let mut opening = tree.open(chall3);
        let nodes = if self.tidy { 0 } else { opening.nodes.len() };
        opening.nodes.resize(nodes.max(params.t_open()), Gf128::ZERO);
        let output = if self.tidy { chall3.to_bytes() } else { output };
        let opening = [opening.hidden_commitments, encode(&opening.nodes)].concat();
        [&head[..], &opening, &output, &self.iv_pre, &ctr.to_le_bytes()].concat()
    }
}

fn encode(elements: &[Gf128]) -> Vec<u8> {
    BitMatrix::from_elements(elements).to_bytes()
}
