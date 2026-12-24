//! Parameter sets (Tables 3.2 and 5.1) and variants.

use crate::tables::{self, Tables};
use std::ops::Range;

/// The degree of the constraints, and so the number of coefficients in a proof.
pub const DEGREE: usize = 7;
/// The number of field-valued VOLE masks.
pub const N_MASK: usize = DEGREE + 3;
/// The number of AND gates in the product of a mask with Delta.
pub const N_MULT: usize = 312;

/// A parameter set. Only the four constants below exist.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
    pub(crate) id: u8,
    pub(crate) even_mansour: bool,
    pub(crate) ell: usize,
    pub(crate) tau: usize,
    pub(crate) w_grind: usize,
    pub(crate) t_open: usize,
}

tf_core::spare!(Params { id, even_mansour, ell, tau, w_grind, t_open });

/// FAEST-128s.
pub const FAEST_128S: Params =
    Params { id: 1, even_mansour: false, ell: 960, tau: 11, w_grind: 7, t_open: 102 };
/// FAEST-128f.
pub const FAEST_128F: Params =
    Params { id: 2, even_mansour: false, ell: 960, tau: 17, w_grind: 8, t_open: 108 };
/// FAEST-EM-128s.
pub const EM_128S: Params = Params { id: 7, even_mansour: true, ell: 640, tau: 11, w_grind: 7, t_open: 103 };
/// FAEST-EM-128f.
pub const EM_128F: Params = Params { id: 8, even_mansour: true, ell: 640, tau: 17, w_grind: 8, t_open: 105 };

impl Params {
    /// Every implemented set, cheapest first.
    pub const ALL: [&'static Self; 4] = [&EM_128F, &FAEST_128F, &EM_128S, &FAEST_128S];

    /// The name in the specification, without "FAEST-".
    pub const fn name(&self) -> &'static str {
        match (self.even_mansour, self.tau == EM_128F.tau) {
            (false, false) => "128s",
            (false, true) => "128f",
            (true, false) => "EM-128s",
            (true, true) => "EM-128f",
        }
    }

    /// The set with this [`name`](Self::name), ignoring case.
    pub fn from_name(name: &str) -> Option<&'static Self> {
        Self::ALL.into_iter().find(|params| params.name().eq_ignore_ascii_case(name))
    }

    /// The row of Table 3.2, counting from 1.
    pub const fn id(&self) -> u8 {
        self.id
    }

    /// Whether the one-way function and the leaf commitment are the Even-Mansour ones.
    pub const fn even_mansour(&self) -> bool {
        self.even_mansour
    }

    /// The length of the extended witness in bits.
    pub const fn ell(&self) -> usize {
        self.ell
    }

    /// The number of vector commitments.
    pub const fn tau(&self) -> usize {
        self.tau
    }

    /// The number of bits of the last challenge that must be zero.
    pub const fn w_grind(&self) -> usize {
        self.w_grind
    }

    /// The most tree nodes that an opening may reveal.
    pub const fn t_open(&self) -> usize {
        self.t_open
    }

    /// The CRT tables.
    pub fn tables(&self) -> &Tables {
        tables::of(self)
    }

    /// The number of challenge bits that select hidden leaves.
    pub const fn n_delta(&self) -> usize {
        128 - self.w_grind
    }

    /// The number of vectors that are one level deeper than the rest (`tau_1`).
    pub(crate) const fn deep_vectors(&self) -> usize {
        self.n_delta() % self.tau
    }

    /// The number of challenge bits of vector `i` (`d_i`). Vector 0 is a deepest one.
    pub const fn depth(&self, i: usize) -> usize {
        self.n_delta() / self.tau + (i < self.deep_vectors()) as usize
    }

    /// The number of leaves of vector `i` (`N_i`).
    pub const fn vector_leaves(&self, i: usize) -> usize {
        1 << self.depth(i)
    }

    /// The challenge bits of vector `i`, which are also its VOLE columns.
    pub fn columns(&self, i: usize) -> Range<usize> {
        let start = i * (self.n_delta() / self.tau) + i.min(self.deep_vectors());
        start..start + self.depth(i)
    }

    /// The number of leaves of the tree (`L`).
    pub const fn leaves(&self) -> usize {
        (self.tau + self.deep_vectors()) << (self.n_delta() / self.tau)
    }

    /// The number of nodes. The root is node 0, and node `n` has children `2n + 1` and `2n + 2`.
    pub const fn nodes(&self) -> usize {
        2 * self.leaves() - 1
    }

    /// The node that is leaf `j` of vector `i` (PosInTree, Fig. 5.2).
    #[inline]
    pub const fn leaf_node(&self, i: usize, j: usize) -> usize {
        let short = 1 << (self.n_delta() / self.tau);
        let row = if j < short { self.tau * j } else { self.tau * short + self.deep_vectors() * (j - short) };
        self.leaves() - 1 + row + i
    }

    /// The position of leaf `j` of vector `i` when leaves are listed vector by vector, as leaf
    /// commitments are.
    #[inline]
    pub fn leaf_index(&self, i: usize, j: usize) -> usize {
        ((i + i.min(self.deep_vectors())) << (self.n_delta() / self.tau)) + j
    }

    /// The length of a leaf commitment in bytes.
    pub const fn leaf_commitment_bytes(&self) -> usize {
        if self.even_mansour { 32 } else { 48 }
    }

    /// The length of a leaf's VOLE stream in bits (`ell` hat).
    pub const fn stream_bits(&self) -> usize {
        self.ell + N_MASK * self.depth(0)
    }

    /// The length of a signature in bytes.
    pub const fn signature_bytes(&self) -> usize {
        (self.tau * self.ell + N_MASK * N_MULT) / 8
            + self.tau * self.leaf_commitment_bytes()
            + 16 * (4 + DEGREE - 1 + self.t_open + 2)
            + 4
    }

    /// The number of constraints (`C`).
    pub const fn constraints(&self) -> usize {
        if self.even_mansour { self.ell + 81 } else { self.ell + 161 }
    }
}

/// Which verifier a key is for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Variant {
    /// FAEST v3.0, unchanged.
    V3 = 0,
    /// FAEST′: the IV is bound to the key and the message enters only the last challenge.
    Prime = 1,
}

impl tf_core::guard::Spare for Variant {}

impl Variant {
    /// Every variant.
    pub const ALL: [Self; 2] = [Self::V3, Self::Prime];

    /// The name used on command lines and in test vectors.
    pub const fn name(self) -> &'static str {
        match self {
            Self::V3 => "v3",
            Self::Prime => "prime",
        }
    }

    /// The variant with this [`name`](Self::name).
    pub fn from_name(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|variant| variant.name() == name)
    }
}

/// A parameter set and a variant. A key must only ever be used with one scheme.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Scheme {
    /// The variant.
    pub variant: Variant,
    /// The parameter set.
    pub params: Params,
}

tf_core::spare!(Scheme { variant, params });

impl Scheme {
    /// Every implemented scheme.
    pub fn all() -> impl Iterator<Item = Self> {
        Params::ALL.into_iter().flat_map(|&params| Variant::ALL.map(|variant| Self { params, variant }))
    }

    /// The identifier `vid`.
    pub const fn id(self) -> [u8; 2] {
        [self.variant as u8, self.params.id]
    }

    /// The scheme with this [`id`](Self::id).
    pub fn from_id(id: [u8; 2]) -> Option<Self> {
        Self::all().find(|scheme| scheme.id() == id)
    }
}
