//! What a layer asks of the relation that it proves.
use crate::field::{El, Gf, LinMap};
use crate::stream::Stream;

/// A layered relation (Section A) together with a witness-independent layout of its wires. The constant wire is not stored:
/// whatever falls on it is added to the claim's value. Left operand p = u * s + i is bit i of the packed element u.
pub trait Layered: Sync {
    /// all the wires of one witness
    type Wires: Sync;
    fn depth(&self) -> usize;
    fn witness_bits(&self) -> usize;
    /// n_d, for d = 1..=depth
    fn operands(&self, d: usize) -> usize;
    /// the witness, bit i in word i / 64
    fn witness<'a>(&self, w: &'a Self::Wires) -> &'a [u64];
    /// the bits y_p of depth d, bit p in word p / 64
    fn left(&self, w: &Self::Wires, d: usize) -> Vec<u64>;
    /// <A_p, x> for every left operand p of depth d, where a holds the coefficients of the wires at depth d
    fn right(&self, w: &Self::Wires, d: usize, a: &[El]) -> Vec<El>;
    /// The coefficients at depth d - 1 of  <A', x> + sum_p wu[u] b_i^* <phi(A_p), x> + sum_p wy[u] b_i y_p.
    /// At d = 1 the result has witness_bits() entries.
    fn pull(&self, e: &Gf, d: usize, a: Vec<El>, phi: &LinMap, wu: &[El], wy: &[El], v: &mut El) -> Vec<El>;
}

/// One round of a front end: a message of fixed length, then a challenge.
#[derive(Clone, Debug)]
pub struct Round {
    pub bits: usize,
    /// a tail is always sent in the clear
    pub tail: bool,
    /// log2 of the round's error
    pub err: f64,
    /// S_i, for seeds (Lemma 11); and whether a raw seed may be the challenge, with the degree bound U_i - 1
    pub family: f64,
    pub raw_degree: Option<usize>,
}

/// A value in K that is affine over F_2 in the bits of hidden messages: hidden[i][b] is the share of bit b of message i
/// (empty if the message is known).
#[derive(Clone, Default)]
pub struct Affine {
    pub konst: El,
    pub hidden: Vec<Vec<El>>,
}

/// The coefficients A of a claim on the witness bits, with values in a space of width() bits that theta() maps to K.
/// Element u of the packed witness holds bits u * kappa.., and A_{u,i} is the coefficient of its bit i.
pub trait Linear: Sync {
    fn width(&self) -> usize;
    /// images in K of the basis vectors
    fn theta(&self) -> &[El];
    /// H_j = sum_u omega_u sum_i b_i^* (bit j of A_{u,i}), for j < width
    fn moments(&self, k: &Gf, omega: &[El]) -> Vec<El>;
    /// B_u = sum_i b_i^* map(A_{u,i}) for every u, where img[j] is the image of basis vector j under the map
    fn pack(&self, k: &Gf, img: &[El]) -> Vec<El>;
}

/// A front end (Section K). Its first challenge has no message of its own; rounds() lists the later rounds.
/// A message is a bit string, least significant bit first, padded with zeros to whole bytes.
pub trait Front: Sync {
    type Wires: Sync;
    /// log2 of the first challenge's error, and its S_i
    fn first(&self) -> (f64, f64);
    /// the degree bound if a raw seed may be the first challenge
    fn first_raw_degree(&self) -> Option<usize> {
        None
    }
    fn rounds(&self, k: &Gf) -> Vec<Round>;
    /// number of elements of K in the packed witness, and the packed witness
    fn elements(&self, k: &Gf) -> usize;
    fn packed(&self, k: &Gf, w: &Self::Wires) -> Vec<El>;
    /// bytes that, with the statement, determine the equations (absorbed at the start of the layer)
    fn describe(&self) -> Vec<u8>;
    /// 'send' takes the next message and returns its challenge
    fn prove<'a>(&'a self, k: &Gf, w: &Self::Wires, first: Stream, send: &mut dyn FnMut(Vec<u8>) -> Stream) -> Box<dyn Linear + 'a>;
    /// msgs[i] is None for a hidden message. None if a challenge is refused.
    fn verify<'a>(&'a self, k: &Gf, first: Stream, msgs: &[Option<Vec<u8>>], chals: Vec<Stream>) -> Option<(Box<dyn Linear + 'a>, Affine)>;
}
