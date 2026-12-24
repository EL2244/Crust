//! Helpers ahead: 2f + 1 holders make a pool for f + 1 named signers, the other f leave deposits with the
//! coordinator and go, and the signers sign alone (specs/glaze-helped-ahead.md).
mod binary;
mod blocks;
mod coordinator;
mod fold;
#[cfg(feature = "lab")]
pub mod lab;
mod pool;
mod powers;
mod values;

pub use blocks::Approval;
pub use coordinator::After;
pub use coordinator::Committed;
pub use coordinator::Coordinator;
pub use coordinator::Session;
pub use pool::Pool;

use pingo::Abort;
use pingo::engine;
use pingo::engine::Layout;
use pingo::field::Fe;
use pingo::hash;
use pingo::hash::Digest;
use pingo::hash::number;
use pingo::names;
use pingo::params::DIM;
use pingo::params::Derived;
use pingo::params::ENTRIES;
use pingo::params::FOLD;
use pingo::params::KAPPA;
use pingo::params::MOST_ATTEMPTS;
use pingo::params::SCORE_BITS;
use pingo::params::SIZES;
use pingo::tree;
use pingo::wire;
use pingo::wire::Reader;

/// The form and the counts of a pool.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    /// Whether the first coin of the folding is secret.
    pub coin: bool,
    /// Series.
    pub series: usize,
    /// Blocks of a series.
    pub blocks: usize,
    /// Attempts of a block.
    pub attempts: usize,
}

impl Shape {
    /// Whether each count is 1 or more, blocks have numbers of two bytes and attempts are at most 2^16.
    fn fine(&self) -> bool {
        let small =
            self.series < MOST_ATTEMPTS && self.blocks < MOST_ATTEMPTS && self.attempts < MOST_ATTEMPTS;
        small
            && self.series * self.blocks < MOST_ATTEMPTS
            && self.series * self.blocks * self.attempts > 0
            && self.series * self.blocks * self.attempts <= MOST_ATTEMPTS
    }

    /// All blocks of the pool, as the engine for coins counts them.
    pub fn layout(&self) -> Layout {
        Layout { blocks: self.series * self.blocks, attempts: self.attempts }
    }
}

/// Places for entries and folding under the secret coin.
const SUMMED: usize = fold::ROWS_OF_A + ENTRIES - DIM + 1 + fold::SECOND;

/// A shape with the counts of parties. All lengths follow from these and the row.
#[derive(Clone, Copy)]
struct Sizes {
    coin: bool,
    series: usize,
    blocks: usize,
    attempts: usize,
    holders: usize,
    signers: usize,
}

impl Sizes {
    fn new(d: &Derived, s: Shape) -> Sizes {
        let (holders, signers) = (d.row.t, d.row.active);
        Sizes { coin: s.coin, series: s.series, blocks: s.blocks, attempts: s.attempts, holders, signers }
    }

    fn layout(&self) -> Layout {
        Layout { blocks: self.series * self.blocks, attempts: self.attempts }
    }

    /// Field masks of a folding.
    fn folds(&self) -> usize {
        if self.coin { fold::POINTS + fold::SECOND } else { FOLD }
    }

    /// Field values in the reply to Prove.
    fn shown(&self) -> usize {
        if self.coin { fold::POINTS } else { FOLD }
    }

    /// Places for the masks of one signer.
    fn places(&self) -> usize {
        if self.coin { SCORE_BITS + SUMMED } else { SCORE_BITS + ENTRIES + FOLD }
    }

    /// Places modulo P of a series.
    fn of_series(&self) -> usize {
        self.signers * (self.places() + 1)
    }

    /// The depth of the tree of a series.
    fn depth(&self) -> usize {
        tree::depth(self.blocks * self.attempts)
    }

    /// Bytes of the message of Roots.
    fn roots(&self, d: &Derived) -> usize {
        names::kappa_len(d) + 64 * self.series
    }

    /// Bytes of a proof or a first part: salt, path, masked entries, chi and field values.
    fn proof(&self, d: &Derived) -> usize {
        32 + 64 * self.depth() + wire::masked_len(&SIZES, d.extra) + 2 + 32 * self.shown()
    }

    /// Bytes of the deposits of a helper.
    fn deposits(&self) -> usize {
        let series = self.of_series() + 1 + self.signers;
        32 * (2 + KAPPA * self.signers + self.series * (series + self.blocks * self.attempts))
    }

    /// Rounds of the engine for coins: 25 for products, the levels of its check, Open and Verdict.
    fn coin_rounds(&self, d: &Derived) -> usize {
        27 + engine::levels(&d.row, self.layout()).len()
    }

    /// Rounds of both engines, which run side by side.
    fn rounds(&self, d: &Derived) -> usize {
        let coins = self.coin_rounds(d);
        if self.coin && coins < powers::ROUNDS { powers::ROUNDS } else { coins }
    }

    /// Bytes of the engine for coins in a message of round r, and in its reply.
    fn of_coins(&self, d: &Derived, r: usize) -> (usize, usize) {
        let last = self.coin_rounds(d);
        if r < last {
            let bytes = engine::message_bits(&d.row, self.layout(), r).div_ceil(8);
            (bytes, bytes)
        } else if r == last {
            (32 * (self.holders - 1), 32)
        } else {
            (0, 0)
        }
    }

    /// The same for the powers.
    fn of_powers(&self, r: usize) -> (usize, usize) {
        if self.coin && r <= powers::ROUNDS {
            (powers::sent(self.holders, self.series, r), powers::got(self.series, r))
        } else {
            (0, 0)
        }
    }
}

/// The request of Name: holders and signers, each rising, the form and the three counts.
fn request(set: &[usize], signers: &[usize], s: Shape) -> Vec<u8> {
    let mut out = Vec::with_capacity(2 * (set.len() + signers.len()) + 7);
    for p in 0..set.len() {
        out.extend_from_slice(&number(set[p]));
    }
    for a in 0..signers.len() {
        out.extend_from_slice(&number(signers[a]));
    }
    out.push(if s.coin { 2 } else { 1 });
    out.extend_from_slice(&number(s.series));
    out.extend_from_slice(&number(s.blocks));
    out.extend_from_slice(&number(s.attempts));
    out
}

/// lst, from pid and the digest of the messages of Roots.
fn list(pid: &Digest, digest: &Digest) -> Digest {
    hash::digest("pingo/helped-list", &[pid, digest])
}

/// What a signer sent in Roots: its masked kappa, and a root for each series.
struct Roots {
    kappa: Vec<i128>,
    roots: Vec<Digest>,
}

fn read_roots(d: &Derived, z: &Sizes, bytes: &[u8]) -> Result<Roots, Abort> {
    let mut r = Reader::new(bytes);
    let kappa = wire::unpack_masked(r.take(names::kappa_len(d))?, &names::KAPPA_SIZES, d.extra)?;
    let rest = r.take(64 * z.series)?;
    r.done()?;
    Ok(Roots { kappa, roots: digests(rest, z.series) })
}

/// Digests that follow one another.
fn digests(bytes: &[u8], count: usize) -> Vec<Digest> {
    let mut out = vec![[0u8; 64]; count];
    for i in 0..count {
        out[i].copy_from_slice(&bytes[64 * i..64 * i + 64]);
    }
    out
}

/// Each kappa times the value at the place of 1, less the values at the places of its masks.
fn kappas(roots: &[Roots], values: &[Fe]) -> Vec<Fe> {
    let mut out = Vec::with_capacity(KAPPA * roots.len());
    for a in 0..roots.len() {
        for t in 0..KAPPA {
            out.push(Fe::signed(roots[a].kappa[t]) * values[0] - values[1 + KAPPA * a + t]);
        }
    }
    out
}

/// A proof or a first part as it travels.
struct Proof {
    salt: [u8; 32],
    path: Vec<Digest>,
    masked: Vec<i128>,
    chi: u16,
    folding: Vec<Fe>,
}

fn read_proof(d: &Derived, z: &Sizes, bytes: &[u8]) -> Result<Proof, Abort> {
    let mut r = Reader::new(bytes);
    let (salt, siblings) = (r.array::<32>()?, r.take(64 * z.depth())?);
    let masked = wire::unpack_masked(r.take(wire::masked_len(&SIZES, d.extra))?, &SIZES, d.extra)?;
    let chi = r.score()?;
    let folding = values::read(r.take(32 * z.shown())?, z.shown())?;
    r.done()?;
    Ok(Proof { salt, path: digests(siblings, z.depth()), masked, chi, folding })
}

/// The name of a proof: that of the base, then series and chi.
fn statement(pid: &Digest, call: &Call, party: usize, series: usize, chi: u16) -> Vec<u8> {
    let mut out = names::statement(&names::input(pid, &[call.b, party]), &call.ct, call.k, &call.hash);
    out.extend_from_slice(&number(series));
    out.extend_from_slice(&chi.to_le_bytes());
    out
}

/// The values of a called attempt.
struct Call {
    b: usize,
    k: usize,
    ct: Digest,
    hash: [u8; names::HASH],
    c: [i64; 256],
    scores: Vec<u16>,
}

/// vw_1, from the content, the call and the first parts.
fn first_view(ct: &Digest, call: &[u8], parts: &[Vec<u8>]) -> Digest {
    let mut out = [0u8; 64];
    hash::xof_two("pingo/helped-first", &[ct, call], parts).squeeze(&mut out);
    out
}

/// The view under the secret coin, with one weight for each signer and then gamma_0.
fn second_view(first: &Digest, z: &Fe, parts: &[Vec<u8>]) -> (Digest, Vec<Fe>) {
    let mut s = hash::xof_two("pingo/helped-second", &[first, &z.encode()], parts);
    let (mut vw, mut weights) = ([0u8; 64], Vec::with_capacity(parts.len() + 1));
    s.squeeze(&mut vw);
    for _ in 0..parts.len() + 1 {
        weights.push(hash::field(&mut s));
    }
    (vw, weights)
}

/// vw', from the view and both sums as they travel.
fn last_view(vw: &Digest, sums: &[u8]) -> Digest {
    hash::digest("pingo/helped-sums", &[vw, &sums[..32], &sums[32..]])
}

/// The stream of a signer's lock.
fn lock(vw: &Digest, party: usize, key: &Fe, twin: &binary::Big) -> mldsa::keccak::Stream {
    hash::xof("pingo/helped-lock", &[vw, &number(party), &key.encode(), &twin.encode()])
}

/// The public values from which signers and the coordinator form the check of a view.
#[derive(Clone, Copy)]
struct View<'a> {
    pid: &'a Digest,
    call: &'a Call,
    series: usize,
    /// The signers, their proofs, shifts and matrices.
    parties: &'a [usize],
    proofs: &'a [Proof],
    twists: &'a [(u64, Vec<i32>)],
    weights: &'a [Fe],
    /// Under the secret coin: vw_1, z' and the second parts. The plain form reads none of them.
    first: &'a Digest,
    coin: Fe,
    second: &'a [Vec<Fe>],
    #[cfg(feature = "lab")]
    off: u64,
}

impl View<'_> {
    /// The weights of the view, applied to values at the places of the series, to each kappa and to the value for 1.
    fn apply(self, d: &Derived, z: &Sizes, basis: &fold::Basis, values: &[Fe], kappa: &[Fe], one: Fe) -> Fe {
        let mut out = Fe::ZERO;
        for a in 0..self.proofs.len() {
            out = out + self.weights[a] * self.form(d, z, basis, a, values, kappa, one);
        }
        out
    }

    /// The form of the signer number a.
    fn form(
        self,
        d: &Derived,
        z: &Sizes,
        basis: &fold::Basis,
        a: usize,
        values: &[Fe],
        kappa: &[Fe],
        one: Fe,
    ) -> Fe {
        let proof = &self.proofs[a];
        let name = statement(self.pid, self.call, self.parties[a], self.series, proof.chi);
        let shown = fold::Shown {
            st: pingo::relation::Statement {
                name: &name,
                c: &self.call.c,
                rotation: &self.twists[a].1,
                shift: self.twists[a].0,
                sent: self.call.scores[a],
            },
            masked: &proof.masked,
            chi: proof.chi,
            folding: &proof.folding,
            #[cfg(feature = "lab")]
            off: self.off,
        };
        let (own, kappa) =
            (&values[z.places() * a..z.places() * (a + 1)], &kappa[KAPPA * a..KAPPA * (a + 1)]);
        if z.coin {
            let h = fold::start(self.first, &self.coin, self.parties[a]);
            basis.check(d, shown, self.coin, h, &self.second[a], own, kappa, one)
        } else {
            fold::plain(d, shown, own, kappa, one)
        }
    }
}

/// The element of L whose bits are all chi.
fn all_chi(proofs: &[Proof]) -> binary::Big {
    let mut all = Vec::with_capacity(proofs.len());
    for a in 0..proofs.len() {
        all.push(proofs[a].chi);
    }
    binary::Big::of_bits(&all)
}
