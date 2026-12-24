//! Nonces and kits, as a party holds them after the pass of their batch.
use crate::Abort;
use crate::profile::Kind;
use crate::profile::Profile;
use nunatak_cores::circuit::Builder;
use seed_engine::Set;
use seed_engine::k::K;
use seed_engine::keys::Terms;
use seed_engine::prime::Six;
use seed_engine::program::Family;
use seed_engine::program::Form;
use seed_engine::program::Parties;
use seed_engine::program::Program;
use seed_engine::program::Public;
use seed_engine::program::Ring;
use seed_engine::program::Wire;
use seed_engine::program::members;
use zeroize::Zeroize;

/// An empty program for a batch of nonces or kits, and the panel for forms with no product. Order unless the profile
/// admits the sets.
pub(crate) fn builder(
    p: &Profile,
    terms: &Terms,
    signers: Set,
    preparers: Set,
) -> Result<(Builder, Set), Abort> {
    let sizes =
        signers.count_ones() as usize == p.t && preparers.count_ones() as usize == p.cores.preparers();
    if !p.fits(terms) || (p.kind == Kind::First && terms.slots > 1) || !sizes || signers & !preparers != 0 {
        return Err(Abort::Order);
    }
    let (mut order, mut narrow) = (members(preparers & !signers), 0);
    order.extend_from_slice(&members(signers));
    for i in 0..terms.f + 1 {
        narrow |= 1 << order[i];
    }
    let parties = Parties { preparers, outsiders: 0, wide: preparers, narrow, folds: terms.slots == 1 };
    let linear = if terms.slots == 1 { narrow } else { preparers };
    #[cfg(feature = "sealed")]
    if p.sealed {
        let mut program = Program::new(terms, p.panels(parties, signers));
        p.guard(&mut program, signers);
        return Ok((Builder { program, wide: preparers }, linear));
    }
    Ok((Builder { program: Program::new(terms, parties), wide: preparers }, linear))
}

/// The items of slot s among count: item y lies in slot y modulo the slots.
pub(crate) fn in_slot(count: usize, slots: usize, s: usize) -> usize {
    (count + slots - 1 - s) / slots
}

/// Sources of bits over all sets.
pub(crate) fn bits(c: &mut Builder, count: usize, lanes: usize) -> Vec<Wire> {
    let mut out = Vec::new();
    for _ in 0..count {
        out.push(c.program.source(Family::All, Ring::Bit, lanes));
    }
    out
}

/// A source rho modulo 2^n, and the open place of rho^2 + rho.
pub(crate) fn square(c: &mut Builder, n: usize, lanes: usize) -> (Wire, Public) {
    let drawn = c.program.source(Family::All, Ring::Z(n), lanes);
    (drawn, c.program.open(Form::product(drawn, drawn, Some(drawn)), c.wide, 0))
}

/// A nonce.
pub struct Nonce {
    /// The signers of its batch.
    pub signers: Set,
    /// The preparers of its batch.
    pub preparers: Set,
    /// At a signer, its share a_j: 1,280 values under 2^17.
    pub share: Vec<u32>,
    /// The points of u modulo P: 256 residues.
    pub u: Vec<u64>,
}

impl Drop for Nonce {
    fn drop(&mut self) {
        self.share.zeroize();
        self.u.zeroize();
    }
}

/// A kit.
pub struct Kit {
    /// The signers of its pool.
    pub signers: Set,
    /// The preparers of its pool.
    pub preparers: Set,
    /// The slot of its bits.
    pub slot: usize,
    /// The point of the mask modulo P.
    pub mask: u64,
    /// The points in E of the products of the top six bits of o, at the number whose bits name the factors. Entry 0 is
    /// the empty product 1.
    pub products: [u8; 64],
    /// In the first kind, the points of its screens.
    pub screens: (Six, K),
    /// In the first kind, the points of its factors, signer by signer.
    pub factors: Vec<(Six, K)>,
}

/// The points of the blinds of a pool, or zeros in the second kind.
#[derive(Default)]
pub struct Blinds(pub Six, pub K);

impl Drop for Blinds {
    fn drop(&mut self) {
        self.0.zeroize();
        self.1.zeroize();
    }
}

impl Drop for Kit {
    fn drop(&mut self) {
        self.mask.zeroize();
        self.products.zeroize();
        self.screens.zeroize();
        self.factors.zeroize();
    }
}
