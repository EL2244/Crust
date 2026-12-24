//! Cheating holders and dropped rules, for tests of soundness. Nothing here runs in fixed time.
use super::binary::Big;
use super::blocks::{Block, Series};
use super::fold;
use super::fold::Basis;
use super::pool::{Pool, Ready};
use super::powers::Powers;
use super::values;
use super::values::{Held, Values};
use super::{Sizes, View};
use crate::key::Key;
use crate::session::{parts, turn_of};
use pingo::field::Fe;
use pingo::hash;
use pingo::hash::Digest;
use pingo::params::{KAPPA, SCORE_BITS};
use pingo::relation::Claim;
use pingo::seeds::{Known, mask_of};
use pingo::stream;

/// The test of the tags at Ready.
pub const ECHO: u32 = 1;
/// The check in the second field.
pub const BINARY: u32 = 2;
/// The test of the reply to Verdict in the engine for the powers.
pub const VERDICT: u32 = 4;
/// The screen modulo P.
pub const SCREEN: u32 = 8;
/// The hand pads modulo P.
pub const HAND: u32 = 16;
/// The factors modulo P.
pub const FACTORS: u32 = 32;
/// The series in the name of these factors.
pub const SERIES_IN_FACTORS: u32 = 64;
/// Prove takes the series.
pub const TAKE: u32 = 128;
/// The test of the own point of the toss.
pub const POINT: u32 = 256;
/// Keys read the view.
pub const VIEW: u32 = 512;
/// Each power stands in the sum of round 31.
pub const EACH_POWER: u32 = 1 << 10;
/// This sum takes products with mu_1 and lambda, and not with z and 1.
pub const PRODUCTS: u32 = 1 << 11;
/// Its weights read the reply of round 30.
pub const WEIGHTS: u32 = 1 << 12;
/// The mask of round 31.
pub const LAST_MASK: u32 = 1 << 13;
/// The blind of Verdict.
pub const BLIND: u32 = 1 << 14;
/// One blind for each target.
pub const TARGET: u32 = 1 << 15;

/// A key and its twin.
pub type Keys = (Fe, [u8; 32]);

/// How a holder departs from the protocol, and what a cheater reads of its own state.
#[derive(Clone, Copy, Default)]
pub struct Cheat {
    /// It adds this to each score, and proves on the entries that it gets.
    pub shift: i64,
    /// It adds this to each score that it sends, and proves the true score under a false chi.
    pub bits: u16,
    /// One bit for each equation that it leaves out, as prover and as checker.
    pub equations: u64,
    /// The rules above that it leaves out.
    pub off: u32,
    /// It takes the rotation of this block, attempt and party as void.
    pub void: Option<(usize, usize, usize)>,
    /// It moves one value of its first part, so that its claim is true at this coin.
    pub coin: Option<Fe>,
    /// The weighted check value of its own proof at the last Open of the plain form under a shift.
    pub check: Option<Fe>,
    /// Its keys at the last Answer.
    pub keys: Option<Keys>,
    /// It adds this to each score by a fault, after which it proves as an honest signer does.
    pub slip: i64,
    /// It makes its masked kappa (1) or a masked entry (2) longer than the message allows.
    pub long: u8,
}

/// The first call of a folding, with zeros for the equations left out.
pub(super) fn without(mut first: (Digest, Vec<Fe>), off: u64) -> (Digest, Vec<Fe>) {
    (0..first.1.len()).filter(|i| (off >> i) & 1 == 1).for_each(|i| first.1[i] = Fe::ZERO);
    first
}

/// The blinds of Verdict: ones, or the first for all targets.
pub(super) fn blinds(mut all: Values, off: u32) -> Values {
    let first = if off & BLIND != 0 { Fe::ONE } else { all[0] };
    if off & (BLIND | TARGET) != 0 {
        all.fill(first);
    }
    all
}

impl Cheat {
    pub(super) fn holds(&self, rule: u32) -> bool {
        self.off & rule == 0
    }

    pub(super) fn powers(&self, mut e: Box<Powers>) -> Box<Powers> {
        e.off = self.off;
        e
    }

    /// Moves the score, and gives the mask that it takes off.
    pub(super) fn score(&self, n: &mut i64, mask: u16) -> u16 {
        *n += self.shift + self.slip;
        mask.wrapping_sub(self.bits)
    }

    /// Sums whose parities are the mask that it took off.
    pub(super) fn sums(&self, sums: &[u16; SCORE_BITS]) -> [u16; SCORE_BITS] {
        let mask = mask_of(sums).wrapping_sub(self.bits);
        core::array::from_fn(|l| (sums[l] & !1) | ((mask >> l) & 1))
    }

    /// The blocks of a series, if it does not drop them.
    pub(super) fn spare(&self, blocks: &mut [Block]) -> Vec<Block> {
        let kept = if self.holds(TAKE) { &mut [] } else { blocks };
        kept.iter_mut().map(|b| core::mem::replace(b, Block::Used)).collect()
    }

    /// Puts them back, with the series.
    pub(super) fn restore(
        &self,
        r: &mut Ready,
        s: usize,
        kept: Vec<Block>,
        early: Box<(Known, Vec<Digest>)>,
    ) {
        if !self.holds(TAKE) {
            let from = s * kept.len();
            kept.into_iter().enumerate().for_each(|(i, b)| r.pool.blocks[from + i] = b);
            r.pool.series[s] = Series::Open(early, None);
        }
    }

    /// The values of G, of which the first takes up the error of the claim at the coin that it expects.
    pub(super) fn fit(&self, basis: &Basis, c: &Claim, mut shown: Vec<Fe>) -> Vec<Fe> {
        if let Some(z) = self.coin {
            let error = c.x.iter().zip(&c.y).fold(c.z, |e, (&x, &y)| e - x * y);
            let w = basis.at(&fold::powers(z));
            shown[0] = shown[0] - w[fold::WIDE + fold::POINTS] * error * w[fold::WIDE].inverse();
        }
        shown
    }

    /// In the plain form under a shift, notes the check value of the own proof from masks that it knows.
    pub(super) fn note(&mut self, key: &Key, z: &Sizes, held: &Held, view: &View) {
        if z.coin || self.shift == 0 {
            return;
        }
        let (p, me, s) = (parts(key), key.place, view.series);
        let (early, late) =
            (values::early_known(p, view.pid, s), values::late_known(p, view.pid, s, z.folds()));
        let mut own = vec![Fe::ZERO; me * z.places()];
        own.extend(early.ints.iter().chain(&late.ints).map(|&x| Fe::signed(x)));
        own.extend(&late.fields);
        own.extend(held.bits(p, s, false).own.map(|x| Fe::small(x as u64)));
        own.resize(z.signers * z.places(), Fe::ZERO);
        let (mut kappa, mut weights) = (vec![Fe::ZERO; me * KAPPA], vec![Fe::ZERO; z.signers]);
        kappa.extend(turn_of(key, 0).expect("a signer").kappa_half().map(|x| Fe::signed(x as i128)));
        kappa.resize(z.signers * KAPPA, Fe::ZERO);
        weights[me] = view.weights[me];
        let alone = View { weights: &weights, ..*view };
        self.check = Some(alone.apply(&key.group.d, z, held.basis(), &own, &kappa, Fe::ONE));
    }

    /// Notes the keys, which read no view if that rule is left out.
    pub(super) fn keys(&mut self, key: &Key, mut xi: (Fe, Big)) -> (Fe, Big) {
        if !self.holds(VIEW) {
            let fixed = |label| stream::one(label, &key.pairs[key.place], 1 << key.party(), &[0; 64]);
            xi = (
                hash::field(&mut fixed("pingo/helped-key-p")),
                values::big(&mut fixed("pingo/helped-key-l")),
            );
        }
        self.keys = Some((xi.0, xi.1.encode()));
        xi
    }
}

impl Cheat {
    pub(super) fn lengthen(&self, which: u8, masked: &mut [i128]) {
        masked[masked.len() - 1] += ((self.long == which) as i128) << 120;
    }
}

impl Pool {
    /// Makes this holder cheat.
    pub fn cheat(&mut self, cheat: Cheat) {
        self.cheat = cheat;
    }

    /// How it cheats, with what it has noted.
    pub fn noted(&mut self) -> &mut Cheat {
        &mut self.cheat
    }
}
