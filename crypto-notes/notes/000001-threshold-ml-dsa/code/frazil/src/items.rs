//! What a batch names and what it gives.
use crate::Abort;
use crate::profile::Form;
use crate::profile::Profile;
use seed_engine::hash::Digest;
use zeroize::Zeroize;

/// The most attempts, kits and coins of a batch.
pub const MOST: [usize; 3] = [128, 512, 128];
// Labels take the index of an attempt or coin in one byte.
const _: () = assert!(MOST[0] <= 256 && MOST[2] <= 256);
/// Values modulo M_0 in a label. The vector for a prime takes the first of them.
pub const LABEL: usize = 52;

/// The body of a request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Order {
    /// The attempts.
    pub attempts: usize,
    /// The kits, which are items in three rounds only.
    pub kits: usize,
    /// The coins.
    pub coins: usize,
    /// Whether the tables run on short circuits.
    pub short: bool,
    /// The first garbler (mod T, its rank among fixed signers), and the wide panel's first in a slot fold.
    pub turn: usize,
}

impl Order {
    /// The eight bytes.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(8);
        out.extend_from_slice(&(self.attempts as u16).to_le_bytes());
        out.extend_from_slice(&(self.kits as u16).to_le_bytes());
        out.extend_from_slice(&(self.coins as u16).to_le_bytes());
        out.extend_from_slice(&[self.short as u8, self.turn as u8]);
        out
    }

    /// Malformed for another length, and Order for a batch outside the profile.
    pub fn decode(p: &Profile, b: &[u8]) -> Result<Order, Abort> {
        if b.len() != 8 || b[6] > 1 {
            return Err(Abort::Malformed);
        }
        let (attempts, kits) = (b[0] as usize + 256 * b[1] as usize, b[2] as usize + 256 * b[3] as usize);
        let coins = b[4] as usize + 256 * b[5] as usize;
        let out = Order { attempts, kits, coins, short: b[6] == 1, turn: b[7] as usize };
        if out.fits(p) { Ok(out) } else { Err(Abort::Order) }
    }

    /// Whether the profile admits the batch.
    pub fn fits(&self, p: &Profile) -> bool {
        let sizes = self.attempts <= MOST[0] && self.kits <= MOST[1] && self.coins <= MOST[2];
        let turns = if p.form == Form::Two || p.spreads() { p.n } else { 1 };
        let form = self.turn < turns && (p.form == Form::Three || self.kits == 0);
        sizes && form && self.attempts + self.kits > 0
    }

    /// The kits that the program makes: one for each attempt in two rounds.
    pub fn made_kits(&self, p: &Profile) -> usize {
        if p.form == Form::Three { self.kits } else { self.attempts }
    }
}

/// The items of slot s among count. Item y lies in slot y modulo the slots.
pub fn in_slot(count: usize, slots: usize, s: usize) -> usize {
    (count + slots - 1 - s) / slots
}

/// What Commit reads of an attempt, and then erases.
pub struct Nonce {
    /// The slot of x.
    pub slot: usize,
    /// The planes of the points of x_1 and x_2 (twice these on half integers), each in the ring of its part.
    pub x: [Vec<u64>; 2],
    /// The points of mu at 0.
    pub mask: Vec<u32>,
    /// In two rounds, at a garbler, the value of its vector K: LABEL values modulo M_0.
    pub own: Vec<u32>,
    /// Under a sealed key, the private seed.
    #[cfg(feature = "sealed")]
    pub seed: Option<Box<Digest>>,
}

impl Drop for Nonce {
    fn drop(&mut self) {
        #[cfg(feature = "sealed")]
        if let Some(seed) = &mut self.seed {
            seed.zeroize();
        }
        self.x.zeroize();
        self.mask.zeroize();
        self.own.zeroize();
    }
}

/// What a party keeps of an attempt.
pub struct Attempt {
    /// For each bundle, the sum over the lanes s of l_s(j) times the point of mu in lane s.
    pub packed: Vec<u32>,
    /// The points of the scaled u: 256 residues modulo m_0.
    pub u: Vec<u64>,
    /// In two rounds, the points of the scaled Gamma: 128 residues modulo M_0.
    pub gamma: Vec<u64>,
    /// In two rounds, the points of K of each garbler, rising: LABEL values modulo M_0 each.
    pub labels: Vec<u32>,
}

impl Drop for Attempt {
    fn drop(&mut self) {
        self.packed.zeroize();
        self.u.zeroize();
        self.gamma.zeroize();
        self.labels.zeroize();
    }
}

/// A kit.
pub struct Kit {
    /// The slot of its bits and seeds.
    pub slot: usize,
    /// The point of the mask modulo m_0.
    pub mask: u64,
    /// The points in E of the verdict bits.
    pub bits: Vec<u8>,
}

impl Drop for Kit {
    fn drop(&mut self) {
        self.mask.zeroize();
        self.bits.zeroize();
    }
}

/// What a party holds at the pass of a batch.
pub struct Made {
    /// The body of the request.
    pub order: Order,
    /// The name of the batch.
    pub rid: Digest,
    /// Its last digest.
    pub digest: Digest,
    /// By attempt.
    pub nonces: Vec<Nonce>,
    /// By attempt.
    pub attempts: Vec<Attempt>,
    /// The kits. In two rounds kit y belongs to attempt y.
    pub kits: Vec<Kit>,
    /// In two rounds, the points of Delta of all holders, LABEL values each.
    pub steps: Vec<u32>,
    /// In two rounds, the value of the own Delta.
    pub own_step: Vec<u32>,
}

impl Drop for Made {
    fn drop(&mut self) {
        self.steps.zeroize();
        self.own_step.zeroize();
    }
}
