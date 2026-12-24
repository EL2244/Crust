//! The two deals of each kind of run, one of working values and one of output values, and a party's shares of
//! them.
use core::ops::Range;

use crate::engine::Data;
use crate::engine::check;
use crate::engine::deal::{Both, Deal};
use crate::field::{Fp, Fq};
use crate::link::{Link, Received};
use crate::program::{Masked, Program};
use crate::quorum::Quorum;
use crate::quorum::Side::{Dealers, New, Old};
use crate::secret::Secret;
use crate::wire::Field;

/// The counts of dealt values that the program of a batch or a key generation needs, not counting the values
/// of the check.
#[derive(Clone, Copy, Debug)]
pub struct Sizes {
    pub signs: usize,
    pub masks: usize,
    pub kept: usize,
    pub kept_q: usize,
    pub products: usize,
    /// Room for the values that the program computes.
    pub made: usize,
}

impl Sizes {
    pub const KEY: Self =
        Self { signs: 30_984, masks: 6_151, kept: 10_147, kept_q: 1_301, products: 44_305, made: 80_000 };

    pub fn batch(attempts: usize) -> Self {
        Self {
            signs: 62_716 * attempts,
            masks: 3_981 * attempts,
            kept: 6_130 * attempts + 2_816,
            kept_q: 5_632 * attempts,
            products: 72_329 * attempts,
            made: 40_000 * attempts,
        }
    }

    pub fn deals(&self) -> Deals {
        let plain = [self.signs + self.masks + check::values(self.products), check::PLAIN_Q];
        let kept = [self.kept + 8, self.kept_q + 16];
        Deals([Deal::new(false, &Dealers, plain), Deal::new(true, &Old, kept)])
    }

    /// The room that a dealer's program needs beside its working shares mod P.
    pub fn room(&self) -> usize {
        self.kept + 1 + self.made
    }

    /// The party's program. At a dealer it takes the working shares mod P of sources and masks, together with
    /// a copy of the output shares mod P, and leaves the working shares of the check in `points.plain`. A
    /// party with no working shares gets the program of `followed`.
    pub fn program(&self, points: &mut Points) -> Program {
        if points.plain.is_empty() {
            return self.followed();
        }
        let plain = self.signs + self.masks;
        let mut own = Secret::new(Vec::with_capacity(points.plain.len() - plain));
        own.extend_from_slice(&points.plain[plain..]);
        let mut all = core::mem::replace(&mut points.plain, own);
        all.truncate(plain);
        all.extend_from_slice(&points.kept[..self.kept]);
        Program::new(all, self.signs, [plain, self.kept], plain + self.kept)
    }

    /// The program of a party with no working shares.
    pub fn followed(&self) -> Program {
        let plain = self.signs + self.masks;
        Program::public(self.signs, [plain, self.kept], plain + self.kept)
    }
}

/// The deal of working values and the deal of output values.
pub struct Deals(pub [Deal; 2]);

/// A party's shares of both deals, mod P and mod q. A party that a deal does not reach has empty vectors for
/// it.
#[derive(Default)]
pub struct Points {
    pub plain: Secret<Vec<Fp>>,
    pub plain_q: Secret<Vec<Fq>>,
    pub kept: Secret<Vec<Fp>>,
    pub kept_q: Secret<Vec<Fq>>,
}

impl Deals {
    /// The deals of a resharing: coins and blinds to S, and masks of these many shares with their blinds to
    /// the new parties.
    pub fn resharing(shares: [usize; 2]) -> Self {
        Self([Deal::new(false, &Dealers, [32, 64]), Deal::new(true, &New, [shares[0] + 16, shares[1] + 32])])
    }

    pub fn fields(&self, quorum: &Quorum) -> Vec<Field> {
        let mut fields = Vec::with_capacity(2);
        fields.push(self.0[0].field(quorum));
        fields.push(self.0[1].field(quorum));
        fields
    }

    /// A dealer's own values in both deals, and the data of the two fields that it sends.
    pub fn send(&self, link: &Link) -> ((Both, Both), Data) {
        let ((plain, first), (kept, second)) = (self.0[0].send(link), self.0[1].send(link));
        let mut data = Vec::with_capacity(2);
        data.push(first);
        data.push(second);
        ((plain, kept), data)
    }

    /// The party's shares, from its own values and the fields of the two deals, which come first in the
    /// round, with this much room beside the working shares mod P.
    pub fn take_at(
        &self,
        link: &Link,
        (plain, kept): (Both, Both),
        received: &Received,
        room: usize,
    ) -> Points {
        let ((plain, plain_q), (kept, kept_q)) = (
            self.0[0].take_at(link, plain, received, 0, room),
            self.0[1].take_at(link, kept, received, 1, 0),
        );
        Points { plain, plain_q, kept, kept_q }
    }
}

impl Points {
    /// The party's shares of the output masks in `masks` plus the values revealed at these places, up to the
    /// shorter of the two. The result is empty if the range lies outside the party's output shares, as at the
    /// coordinator.
    pub fn plus(&self, masks: Range<usize>, revealed: &[Fp]) -> Secret<Vec<Fp>> {
        let mut out = Secret::new(Vec::new());
        if masks.start <= masks.end && masks.end <= self.kept.len() {
            let count = if masks.end - masks.start < revealed.len() {
                masks.end - masks.start
            } else {
                revealed.len()
            };
            out = Secret::new(Vec::with_capacity(count));
            for k in 0..count {
                out.push(self.kept[masks.start + k] + revealed[k]);
            }
        }
        out
    }

    /// The same for relations that revealed a value less output masks.
    pub fn unmasked(&self, program: &Program, masked: &Masked) -> Secret<Vec<Fp>> {
        self.plus(
            masked.masks.start..masked.masks.end,
            program.revealed(masked.revealed.start..masked.revealed.end),
        )
    }
}
