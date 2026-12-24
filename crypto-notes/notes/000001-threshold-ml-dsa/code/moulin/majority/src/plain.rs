//! Plain preprocessing, rounds 2 to 16: the deal, signs and rounding, the program of nonces and coins, and the check.
use moulin_core::dist::{ATTEMPTS, BITS, BLOCK, COORDINATES, M, SIGNS, V};
use moulin_core::field::{Fp, Fq};
use moulin_core::fips::LEN_K;
use moulin_core::hadamard::on_blocks;
use moulin_core::ntt::{N, forward_each};
use moulin_core::pack::Vector;
use moulin_core::params::{POLYNOMIALS, Params};
use moulin_core::secret::Secret;

use crate::channel::{Message, empty};
use crate::coins::{COIN_BITS, Coins, STEPS, TIED, are_bits, first_one};
use crate::committee::Task;
use crate::engine::{Engine, HALF, Sizes, bits};
use crate::prepare::{Early, Made, Outputs};
use crate::relations::Relations;
use crate::wire::{Field, Landed, Route};
use crate::{Abort, require};

/// The signs of one coordinate of a nonce: fourteen in two weighted sums, seven that are counted, and an outer sign.
pub const RUNS: usize = SIGNS + BITS + 1;

/// Half of the weighted sum of the first fourteen signs of each coordinate of a block.
fn half_sum(signs: &[Fp], weights: &[i64; SIGNS]) -> Secret<Vec<Fp>> {
    let mut out = Secret::new(vec![Fp::ZERO; BLOCK]);
    for i in 0..SIGNS {
        let weight = HALF * Fp::from_i64(weights[i]);
        for g in 0..BLOCK {
            out[g] = out[g] + weight * signs[BLOCK * i + g];
        }
    }
    out
}

/// Writes the products of slot k of the correlation of a nonce with the key's mask, both given by slots.
pub fn correlation(relations: &mut Relations, params: &Params, nonce: &[Fp], mask: &[Fp], k: usize) {
    for b in 0..POLYNOMIALS {
        relations.product(Fp::from_i64(params.scale(b)) * nonce[N * b + k], mask[N * b + N - 1 - k]);
    }
}

/// One party's state.
pub struct Plain {
    engine: Engine,
    signs: Secret<Vec<Fp>>,
    coins: Coins,
    /// The coordinator's word, and the opened values of the nonces and of the correlations.
    images: Vec<Fq>,
    nonces: Vec<Fp>,
    correlations: Vec<Fp>,
    outputs: Outputs,
}

impl Plain {
    /// The state before round 2. For each attempt there are 2,816 + 1,165 plain masks (inner products and coins), 5,632 +
    /// 256 + 242 kept values (two candidates, the correlation and the ties), and products for 62,716 squares, three
    /// vectors of 2,816 and 1,165 steps of the coins.
    pub fn new(task: &Task) -> Self {
        let k = task.attempts;
        let kept = [6_130 * k + COORDINATES + task.extra[0], 2 * COORDINATES * k + task.extra[1]];
        let sizes = Sizes {
            signs: 62_716 * k,
            masks: 3_981 * k,
            kept,
            first: (2 * k + 1) * COORDINATES,
            products: 72_329 * k,
        };
        let (signs, coins, outputs) = (Secret::new(Vec::new()), Coins::default(), Outputs::default());
        Self {
            engine: Engine::new(sizes),
            signs,
            coins,
            images: Vec::new(),
            nonces: Vec::new(),
            correlations: Vec::new(),
            outputs,
        }
    }

    /// The points of candidate c among the kept values, or none.
    fn candidate<F>(all: &[F], c: usize) -> &[F] {
        if all.is_empty() { all } else { &all[COORDINATES * c..COORDINATES * (c + 1)] }
    }

    /// Round 3: the squares, the echo on the deal, and the rounding.
    fn third(&mut self, e: &Early, landed: &Landed) -> Message {
        let (mut fields, mut entries) = self.engine.squares(&e.ch, landed);
        let (kept, count) = (&self.engine.kept, 2 * e.task.attempts);
        let (field, entry) = e.dithers.round(&e.ch, &e.params, &e.seeds, &kept.0, &kept.1, count);
        fields.push(field);
        entries.push(entry);
        fields.push(Field::plain(&e.ch.group, Route::Word, &[], &[Vector::bytes(64)]));
        entries.push(empty());
        (fields, entries)
    }

    /// Round 4: the inner product of each coordinate, the first products of the coins, and the audit.
    fn fourth(&mut self, e: &Early, landed: &Landed) -> Result<Message, Abort> {
        let k = e.task.attempts;
        self.signs = self.engine.signs(landed)?;
        for b in 0..if self.engine.deals_in() { k / ATTEMPTS } else { 0 } {
            let signs = &self.signs[RUNS * BLOCK * b..RUNS * BLOCK * (b + 1)];
            let (left, counted) = (half_sum(signs, &V), bits(&signs[BLOCK * SIGNS..BLOCK * (SIGNS + BITS)]));
            for g in 0..BLOCK {
                let mut count = Fp::ZERO;
                for i in 0..BITS {
                    count = count + counted[BLOCK * i + g];
                }
                self.engine.work.times(left[g], count);
            }
        }
        self.coins = Coins::new(bits(&self.signs[self.signs.len().min(RUNS * COORDINATES * k)..]));
        self.coins.open(0, &mut self.engine.work);
        let (mut message, kept) = (self.engine.open(&e.ch, (COORDINATES + STEPS[0]) * k), &self.engine.kept);
        e.audit.answer(&e.ch, &e.params, &e.seeds, &kept.0, &kept.1, &mut message);
        message.0.push(Field::plain(&e.ch.group, Route::Word, &[], &[Vector::values_q(LEN_K * k)]));
        message.1.push(empty());
        Ok(message)
    }

    /// Round 5: each nonce, which is the outer sign times the mixed coordinates, less its rounded candidate.
    fn nonces(&mut self, e: &Early, products: &[Fp]) {
        for b in 0..products.len() / BLOCK {
            let signs = &self.signs[RUNS * BLOCK * b..RUNS * BLOCK * (b + 1)];
            let mut mixed = half_sum(signs, &M);
            for g in 0..BLOCK {
                mixed[g] = mixed[g] + products[BLOCK * b + g];
            }
            on_blocks(&mut mixed);
            for g in 0..BLOCK {
                let mask = self.engine.kept.0
                    [COORDINATES * e.audit.live[ATTEMPTS * b + g / COORDINATES] + g % COORDINATES];
                self.engine.work.relations.product(signs[BLOCK * (RUNS - 1) + g], mixed[g]);
                self.engine.work.relations.close(Fp::ZERO, mask);
            }
        }
        self.signs = Secret::new(Vec::new());
    }

    /// Round 6: the correlation of each nonce with the mask of the key.
    fn correlate(&mut self, e: &Early, nonces: &[Fp]) {
        let mut mask = Secret::new(Self::candidate(&self.engine.kept.0, 2 * e.task.attempts).to_vec());
        let mut slots = Secret::new(nonces.to_vec());
        forward_each(&mut mask);
        forward_each(&mut slots);
        for n in 0..N * (nonces.len() / COORDINATES) {
            correlation(
                &mut self.engine.work.relations,
                &e.params,
                Self::candidate(&slots, n / N),
                &mask,
                n % N,
            );
            self.engine.tie(Fp::ZERO);
        }
    }

    /// Round 10: the bits [r < P] open, and the values of each candidate are tied to kept masks.
    fn tie(&mut self, k: usize) {
        for c in 0..2 * k {
            self.engine.work.relations.close(self.coins.in_range(c), Fp::ZERO);
        }
        for c in 0..2 * k {
            let tied = self.coins.tied(c);
            for j in 0..TIED {
                self.engine.tie(tied[j]);
            }
        }
        self.coins = Coins::default();
    }

    /// Rounds 5 to 10, on the reply to the round before.
    fn program(&mut self, e: &Early, landed: &Landed) -> Message {
        let (k, step, opened) = (e.task.attempts, e.ch.round - 5, landed.values::<Fp>(0, 0));
        let (lead, out) = (opened.len() - STEPS[step] * k, self.engine.land(&opened));
        if step == 0 {
            self.images = landed.values(3, 0);
        } else if step == 1 {
            self.nonces = opened[..lead].to_vec();
        } else if step == 2 {
            self.correlations = opened[..lead].to_vec();
        }
        if self.engine.deals_in() {
            self.coins.land(step, &out[lead..]);
            if step == 0 {
                self.nonces(e, &out[..lead]);
            } else if step == 1 {
                self.correlate(e, &out[..lead]);
            }
            if step < 5 { self.coins.open(step + 1, &mut self.engine.work) } else { self.tie(k) }
        }
        let count = [COORDINATES + STEPS[1], N + STEPS[2], STEPS[3], STEPS[4], STEPS[5], 2 + 2 * TIED][step];
        self.engine.open(&e.ch, count * k)
    }

    /// The outputs: each is a kept mask plus the value that opened under it. An attempt with no candidate in range is void.
    fn keep(&mut self, e: &Early, landed: &Landed) -> Result<(), Abort> {
        let (k, opened, engine) = (e.task.attempts, landed.values::<Fp>(0, 0), &mut self.engine);
        require(are_bits(&opened[..2 * k]), Abort::NoBit)?;
        engine.land(&opened);
        let first = (2 * k + 1) * COORDINATES;
        self.outputs.mask = Secret::new(Self::candidate(&engine.kept.0, 2 * k).to_vec());
        if !engine.kept.0.is_empty() {
            let (p, q, [x, y]) = (6_130 * k + COORDINATES, 2 * COORDINATES * k, e.task.extra);
            self.outputs.extra = (
                Secret::new(engine.kept.0[p..p + x].to_vec()),
                Secret::new(engine.kept.1[q..q + y].to_vec()),
            );
        }
        for i in 0..k {
            let (c, live) = (first_one(&opened, 2 * i, 2 * i + 2), e.audit.live[i]);
            let told = Self::candidate(&self.nonces, i).to_vec();
            self.outputs.attempts.push(if c == 2 * i + 2 {
                None
            } else {
                Some(Box::new(Made {
                    image: self.images[LEN_K * i..LEN_K * (i + 1)].to_vec(),
                    nonce: engine.unmasked(COORDINATES * live, &told),
                    correlation: engine.unmasked(first + N * i, &self.correlations[N * i..N * (i + 1)]),
                    coin: engine.unmasked(
                        first + N * k + TIED * c,
                        &opened[2 * k + TIED * c..2 * k + TIED * (c + 1)],
                    ),
                    mask_q: Secret::new(Self::candidate(&engine.kept.1, live).to_vec()),
                    told,
                }))
            });
        }
        Ok(())
    }

    /// The message of the next round, and none once the check has passed.
    pub fn step(&mut self, e: &Early, landed: &Landed) -> Result<Option<Message>, Abort> {
        match e.ch.round {
            2 => Ok(Some(self.engine.deal(&e.ch))),
            3 => Ok(Some(self.third(e, landed))),
            4 => Ok(Some(self.fourth(e, landed)?)),
            5..=10 => Ok(Some(self.program(e, landed))),
            11 => {
                self.keep(e, landed)?;
                Ok(Some(self.engine.check_start(&e.ch)))
            }
            round => self.engine.check(&e.ch, landed, round - 11),
        }
    }

    /// The outputs. All other points go.
    pub fn outputs(self) -> Outputs {
        self.outputs
    }
}

#[cfg(test)]
mod tests;

const _: () = assert!(RUNS * COORDINATES + COIN_BITS == 62_716);
