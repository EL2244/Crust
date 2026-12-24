//! The one-way function and its extended witness (FAEST v3, Fig. 7.13), for a secret key.

use crate::aes_steps::{self, SBOX_CONSTANT, bit_rows};
use faest::Params;
use tf_core::Gf128;
use tf_core::aes::{Aes128, RCON};
use tf_mpc::sboxes::{Sboxes, State};
use tf_mpc::{Abb, Result, Shared};
use tf_net::Meter;

const ROUNDS: usize = RCON.len();

/// The image `y` of `key` under the one-way function with public input `x`; both are 1 x 128.
pub fn output(abb: &mut dyn Abb, params: &Params, key: &Shared, x: &[u8; 16]) -> Result<Shared> {
    let ciphertext = Encryption::new(abb, params, key, x).finish(abb)?.state.transpose();
    Ok(if params.even_mansour() { ciphertext ^ key } else { ciphertext })
}

/// The round keys of the public AES key `x`, one after another.
pub(crate) fn public_round_keys(x: &[u8; 16]) -> Vec<u8> {
    Aes128::new(Gf128::from_bytes(*x)).round_keys().iter().flat_map(|key| key.to_bytes()).collect()
}

/// The encryption inside the one-way function, in progress, with one bit in each row.
#[derive(Clone)]
pub struct Encryption {
    key: Shared,
    rounds_done: usize,
    state: Shared,
    schedule: Schedule,
    /// The first word of each secret round key after the first.
    key_words: Vec<Shared>,
    /// The states after ShiftRows in rounds 2, 4, 6 and 8.
    kept_states: Vec<Shared>,
}

#[derive(Clone)]
enum Schedule {
    /// All the round keys.
    Public(Vec<u8>),
    /// The latest round key.
    Secret(Shared),
}

impl Encryption {
    /// Starts on `key` (1 x 128) and the public input `x`.
    pub fn new(abb: &dyn Abb, params: &Params, key: &Shared, x: &[u8; 16]) -> Self {
        assert_eq!((key.rows(), key.lanes()), (1, 128));
        let key = key.transpose();
        // Even-Mansour swaps the roles of the key and the block, which leaves their sum as it is.
        let state = abb.constant(&bit_rows(x, 1)) ^ &key;
        let schedule = if params.even_mansour() {
            Schedule::Public(public_round_keys(x))
        } else {
            Schedule::Secret(key.clone())
        };
        Self { key, rounds_done: 0, state, schedule, key_words: Vec::new(), kept_states: Vec::new() }
    }

    /// Wraps `sboxes` so that each layer also does one round of this encryption, at no cost in rounds.
    pub fn alongside<'a>(&'a mut self, sboxes: &'a mut dyn Sboxes) -> impl Sboxes {
        Alongside { sboxes, encryption: self }
    }

    /// Does any rounds that are left, and returns the extended witness (1 x `ell`).
    pub fn witness(self, abb: &mut dyn Abb) -> Result<Shared> {
        let Self { key, key_words, kept_states, .. } = self.finish(abb)?;
        let parts: Vec<_> = std::iter::once(&key).chain(&key_words).chain(&kept_states).collect();
        Ok(Shared::stack(&parts).transpose())
    }

    /// The bytes that the next round inverts, one in each lane, unless all rounds are done.
    fn sbox_inputs(&self) -> Option<Shared> {
        let bits = match &self.schedule {
            _ if self.rounds_done == ROUNDS => return None,
            Schedule::Public(_) => self.state.clone(),
            Schedule::Secret(key) => Shared::stack(&[&self.state, &key.map(aes_steps::rotated_last_words)]),
        };
        Some(bits.reshape(bits.rows() / 8, 8).transpose())
    }

    /// Completes a round, given the inverses of its [`sbox_inputs`](Self::sbox_inputs).
    fn advance(&mut self, one: &[bool], inverses: &Shared) {
        let count = inverses.lanes();
        let mut substituted = inverses.transpose().reshape(8 * count, 1).map(aes_steps::sbox_matrix);
        substituted.add_public(one, &bit_rows(&vec![SBOX_CONSTANT; count], 1));
        self.rounds_done += 1;

        self.state = substituted.select_rows(0..128).map(aes_steps::shift_rows);
        if self.rounds_done < ROUNDS {
            if self.rounds_done.is_multiple_of(2) {
                self.kept_states.push(self.state.clone());
            }
            self.state = self.state.map(aes_steps::mix_columns);
        }
        match &mut self.schedule {
            Schedule::Public(keys) => {
                self.state.add_public(one, &bit_rows(&keys[16 * self.rounds_done..][..16], 1));
            }
            Schedule::Secret(key) => {
                let mut word = substituted.select_rows(128..160) ^ &key.map(aes_steps::first_words);
                word.add_public(one, &bit_rows(&[RCON[self.rounds_done - 1], 0, 0, 0], 1));
                *key = aes_steps::next_round_key(key, &word);
                self.state ^= key;
                self.key_words.push(word);
            }
        }
    }

    /// [`advance`](Self::advance) on all but the first `lanes` of `inverses`, which it returns.
    fn advance_after(&mut self, one: &[bool], inverses: &Shared, lanes: usize) -> Shared {
        self.advance(one, &inverses.slice_lanes(lanes..inverses.lanes()));
        inverses.slice_lanes(0..lanes)
    }

    fn finish(mut self, abb: &mut dyn Abb) -> Result<Self> {
        while let Some(bytes) = self.sbox_inputs() {
            let inverses = abb.gf256_inverse(&bytes)?;
            self.advance(abb.one(), &inverses);
        }
        Ok(self)
    }
}

impl State for Encryption {
    fn secrets(&mut self) -> Vec<&mut Shared> {
        let mut secrets = vec![&mut self.key, &mut self.state];
        if let Schedule::Secret(round_key) = &mut self.schedule {
            secrets.push(round_key);
        }
        secrets.into_iter().chain(&mut self.key_words).chain(&mut self.kept_states).collect()
    }
}

struct Alongside<'a> {
    sboxes: &'a mut dyn Sboxes,
    encryption: &'a mut Encryption,
}

impl Sboxes for Alongside<'_> {
    fn invert(&mut self, bytes: &Shared) -> Result<Shared> {
        let Some(extra) = self.encryption.sbox_inputs() else { return self.sboxes.invert(bytes) };
        let inverses = self.sboxes.invert(&Shared::concat(&[bytes, &extra]))?;
        Ok(self.encryption.advance_after(self.sboxes.one(), &inverses, bytes.lanes()))
    }

    fn invert_before(&mut self, bytes: &Shared, next: &dyn Fn(&Shared) -> Shared) -> Result<Shared> {
        let Some(extra) = self.encryption.sbox_inputs() else {
            return self.sboxes.invert_before(bytes, next);
        };
        let one = &self.sboxes.one().to_vec();
        let inverses = self.sboxes.invert_before(&Shared::concat(&[bytes, &extra]), &|inverses| {
            let mut encryption = self.encryption.clone();
            let layer = next(&encryption.advance_after(one, inverses, bytes.lanes()));
            encryption.sbox_inputs().map(|extra| Shared::concat(&[&layer, &extra])).unwrap_or(layer)
        })?;
        Ok(self.encryption.advance_after(one, &inverses, bytes.lanes()))
    }

    fn one(&self) -> &[bool] {
        self.sboxes.one()
    }

    fn widest(&self) -> usize {
        self.sboxes.widest()
    }

    fn meter(&mut self) -> &mut Meter {
        self.sboxes.meter()
    }
}
