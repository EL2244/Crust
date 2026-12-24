//! The MAC check in the open, in two echoes: each signer commits to its padded check share, all open, and the
//! shares must sum to zero. Signing makes no such check, since the cover takes its place.
use crate::channel::{Channel, Landed, Round, Wiped};
use crate::coins::Coins;
use crate::commitment;
use crate::error::{Abort, check, due};
use crate::field::Fp;
use crate::labels::Echo;
use crate::mac::{KEYS, Opening, check_share};
use crate::pads::pad_check;
use crate::rounds::{self, CHECK_SHARE};
use crate::secret::Secret;
use crate::wire::{Field, Vector, fits, read_into, write_values};

/// A check between its rounds. The coordinator follows the rounds and tests nothing.
pub struct MacCheck {
    open: Echo,
    opening: Secret<Vec<u8>>,
    commitments: Option<Wiped<Landed>>,
}

impl MacCheck {
    /// No check is under way.
    pub fn idle() -> Self {
        Self { open: Echo::Stored, opening: Secret::new(Vec::new()), commitments: None }
    }

    /// The round of commitments. Each set of rows comes with its returned values, or with none if it claims zero.
    pub fn commit(
        channel: &Channel,
        coins: &Coins,
        echoes: [Echo; 2],
        sets: Vec<(Opening, Vec<Fp>)>,
    ) -> Result<(Self, Round), Abort> {
        let fields = vec![rounds::check_commit(echoes[0])];
        if !channel.is_party {
            let check = Self { open: echoes[1], opening: Secret::new(Vec::new()), commitments: None };
            return Ok((check, Round::silent(fields)));
        }
        let mut share = check_share(sets);
        pad_check(channel, &mut share[..]);
        let value = Secret::new(write_values(&share[..]));
        let mut rnd = coins.check(&channel.digest, &value)?;
        let (commitment, opening) = commitment::commit(channel, echoes[1], &value, &mut rnd);
        Ok((Self { open: echoes[1], opening, commitments: None }, Round::new(fields, vec![commitment])))
    }

    /// The round of openings, with fields that other parties send beside it.
    pub fn open(&mut self, commitments: Landed, beside: &[Field]) -> Round {
        self.commitments = Some(Wiped::new(commitments));
        let mut fields = vec![rounds::check_open(self.open)];
        fields.extend_from_slice(beside);
        Round::with_first(fields, vec![self.opening.to_vec()])
    }

    /// C5 on each opening, and then C6: the opened shares sum to zero.
    pub fn settle(&mut self, channel: &Channel, openings: &Landed) -> Result<(), Abort> {
        let (commitments, mut opens, mut shares) = (due(self.commitments.take())?, true, Vec::<Fp>::new());
        if !channel.is_party {
            return Ok(());
        }
        for place in 0..openings.senders(0) {
            let (listed, opening) = (commitments.entry(0, place), openings.entry(0, place));
            let (value, holds) = commitment::open(channel, place, self.open, listed, opening, CHECK_SHARE);
            opens &= holds && fits(&[Vector::values(KEYS)], &value);
            read_into(&value, &mut shares);
        }
        check(Abort::Opening, opens)?;
        let mut total = [Fp::ZERO; KEYS];
        for i in 0..shares.len() {
            total[i % KEYS] = total[i % KEYS] + shares[i];
        }
        check(Abort::MacCheck, total[0] == Fp::ZERO && total[1] == Fp::ZERO && total[2] == Fp::ZERO)
    }
}
