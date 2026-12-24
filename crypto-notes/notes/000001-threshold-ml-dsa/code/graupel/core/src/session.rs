//! What parties and coordinator compute alike: the task, the coin, the opened w and the forms of messages.
use crate::commit::{self, COMMITMENT, OPENER};
use crate::fips::{LEN_K, LEN_L, Q};
use crate::gate::P4;
use crate::hash::{self, Digest};
use crate::key::GroupKey;
use crate::pick::ROUNDED;
use crate::wire::{self, piece};
use crate::{Abort, lock};
use graupel_fhe::ATTEMPTS;
use zeroize::Zeroizing;

/// The most blocks in one batch.
pub const MAX_BLOCKS: usize = 8;
/// Shares of v and of z carry eight more bits, so that the sum of the flooding noise rounds away.
pub const GUARD: u32 = 8;
/// The modulus of a share of v.
pub const V_SHARE: u64 = P4 << GUARD;
/// The modulus of a share of z.
pub const Z_SHARE: u64 = Q << GUARD;
/// The bytes of a hidden share of w, of a share of v, of a returned v and of a share of z.
pub const W_BYTES: usize = wire::length(LEN_K, ROUNDED);
pub(crate) const V_SHARE_BYTES: usize = wire::length(1, V_SHARE);
pub(crate) const V_BYTES: usize = wire::length(1, P4);
pub(crate) const Z_BYTES: usize = wire::length(LEN_L, Z_SHARE);

/// A request to prepare a batch: the key, a count of blocks and the signers.
#[derive(Clone)]
pub struct Task {
    /// The hash of the task's bytes.
    pub id: Digest,
    /// The count of blocks, each of seven attempts.
    pub blocks: usize,
    /// The signers' numbers, rising.
    pub signers: Vec<u8>,
}

/// Whether the numbers rise strictly from least on, and stay at or below most.
fn rising(numbers: &[u8], least: usize, most: usize) -> bool {
    let (mut rises, mut floor) = (true, least);
    for k in 0..numbers.len() {
        rises = rises && floor <= numbers[k] as usize && numbers[k] as usize <= most;
        floor = numbers[k] as usize + 1;
    }
    rises
}

impl Task {
    /// The identifier of the key, the count of blocks and the signers in a row.
    pub fn encode(key: &GroupKey, blocks: u8, signers: &[u8]) -> Vec<u8> {
        let mut out = key.id().to_vec();
        out.push(blocks);
        out.extend_from_slice(signers);
        out
    }

    /// Accepts a task on this key with 1 to 8 blocks and at least T distinct parties.
    pub fn decode(key: &GroupKey, bytes: &[u8]) -> Result<Self, Abort> {
        if bytes.len() < 65 + key.threshold as usize || bytes[..64] != key.id()[..] {
            return Err(Abort::BadTask);
        }
        let (blocks, signers) = (bytes[64] as usize, &bytes[65..]);
        if blocks < 1 || blocks > MAX_BLOCKS || !rising(signers, 1, key.parties as usize) {
            return Err(Abort::BadTask);
        }
        Ok(Self { id: hash::task(bytes), blocks, signers: signers.to_vec() })
    }

    /// The count of attempts in the batch.
    pub fn attempts(&self) -> usize {
        ATTEMPTS * self.blocks
    }

    /// The joint coin, once each listed opener has opened its commitment.
    pub fn coin(&self, commitments: &[u8], openers: &[u8]) -> Result<Digest, Abort> {
        if commitments.len() != COMMITMENT * self.signers.len()
            || openers.len() != OPENER * self.signers.len()
        {
            return Err(Abort::Malformed);
        }
        let (mut opened, mut pieces) = (true, Vec::with_capacity(64 * self.signers.len()));
        for place in 0..self.signers.len() {
            let (party, opener) = (self.signers[place], piece(openers, OPENER, place));
            opened = opened
                && commit::check(
                    &hash::commit_coin(&self.id, party, opener),
                    piece(commitments, COMMITMENT, place),
                )
                .is_ok();
            pieces.extend_from_slice(&hash::coin_piece(&self.id, party, opener));
        }
        if !opened {
            return Err(Abort::BadOpening);
        }
        Ok(hash::coin(&self.id, &self.signers, commitments, &pieces))
    }
}

/// Whether a request names distinct attempts of a batch of this size, rising.
pub fn valid_request(attempts: &[u8], size: usize) -> bool {
    !attempts.is_empty() && rising(attempts, 0, size - 1)
}

/// The public part of a prepared attempt: each signer's commitment, and the sum of the hidden shares of w.
pub struct Prepared {
    /// The number of the attempt in its batch.
    pub number: usize,
    commitments: Vec<u8>,
    sum: Zeroizing<Vec<u64>>,
}

impl Prepared {
    /// Reads attempt i from the reply to the third round: each signer's commitments, and then the sums.
    pub fn read(task: &Task, reply: &[u8], i: usize) -> Result<Self, Abort> {
        let (signers, attempts) = (task.signers.len(), task.attempts());
        if reply.len() != attempts * (COMMITMENT * signers + W_BYTES) {
            return Err(Abort::Malformed);
        }
        let mut commitments = Vec::with_capacity(COMMITMENT * signers);
        for place in 0..signers {
            commitments.extend_from_slice(piece(reply, COMMITMENT, attempts * place + i));
        }
        let sums = &reply[COMMITMENT * signers * attempts..];
        let sum = wire::read(piece(sums, W_BYTES, i), LEN_K, ROUNDED)?;
        Ok(Self { number: i, commitments, sum })
    }

    /// The rounded w: the sum less each signer's stream. openers lists, for each signer, its openers of count attempts,
    /// of which this attempt is number at.
    pub fn open_w(
        &self,
        task: &Task,
        batch: &Digest,
        openers: &[u8],
        count: usize,
        at: usize,
    ) -> Result<Vec<u16>, Abort> {
        let (mut w, mut opened) = (Vec::with_capacity(LEN_K), true);
        for k in 0..LEN_K {
            w.push(self.sum[k] as u16);
        }
        for place in 0..task.signers.len() {
            let (party, opener) = (task.signers[place], piece(openers, OPENER, count * place + at));
            let (due, hiding) = hash::commit_w(batch, self.number, party, opener);
            opened = opened && commit::check(&due, piece(&self.commitments, COMMITMENT, place)).is_ok();
            uncover(&mut w, &hiding);
        }
        if opened { Ok(w) } else { Err(Abort::BadOpening) }
    }
}

/// Takes one stream away. The low 14 bits of each value count.
fn uncover(w: &mut [u16], stream: &[u64]) {
    for k in 0..w.len() {
        w[k] = w[k].wrapping_sub(stream[k] as u16);
    }
}

/// The stream that hides a party's share of z until the lock shows its unlock key.
pub fn z_mask(batch: &Digest, attempt: usize, party: u8, unlock_key: &[u8]) -> Zeroizing<Vec<u64>> {
    hash::mask_z(batch, attempt, party, unlock_key, Z_SHARE)
}

/// The values v' that the coordinator returns, each in five bytes of its own.
pub fn read_values(reply: &[u8], count: usize) -> Result<Vec<u64>, Abort> {
    if reply.len() != V_BYTES * count {
        return Err(Abort::Malformed);
    }
    let (mut values, mut read) = (Vec::with_capacity(count), true);
    for k in 0..count {
        match wire::read(piece(reply, V_BYTES, k), 1, P4) {
            Ok(value) => values.push(value[0]),
            Err(_) => read = false,
        }
    }
    if read { Ok(values) } else { Err(Abort::Malformed) }
}

/// The bytes of a share of the lock.
pub fn lock_bytes(signers: usize) -> usize {
    wire::length(lock::Layout::of(signers).count, lock::MODULUS)
}

/// M' of FIPS 204 for pure ML-DSA with a context string of at most 255 bytes.
pub fn formatted(context: &[u8], message: &[u8]) -> Result<Vec<u8>, Abort> {
    if context.len() > 255 {
        return Err(Abort::Malformed);
    }
    Ok(prefixed(context, message))
}

/// The same, for a context string whose length the caller has tested.
pub(crate) fn prefixed(context: &[u8], message: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(2 + context.len() + message.len());
    out.push(0);
    out.push(context.len() as u8);
    out.extend_from_slice(context);
    out.extend_from_slice(message);
    out
}

/// M' of a key file: the byte 255, which no message of FIPS 204's forms starts with, and the hash of the report.
pub fn key_file_form(report: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(65);
    out.push(0xff);
    out.extend_from_slice(&crate::hash::report(report));
    out
}
