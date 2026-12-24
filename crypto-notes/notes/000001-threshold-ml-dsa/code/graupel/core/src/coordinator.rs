//! The coordinator. It holds no secret and does no homomorphic work: it lists and sums what the signers send, opens
//! each w, picks the challenge, rounds v, and reads z once the lock shows the unlock keys.
use crate::Abort;
use crate::arith::{add_all, sub_mod};
use crate::commit::{COMMITMENT, OPENER};
use crate::ext::signature;
use crate::fips::{LEN_K, LEN_L, PublicKey, Q};
use crate::gate::P4;
use crate::hash::{self, Digest};
use crate::key::GroupKey;
use crate::lock::{self, Layout};
use crate::pads::GATE;
use crate::pick::{Offsets, Pick, ROUNDED, pick};
use crate::session::{
    GUARD, Prepared, Task, V_BYTES, V_SHARE, V_SHARE_BYTES, W_BYTES, Z_BYTES, Z_SHARE, formatted,
    key_file_form, lock_bytes, valid_request, z_mask,
};
use crate::wire;

/// All replies of a round must have one length, and one reply comes from each signer.
fn replies_of(replies: &[Vec<u8>], signers: usize, length: usize) -> Result<(), Abort> {
    if replies.len() != signers {
        return Err(Abort::Malformed);
    }
    let mut fit = true;
    for i in 0..replies.len() {
        fit = fit && replies[i].len() == length;
    }
    if fit { Ok(()) } else { Err(Abort::Malformed) }
}

/// The replies in a row.
fn joined(replies: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..replies.len() {
        out.extend_from_slice(&replies[i]);
    }
    out
}

/// The sum of each signer's vector of values below a modulus.
fn sum(replies: &[Vec<u8>], at: usize, count: usize, modulus: u64) -> Result<Vec<u64>, Abort> {
    let (length, mut total, mut read) = (wire::length(count, modulus), vec![0u64; count], true);
    for i in 0..replies.len() {
        let values = wire::read(&replies[i][at..at + length], count, modulus);
        read = read && values.is_ok();
        if let Ok(values) = values {
            add_all(&mut total, &values, modulus);
        }
    }
    if read { Ok(total) } else { Err(Abort::Malformed) }
}

/// A batch in preparation: the coordinator has sent the task.
pub struct Started {
    task: Task,
    key: PublicKey,
}

/// Starts a batch of this many blocks.
pub fn start(group: &GroupKey, blocks: u8, signers: &[u8]) -> Result<(Started, Vec<u8>), Abort> {
    let bytes = Task::encode(group, blocks, signers);
    let task = Task::decode(group, &bytes)?;
    Ok((Started { task, key: PublicKey::decode(&group.public_key) }, bytes))
}

/// The commitments to the coin are listed.
pub struct CommitmentsListed {
    started: Started,
    commitments: Vec<u8>,
}

impl Started {
    /// Lists the commitments to the coin.
    pub fn list_commitments(self, replies: &[Vec<u8>]) -> Result<(CommitmentsListed, Vec<u8>), Abort> {
        replies_of(replies, self.task.signers.len(), COMMITMENT)?;
        let commitments = joined(replies);
        Ok((CommitmentsListed { started: self, commitments: commitments.clone() }, commitments))
    }
}

/// The openers of the coin are listed, and the signers evaluate.
pub struct OpenersListed {
    started: Started,
}

impl CommitmentsListed {
    /// Lists the openers. Each must open its commitment, or no signer goes on.
    pub fn list_openers(self, replies: &[Vec<u8>]) -> Result<(OpenersListed, Vec<u8>), Abort> {
        replies_of(replies, self.started.task.signers.len(), OPENER)?;
        let openers = joined(replies);
        self.started.task.coin(&self.commitments, &openers)?;
        Ok((OpenersListed { started: self.started }, openers))
    }
}

/// A prepared batch at the coordinator.
pub struct Batch {
    task: Task,
    id: Digest,
    key: PublicKey,
    offsets: Offsets,
    reply: Vec<u8>,
    /// An attempt leaves when a session takes it.
    unused: Vec<bool>,
}

impl OpenersListed {
    /// Lists each signer's commitments to its shares of w, and sums the hidden shares. The sum is no secret: each
    /// share hides under a stream that opens only in a signing session.
    pub fn collect(self, replies: &[Vec<u8>]) -> Result<(Batch, Vec<u8>), Abort> {
        let attempts = self.started.task.attempts();
        let task = self.started.task;
        replies_of(replies, task.signers.len(), 64 + attempts * (COMMITMENT + W_BYTES))?;
        let mut id = [0; 64];
        id.copy_from_slice(&replies[0][..64]);
        let (mut reply, mut agree, mut read) = (Vec::new(), true, true);
        for i in 0..replies.len() {
            agree = agree && replies[i][..64] == id[..];
            reply.extend_from_slice(&replies[i][64..64 + COMMITMENT * attempts]);
        }
        if !agree {
            return Err(Abort::Disagreement);
        }
        for i in 0..attempts {
            let total = sum(replies, 64 + COMMITMENT * attempts + W_BYTES * i, LEN_K, ROUNDED);
            read = read && total.is_ok();
            if let Ok(total) = total {
                wire::write(&mut reply, &total, ROUNDED);
            }
        }
        if !read {
            return Err(Abort::Malformed);
        }
        let offsets = Offsets::new(&self.started.key);
        let unused = vec![true; attempts];
        let batch = Batch { task, key: self.started.key, offsets, id, reply: reply.clone(), unused };
        Ok((batch, reply))
    }
}

/// A signing session whose request has left.
pub struct Requested {
    batch: Batch,
    mu: [u8; 64],
    attempts: Vec<u8>,
}

impl Batch {
    /// Starts a session on these unused attempts for a message under a context.
    pub fn request(
        self,
        attempts: &[u8],
        context: &[u8],
        message: &[u8],
    ) -> Result<(Requested, Vec<u8>), Abort> {
        let formatted = formatted(context, message)?;
        self.request_formatted(attempts, &formatted)
    }

    /// Starts a session on these unused attempts for the key file of this report.
    pub fn request_key_file(self, attempts: &[u8], report: &[u8]) -> Result<(Requested, Vec<u8>), Abort> {
        self.request_formatted(attempts, &key_file_form(report))
    }

    /// Starts a session on these unused attempts for a formatted message M'.
    pub fn request_formatted(
        mut self,
        attempts: &[u8],
        formatted: &[u8],
    ) -> Result<(Requested, Vec<u8>), Abort> {
        if !valid_request(attempts, self.unused.len()) {
            return Err(Abort::Malformed);
        }
        let mut unused = true;
        for k in 0..attempts.len() {
            unused = unused && self.unused[attempts[k] as usize];
        }
        if !unused {
            return Err(Abort::AttemptUsed);
        }
        for k in 0..attempts.len() {
            self.unused[attempts[k] as usize] = false;
        }
        let mu = self.key.mu(formatted);
        let mut request = self.id.to_vec();
        request.extend_from_slice(attempts);
        Ok((Requested { batch: self, mu, attempts: attempts.to_vec() }, request))
    }

    /// Why request would refuse these attempts and this context. A refused request ends the batch, so a caller asks
    /// here first.
    pub fn refusal(&self, attempts: &[u8], context: &[u8]) -> Option<Abort> {
        if context.len() > 255 || !valid_request(attempts, self.unused.len()) {
            return Some(Abort::Malformed);
        }
        let mut unused = true;
        for k in 0..attempts.len() {
            unused = unused && self.unused[attempts[k] as usize];
        }
        if unused { None } else { Some(Abort::AttemptUsed) }
    }

    /// The attempts that no session has taken.
    pub fn unused(&self) -> Vec<u8> {
        let mut out = Vec::new();
        for a in 0..self.unused.len() {
            if self.unused[a] {
                out.push(a as u8);
            }
        }
        out
    }
}

/// An attempt whose challenge is picked.
struct Live {
    number: usize,
    pick: Pick,
}

/// The openers are listed, and the signers share v.
pub struct Picked {
    batch: Batch,
    id: Digest,
    mu: [u8; 64],
    live: Vec<Live>,
}

impl Requested {
    /// Gives up the session. Its attempts stay used, and the rest of the batch stays.
    pub fn abandon(self) -> Batch {
        self.batch
    }

    /// Unmasks and lists the openers, and picks each attempt's challenge, as each signer will.
    pub fn list_openers(self, replies: &[Vec<u8>]) -> Result<(Picked, Vec<u8>), Abort> {
        let (task, count) = (&self.batch.task, self.attempts.len());
        let (signers, hidden) = (task.signers.len(), OPENER * count);
        replies_of(replies, signers, hidden + GATE * (signers - 1))?;
        let id = self.batch.id;
        let start = hash::view_bodies(&id, &task.signers, &self.batch.reply);
        let view = hash::opening_view(&start, &self.attempts, &self.mu);
        let mut openers = Vec::with_capacity(hidden * signers);
        for place in 0..signers {
            let key = gate_key(replies, place, hidden);
            for at in 0..count {
                let mask = hash::view_mask(&view, task.signers[place], &key, self.attempts[at] as usize);
                for b in 0..OPENER {
                    openers.push(replies[place][OPENER * at + b] ^ mask[b]);
                }
            }
        }
        let (mut live, mut opened) = (Vec::new(), true);
        for at in 0..count {
            let w = open_one(task, &self.batch.reply, self.attempts[at] as usize, &id, &openers, count, at);
            opened = opened && w.is_ok();
            let picked = match w {
                Ok(w) => pick(&self.batch.offsets, &self.mu, &w),
                Err(_) => None,
            };
            if let Some(pick) = picked {
                live.push(Live { number: self.attempts[at] as usize, pick });
            }
        }
        if !opened {
            return Err(Abort::BadOpening);
        }
        let picked = Picked { id, mu: self.mu, live, batch: self.batch };
        Ok((picked, openers))
    }
}

/// The rounded w of one attempt, from its public part and the listed openers.
fn open_one(
    task: &Task,
    reply: &[u8],
    number: usize,
    id: &Digest,
    openers: &[u8],
    count: usize,
    at: usize,
) -> Result<Vec<u16>, Abort> {
    Prepared::read(task, reply, number)?.open_w(task, id, openers, count, at)
}

/// The key of the gate of the signer at a place: the xor of what each other signer sent it. Signer i sends its values
/// to the others in the order of the signers, with its own place left out.
fn gate_key(replies: &[Vec<u8>], place: usize, hidden: usize) -> [u8; GATE] {
    let mut key = [0; GATE];
    for i in 0..replies.len() {
        if i != place {
            let slot = if place < i { place } else { place - 1 };
            let at = hidden + GATE * slot;
            for b in 0..GATE {
                key[b] ^= replies[i][at + b];
            }
        }
    }
    key
}

/// v is returned, and the signers answer with the lock and z.
pub struct Returned {
    picked: Picked,
}

impl Picked {
    /// Gives up the session. Its attempts stay used, and the rest of the batch stays.
    pub fn abandon(self) -> Batch {
        self.batch
    }

    /// Sums the shares of v and rounds away the guard bits.
    pub fn return_v(self, replies: &[Vec<u8>]) -> Result<(Returned, Vec<u8>), Abort> {
        replies_of(replies, self.batch.task.signers.len(), V_SHARE_BYTES * self.live.len())?;
        let (mut values, mut read) = (Vec::with_capacity(self.live.len()), true);
        for k in 0..self.live.len() {
            let total = sum(replies, V_SHARE_BYTES * k, 1, V_SHARE);
            read = read && total.is_ok();
            if let Ok(total) = total {
                values.push(((total[0] + (1 << (GUARD - 1))) >> GUARD) % P4);
            }
        }
        if !read {
            return Err(Abort::Malformed);
        }
        let mut reply = Vec::with_capacity(V_BYTES * self.live.len());
        for k in 0..values.len() {
            wire::write(&mut reply, &values[k..k + 1], P4);
        }
        Ok((Returned { picked: self }, reply))
    }
}

impl Returned {
    /// Gives up the session. Its attempts stay used, and the rest of the batch stays.
    pub fn abandon(self) -> Batch {
        self.picked.batch
    }

    /// Sums the locks and the hidden shares of z. Where the lock opens, it shows each unlock key, and z follows; where
    /// it stays shut, the sum is uniform. Gives z with the offset, centred, for each attempt that had a pick.
    pub fn responses(&self, replies: &[Vec<u8>]) -> Result<Vec<Vec<i64>>, Abort> {
        let picked = &self.picked;
        let signers = &picked.batch.task.signers;
        let lock_length = lock_bytes(signers.len());
        let each = lock_length + Z_BYTES;
        replies_of(replies, signers.len(), each * picked.live.len())?;
        let (mut out, mut read) = (Vec::with_capacity(picked.live.len()), true);
        for k in 0..picked.live.len() {
            let z = self.response(replies, k, each, lock_length);
            read = read && z.is_ok();
            if let Ok(z) = z {
                out.push(z);
            }
        }
        if read { Ok(out) } else { Err(Abort::Malformed) }
    }

    /// z of attempt number k among those with a pick.
    fn response(
        &self,
        replies: &[Vec<u8>],
        k: usize,
        each: usize,
        lock_length: usize,
    ) -> Result<Vec<i64>, Abort> {
        let (picked, live) = (&self.picked, &self.picked.live[k]);
        let signers = &picked.batch.task.signers;
        let layout = Layout::of(signers.len());
        let lock = sum(replies, each * k, layout.count, lock::MODULUS)?;
        let mut z = sum(replies, each * k + lock_length, LEN_L, Z_SHARE)?;
        for place in 0..signers.len() {
            let mask = z_mask(&picked.id, live.number, signers[place], &layout.read_key(place, &lock));
            for i in 0..LEN_L {
                z[i] = sub_mod(z[i], mask[i], Z_SHARE);
            }
        }
        Ok(centred(&z, &live.pick.shift()))
    }

    /// Gives the batch back with each signature that verifies.
    pub fn finish(self, replies: &[Vec<u8>]) -> Result<(Batch, Vec<Vec<u8>>), Abort> {
        let (responses, picked) = (self.responses(replies)?, self.picked);
        let mut signatures = Vec::new();
        for k in 0..picked.live.len() {
            let pick = &picked.live[k].pick;
            if let Some(signature) =
                signature(picked.batch.key.bytes(), &picked.mu, &pick.c_tilde, &responses[k], &pick.w1)
            {
                signatures.push(signature);
            }
        }
        Ok((picked.batch, signatures))
    }
}

/// z from its share with guard bits: rounded, moved by the offset, and centred modulo q.
fn centred(z: &[u64], offset: &[i64]) -> Vec<i64> {
    let q = Q as i64;
    let mut out = Vec::with_capacity(LEN_L);
    for i in 0..LEN_L {
        let rounded = ((z[i] + (1 << (GUARD - 1))) >> GUARD) as i64;
        out.push((rounded + offset[i] + q / 2).rem_euclid(q) - q / 2);
    }
    out
}
