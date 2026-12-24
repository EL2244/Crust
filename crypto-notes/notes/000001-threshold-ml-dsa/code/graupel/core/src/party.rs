//! A signer. Each step consumes its state, and a failed test drops the batch, except for a refused request.
//!
//! Before the message: start, open_coin, commit_nonces, finish. For each message: open_w, share_statistic, respond.
//! Only start takes fresh bytes. Every later coin follows from them, the party's coin key and what the party has seen.
use crate::Abort;
use crate::arith::add_all;
use crate::commit::{COMMITMENT, OPENER};
use crate::engine::{Engine, NONCE, ciphertext_hash, lock_hash, public_vectors};
use crate::fips::{LEN_K, LEN_L, PublicKey, Q};
use crate::gate::{bounds_pass, refused_cells};
use crate::hash::{self, Digest, Seed, label};
use crate::key::{Held, KeyShare, held};
use crate::lock::{self, Layout, UNLOCK_KEY};
use crate::pads::{GATE, Pads};
use crate::pick::{Offsets, Pick, ROUNDED, autocorrelation, pick, round_w};
use crate::sampler::{self, DITHER_Y, DITHER_Y_PRIME, FLOOD, LOCK_NOISE, round_noisily};
use crate::session::{
    GUARD, Prepared, Task, V_SHARE, Z_SHARE, formatted, key_file_form, read_values, valid_request, z_mask,
};
use crate::sharing::Weighted;
use crate::table::Table;
use crate::wire::{self, piece};
use core::hint::black_box;
use graupel_fhe::ATTEMPTS;
use graupel_fhe::lock::LOCK_KEYS;
use graupel_fhe::opening::Ciphertext;
use zeroize::{Zeroize, Zeroizing};

/// The bytes of the stack that a step overwrites when it ends. They cover the frames of the step and of its calls.
const STACK: usize = 1 << 19;

/// What a signer holds through a batch.
struct Signer {
    task: Task,
    /// The identifier of the key.
    key_id: Digest,
    /// The signer's place in the task's list, and its number.
    place: usize,
    party: u8,
    key: PublicKey,
    table: Digest,
    share: Weighted,
    pads: Pads,
    coin_key: Held<32>,
    fresh: Held<48>,
    /// M' of the key file of the share that started the batch, or no byte if that share has no mark.
    key_file: Vec<u8>,
}

impl Signer {
    /// The coins of one draw, from the batch's fresh bytes and what the signer has seen.
    #[inline(never)]
    fn coins(
        &self,
        purpose: &[u8],
        attempt: usize,
        view: &Digest,
        source: Option<&Digest>,
        length: usize,
    ) -> Zeroizing<Vec<u8>> {
        hash::draw(&self.coin_key[..], self.party, &self.fresh[..], purpose, attempt, view, source, length)
    }

    /// Erases the secrets. What a refusal reads stays.
    fn erase(&mut self) {
        self.share.erase();
        self.pads.erase();
        (**self.coin_key).zeroize();
        (**self.fresh).zeroize();
    }

    /// The table must be the one that the key names: a false table can give the key away.
    fn check_table<E>(&self, table: &Table<E>) -> Result<(), Abort> {
        if table.hash == self.table { Ok(()) } else { Err(Abort::WrongTable) }
    }

    /// A list of entries of one size must show the signer's own entry at its place. The entry may still be secret, as
    /// openers are while their gate is shut, so all bytes are compared and the verdict alone is public.
    fn check_list(&self, list: &[u8], own: &[u8]) -> Result<(), Abort> {
        if list.len() != own.len() * self.task.signers.len() {
            return Err(Abort::Malformed);
        }
        let (listed, mut wrong) = (piece(list, own.len(), self.place), 0u8);
        for k in 0..own.len() {
            wrong |= listed[k] ^ own[k];
        }
        if ct::open(black_box(wrong) == 0) { Ok(()) } else { Err(Abort::OwnEntryChanged) }
    }
}

/// The place of a party in a list, or the length of the list.
fn place_of(signers: &[u8], party: u8) -> usize {
    let mut place = 0;
    while place < signers.len() && signers[place] != party {
        place += 1;
    }
    place
}

/// After the first round: the signer has committed to its piece of the coin.
pub struct CoinCommitted {
    signer: Signer,
    commitment: Digest,
    opener: Zeroizing<Vec<u8>>,
}

/// Round 1 of preprocessing. Tests the task, and commits to an opener. The seed gives all coins of the batch.
pub fn start<E>(
    share: &KeyShare,
    table: &Table<E>,
    task: &[u8],
    seed: &Seed,
) -> Result<(CoinCommitted, Vec<u8>), Abort> {
    ct::wiped!(STACK, {
        let task = Task::decode(&share.group, task)?;
        let place = place_of(&task.signers, share.party);
        if place == task.signers.len() {
            return Err(Abort::BadTask);
        }
        let signer = Signer {
            place,
            party: share.party,
            key_id: share.group.id(),
            key: PublicKey::decode(&share.group.public_key),
            table: share.group.table,
            share: Weighted::new(&table.ring, &share.share, &task.signers, share.party),
            pads: Pads::new(&share.pair_keys, &task.signers, place),
            coin_key: held(&share.coin_key[..]),
            fresh: held(seed),
            key_file: if share.mark { key_file_form(&share.report()) } else { Vec::new() },
            task,
        };
        signer.check_table(table)?;
        let opener = signer.coins(b"coin", 0, &signer.task.id, None, OPENER);
        let commitment = hash::commit_coin(&signer.task.id, signer.party, &opener);
        Ok((CoinCommitted { signer, commitment, opener }, commitment.to_vec()))
    })
}

/// After the second round: the signer has opened its piece of the coin.
pub struct CoinOpened {
    signer: Signer,
    commitments: Vec<u8>,
    opener: Zeroizing<Vec<u8>>,
}

impl CoinCommitted {
    /// Round 2. Opens the commitment, once the list of all commitments holds it.
    pub fn open_coin(self, commitments: &[u8]) -> Result<(CoinOpened, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            self.signer.check_list(commitments, &self.commitment)?;
            let message = self.opener.to_vec();
            Ok((
                CoinOpened { signer: self.signer, commitments: commitments.to_vec(), opener: self.opener },
                message,
            ))
        })
    }
}

/// The signer's secrets of one attempt: its share of y, the opener of its share of w, and the ciphertexts.
struct Own<E: Engine> {
    y: Zeroizing<Vec<u64>>,
    opener: Zeroizing<Vec<u8>>,
    ciphertexts: E::Attempt,
}

/// After the third round: the signer has fixed its share of each w.
pub struct NoncesCommitted<E: Engine> {
    signer: Signer,
    batch: Digest,
    commitments: Vec<u8>,
    own: Vec<Own<E>>,
}

/// A y + y' modulo q.
fn commitment_share(key: &PublicKey, y: &[u64], mut y_prime: Zeroizing<Vec<u64>>) -> Zeroizing<Vec<u64>> {
    add_all(&mut y_prime, &key.times_a(y), Q);
    y_prime
}

/// Adds the rounded w to the values that hide it. Both lie below 2^14, so the sum cannot wrap.
fn add_rounded(hidden: &mut [u64], w: &[u64]) {
    for k in 0..hidden.len() {
        hidden[k] = hidden[k].wrapping_add(round_w(w[k]) as u64) & (ROUNDED - 1);
    }
}

/// The two parts of the third message that follow the batch's identifier.
struct Entries {
    commitments: Vec<u8>,
    hidden: Vec<u8>,
}

impl Signer {
    /// The batch's identifier: the session, and each block's ciphertexts. Each block's noise must keep its bounds.
    fn batch_id<E: Engine>(
        &self,
        engine: &E,
        session: &Digest,
        blocks: &[E::Block],
    ) -> Result<Digest, Abort> {
        let (mut digests, mut pass) = (Vec::with_capacity(blocks.len()), true);
        for j in 0..blocks.len() {
            pass = pass && bounds_pass(&engine.bounds(&blocks[j]));
            digests.push(engine.digest(&blocks[j]));
        }
        if pass { Ok(hash::batch(session, &digests)) } else { Err(Abort::NoiseTooLarge) }
    }

    /// Local conversion of one nonce: Gaussian draws around q times the share of the phase give shares of y and y'.
    /// The share of w = A y + y' is padded, rounded and hidden under the values of a fresh commitment.
    #[inline(never)]
    fn convert<E: Engine>(
        &self,
        batch: &Digest,
        attempt: usize,
        x: &[u128],
        ciphertexts: E::Attempt,
        entries: &mut Entries,
    ) -> Own<E> {
        let y_coins = self.coins(b"y", attempt, batch, None, sampler::BYTES * LEN_L);
        let y = round_noisily(&y_coins, DITHER_Y, &x[..LEN_L], Q);
        let y_prime_coins = self.coins(b"y-prime", attempt, batch, None, sampler::BYTES * LEN_K);
        let y_prime = round_noisily(&y_prime_coins, DITHER_Y_PRIME, &x[LEN_L..], Q);
        let mut w = commitment_share(&self.key, &y, y_prime);
        self.pads.add(label::PAD_W, batch, attempt, None, &mut w, Q);
        let opener = self.coins(b"opener", attempt, batch, None, OPENER);
        let (commitment, mut hidden) = hash::commit_w(batch, attempt, self.party, &opener);
        add_rounded(&mut hidden, &w);
        entries.commitments.extend_from_slice(&commitment);
        wire::write(&mut entries.hidden, &hidden, ROUNDED);
        Own { y, opener, ciphertexts }
    }

    fn convert_block<E: Engine>(
        &self,
        engine: &E,
        batch: &Digest,
        block: &mut E::Block,
        own: &mut Vec<Own<E>>,
        entries: &mut Entries,
    ) {
        let x = engine.nonce_shares(block, self.share.slots(), self.share.first());
        for k in 0..ATTEMPTS {
            let ciphertexts = engine.attempt(block, k);
            let attempt = own.len();
            own.push(self.convert(batch, attempt, &x[NONCE * k..NONCE * (k + 1)], ciphertexts, entries));
        }
    }
}

impl CoinOpened {
    /// Round 3. Forms the coin, evaluates the blocks that it names, and fixes a share of w for each attempt. The
    /// message starts with the batch's identifier, by which requests will name the batch.
    pub fn commit_nonces<E: Engine>(
        self,
        table: &Table<E>,
        openers: &[u8],
    ) -> Result<(NoncesCommitted<E>, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            let signer = self.signer;
            signer.check_table(table)?;
            signer.check_list(openers, &self.opener)?;
            let coin = signer.task.coin(&self.commitments, openers)?;
            let session = hash::session(&signer.task.id, &signer.task.signers, &self.commitments, &coin);
            let mut blocks = Vec::with_capacity(signer.task.blocks);
            for j in 0..signer.task.blocks {
                blocks.push(table.engine.evaluate(&public_vectors(&hash::block_id(&coin, j))));
            }
            let batch = signer.batch_id(&table.engine, &session, &blocks)?;
            let mut own = Vec::with_capacity(ATTEMPTS * blocks.len());
            let mut entries = Entries { commitments: Vec::new(), hidden: Vec::new() };
            for j in 0..blocks.len() {
                signer.convert_block(&table.engine, &batch, &mut blocks[j], &mut own, &mut entries);
            }
            let mut message = batch.to_vec();
            message.extend_from_slice(&entries.commitments);
            message.extend_from_slice(&entries.hidden);
            Ok((NoncesCommitted { signer, batch, commitments: entries.commitments, own }, message))
        })
    }
}

/// A prepared batch. It lives in memory alone: a copy that is used twice gives the key away.
pub struct Batch<E: Engine> {
    signer: Signer,
    offsets: Offsets,
    id: Digest,
    /// The view after preprocessing, from which the view of each signing session starts.
    view: Digest,
    public: Vec<Prepared>,
    own: Vec<Own<E>>,
    /// An attempt is used once a session takes it, and nothing clears the mark.
    used: Vec<bool>,
}

impl<E: Engine> NoncesCommitted<E> {
    /// Takes the last reply of preprocessing: all commitments, and the sums of the hidden shares of w.
    pub fn finish(self, reply: &[u8]) -> Result<Batch<E>, Abort> {
        ct::wiped!(STACK, {
            let (mut public, mut read) = (Vec::with_capacity(self.own.len()), true);
            for i in 0..self.own.len() {
                let prepared = Prepared::read(&self.signer.task, reply, i);
                read = read && prepared.is_ok();
                if let Ok(prepared) = prepared {
                    public.push(prepared);
                }
            }
            if !read {
                return Err(Abort::Malformed);
            }
            let listed = COMMITMENT * self.own.len() * self.signer.task.signers.len();
            self.signer.check_list(&reply[..listed], &self.commitments)?;
            let offsets = Offsets::new(&self.signer.key);
            let view = hash::view_bodies(&self.batch, &self.signer.task.signers, reply);
            let used = vec![false; self.own.len()];
            Ok(Batch { signer: self.signer, offsets, id: self.batch, view, public, own: self.own, used })
        })
    }
}

/// After the first online round: the signer has sent its openers under the gate.
pub struct WOpened<E: Engine> {
    batch: Batch<E>,
    mu: [u8; 64],
    view: Digest,
    openers: Zeroizing<Vec<u8>>,
    attempts: Vec<u8>,
}

/// Each opener under its mask from the signer's key of the gate, and then the value of the gate that the signer owes
/// each other signer. So the openers show only when every other signer has approved the same view.
#[inline(never)]
fn gated(signer: &Signer, view: &Digest, attempts: &[u8], openers: &[u8]) -> Vec<u8> {
    let key = signer.pads.gate_key(view);
    let mut out = Vec::with_capacity(openers.len() + GATE * signer.task.signers.len());
    for k in 0..attempts.len() {
        let mask = Zeroizing::new(hash::view_mask(view, signer.party, &key[..], attempts[k] as usize));
        for b in 0..OPENER {
            out.push(openers[OPENER * k + b] ^ mask[b]);
        }
    }
    for other in 0..signer.task.signers.len() {
        if other != signer.place {
            out.extend_from_slice(&signer.pads.gate(other, view, other));
        }
    }
    out
}

/// What the caller of a party approves before the party opens its shares of w: the key, the signers, and the formatted
/// message M' of FIPS 204 that the session signs. The party refuses unless the key and the signers are its batch's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Approval {
    key: Digest,
    signers: Vec<u8>,
    formatted: Vec<u8>,
}

impl Approval {
    /// A message under a context string of at most 255 bytes: M' = 0 || length of the context || context || message.
    pub fn message(key: &Digest, signers: &[u8], context: &[u8], message: &[u8]) -> Result<Self, Abort> {
        Ok(Self { key: *key, signers: signers.to_vec(), formatted: formatted(context, message)? })
    }

    /// The key file of a share: M' = 255 || Hash(report), on the share's report. The share must be marked:
    /// its committee confirmed storage, or a dealer wrote the mark, which says nothing of storage. A batch
    /// serves this approval only if the share that started it is marked and holds the same report.
    pub fn key_file(share: &KeyShare, signers: &[u8]) -> Result<Self, Abort> {
        if !share.marked() {
            return Err(Abort::NotMarked);
        }
        Ok(Self {
            key: share.group().id(),
            signers: signers.to_vec(),
            formatted: key_file_form(&share.report()),
        })
    }

    /// Whether the approval names this key and these signers.
    pub fn names(&self, key: &Digest, signers: &[u8]) -> bool {
        self.key[..] == key[..] && self.signers[..] == *signers
    }

    /// Whether the approval is of a key file.
    pub fn is_key_file(&self) -> bool {
        !self.formatted.is_empty() && self.formatted[0] == 0xff
    }

    /// The formatted message.
    pub fn formatted(&self) -> &[u8] {
        &self.formatted
    }
}

/// The first online step's result: the session and its message, or the refusal with the batch.
pub type Opened<E> = Result<(WOpened<E>, Vec<u8>), Box<Refused<E>>>;

/// A request that the signer refused. The batch comes back, and no attempt of it was used.
pub struct Refused<E: Engine> {
    /// The batch as it was.
    pub batch: Batch<E>,
    /// Why the request was refused.
    pub abort: Abort,
}

impl<E: Engine> core::fmt::Debug for Refused<E> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{:?}", self.abort)
    }
}

impl<E: Engine> Batch<E> {
    /// Erases the secrets of an attempt that a session took.
    fn wipe(&mut self, i: usize) {
        (*self.own[i].y).zeroize();
        (*self.own[i].opener).zeroize();
    }

    /// Ends a session. With no attempt left the batch erases its fresh bytes, which give each erased value again, and
    /// its copies of the keys and the share.
    fn rest(&mut self) {
        if self.spent() {
            self.signer.erase();
        }
    }

    /// The batch's identifier, by which a request names it. A party keeps at most one batch for each identifier.
    pub fn id(&self) -> &Digest {
        &self.id
    }

    /// Whether each listed attempt is unused.
    fn all_unused(&self, attempts: &[u8]) -> bool {
        let mut unused = true;
        for k in 0..attempts.len() {
            unused = unused && !self.used[attempts[k] as usize];
        }
        unused
    }

    /// Why a request must be refused, before anything is taken.
    fn refusal(&self, request: &[u8], approval: &Approval) -> Option<Abort> {
        if request.len() < 64 || request[..64] != self.id[..] {
            Some(Abort::WrongBatch)
        } else if approval.key != self.signer.key_id || approval.signers != self.signer.task.signers {
            Some(Abort::NotApproved)
        } else if approval.is_key_file() && self.signer.key_file.is_empty() {
            Some(Abort::NotMarked)
        } else if approval.is_key_file() && approval.formatted != self.signer.key_file {
            Some(Abort::NotApproved)
        } else if !valid_request(&request[64..], self.used.len()) {
            Some(Abort::Malformed)
        } else if !self.all_unused(&request[64..]) {
            Some(Abort::AttemptUsed)
        } else {
            None
        }
    }

    /// The identifier of the key that the batch signs under, for the caller's approval.
    pub fn key(&self) -> &Digest {
        &self.signer.key_id
    }

    /// The signers of the batch, their numbers rising, for the caller's approval.
    pub fn signers(&self) -> &[u8] {
        &self.signer.task.signers
    }

    /// Whether no attempt is left. Such a batch holds no secret and refuses each request, so the caller drops it.
    pub fn spent(&self) -> bool {
        let mut spent = true;
        for k in 0..self.used.len() {
            spent = spent && self.used[k];
        }
        spent
    }

    /// Online round 1. The caller passes what it approves (the key, the signers, the context and the message) and
    /// the coordinator's request: the batch's identifier and a list of attempts. The attempts are used from here on,
    /// and their openers go out under a gate on the view. The message counts as signed once this call returns. A
    /// refused request leaves the batch as it was.
    pub fn open_w(mut self, request: &[u8], approval: &Approval) -> Opened<E> {
        ct::wiped!(STACK, {
            if let Some(abort) = self.refusal(request, approval) {
                return Err(Box::new(Refused { batch: self, abort }));
            }
            let listed = &request[64..];
            let mu = self.signer.key.mu(&approval.formatted);
            let mut openers = Zeroizing::new(Vec::with_capacity(OPENER * listed.len()));
            for k in 0..listed.len() {
                let i = listed[k] as usize;
                self.used[i] = true;
                openers.extend_from_slice(&self.own[i].opener);
            }
            let view = hash::opening_view(&self.view, listed, &mu);
            let reply = gated(&self.signer, &view, listed, &openers);
            Ok((WOpened { batch: self, mu, view, openers, attempts: listed.to_vec() }, reply))
        })
    }
}

/// An attempt with its challenge and the encryption of its statistic.
struct Live {
    number: usize,
    pick: Pick,
    statistic: Ciphertext,
    /// The hash of the statistic's ciphertext.
    source: Digest,
}

/// The numbers of the live attempts.
fn numbers(live: &[Live]) -> Vec<u8> {
    let mut out = Vec::with_capacity(live.len());
    for k in 0..live.len() {
        out.push(live[k].number as u8);
    }
    out
}

/// After the second online round: the signer has sent its shares of v.
pub struct StatisticShared<E: Engine> {
    batch: Batch<E>,
    view: Digest,
    live: Vec<Live>,
}

impl Signer {
    /// A flooded and padded share of v. It reads the phase at coefficient 0 alone.
    #[inline(never)]
    fn v_share<E>(&self, table: &Table<E>, view: &Digest, live: &Live, out: &mut Vec<u8>) {
        let phase = table.ring.fractions(&self.share.phase(&table.ring, &live.statistic), 1);
        let coins = self.coins(b"v", live.number, view, Some(&live.source), sampler::BYTES);
        let mut v = round_noisily(&coins, FLOOD, &phase, V_SHARE);
        self.pads.add(label::PAD_V, view, live.number, Some(&live.source), &mut v, V_SHARE);
        wire::write(out, &v, V_SHARE);
    }
}

impl<E: Engine> WOpened<E> {
    /// Wipes the secrets of an attempt that will sign nothing.
    fn wipe(&mut self, at: usize) {
        let i = self.attempts[at] as usize;
        self.batch.wipe(i);
    }

    /// The rounded w of one attempt, if each of its openers opens its commitment.
    fn open_one(&self, openers: &[u8], at: usize) -> Result<Vec<u16>, Abort> {
        let (batch, i) = (&self.batch, self.attempts[at] as usize);
        batch.public[i].open_w(&batch.signer.task, &batch.id, openers, self.attempts.len(), at)
    }

    /// The same for all attempts.
    fn open_all(&self, openers: &[u8]) -> Result<Vec<Vec<u16>>, Abort> {
        let (mut all, mut opened) = (Vec::with_capacity(self.attempts.len()), true);
        for at in 0..self.attempts.len() {
            let w = self.open_one(openers, at);
            opened = opened && w.is_ok();
            if let Ok(w) = w {
                all.push(w);
            }
        }
        if opened { Ok(all) } else { Err(Abort::BadOpening) }
    }

    /// The statistic and its share of v for one attempt with a pick, or None.
    fn attempt(
        &self,
        table: &Table<E>,
        view: &Digest,
        at: usize,
        w: &[u16],
        message: &mut Vec<u8>,
    ) -> Option<Live> {
        let (batch, i) = (&self.batch, self.attempts[at] as usize);
        let pick = pick(&batch.offsets, &self.mu, w)?;
        let statistic = table.engine.statistic(&batch.own[i].ciphertexts, &pick.c, &autocorrelation(&pick.c));
        let source = ciphertext_hash(&table.ring, &statistic);
        let live = Live { number: i, pick, statistic, source };
        batch.signer.v_share(table, view, &live, message);
        Some(live)
    }

    /// Online round 2. Opens each w, and only then picks the challenges and forms the shares of v, so a list that is
    /// refused leaves no share behind. An attempt with no pick ends here.
    pub fn share_statistic(
        mut self,
        table: &Table<E>,
        openers: &[u8],
    ) -> Result<(StatisticShared<E>, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            self.batch.signer.check_table(table)?;
            self.batch.signer.check_list(openers, &self.openers)?;
            let opened = self.open_all(openers)?;
            let view =
                hash::view_openers(&self.view, &self.attempts, &self.batch.signer.task.signers, openers);
            let (mut live, mut message) = (Vec::new(), Vec::new());
            for at in 0..self.attempts.len() {
                match self.attempt(table, &view, at, &opened[at], &mut message) {
                    Some(attempt) => live.push(attempt),
                    None => self.wipe(at),
                }
            }
            Ok((StatisticShared { batch: self.batch, view, live }, message))
        })
    }

    /// Gives up the session. Its attempts stay used and are wiped. The batch stays, erased if no attempt is left.
    pub fn abandon(mut self) -> Batch<E> {
        ct::wiped!(STACK, {
            for at in 0..self.attempts.len() {
                self.wipe(at);
            }
            self.batch.rest();
            self.batch
        })
    }
}

/// 2^8 y, added to the flooded share of 2^8 c s1.
fn add_nonce(z: &mut [u64], y: &[u64]) {
    let mut raised = Zeroizing::new(Vec::with_capacity(y.len()));
    for k in 0..y.len() {
        raised.push(y[k] << GUARD);
    }
    add_all(z, &raised, Z_SHARE);
}

impl<E: Engine> Batch<E> {
    /// The five products of the lock for one attempt at the returned v'. They are public.
    fn lock_products(&self, table: &Table<E>, live: &Live, v: u64) -> [Ciphertext; LOCK_KEYS] {
        let delta = lock::difference(&table.ring, &live.statistic, v);
        let reject = table.engine.reject_bit(&self.own[live.number].ciphertexts, &refused_cells(v));
        table.engine.lock_products(&delta, &reject, self.signer.share.first())
    }

    /// The share of the lock, with the unlock key in the signer's own coordinates. Its pad and draws read LockHash.
    #[inline(never)]
    fn lock_share(
        &self,
        table: &Table<E>,
        view: &Digest,
        live: &Live,
        v: u64,
        products: &[Ciphertext; LOCK_KEYS],
        source: &Digest,
        unlock_key: &[u8],
        out: &mut Vec<u8>,
    ) {
        let (signer, ring) = (&self.signer, &table.ring);
        let layout = Layout::of(signer.task.signers.len());
        let context = lock::Context { batch: self.id, attempt: live.number, c_tilde: live.pick.c_tilde, v };
        let lambda = lock::share(ring, &signer.share, products, &context, layout.count);
        let coins = signer.coins(b"lock", live.number, view, Some(source), sampler::BYTES * layout.count);
        let mut x = round_noisily(&coins, LOCK_NOISE, &lambda, lock::MODULUS);
        layout.add_key(signer.place, unlock_key, &mut x);
        signer.pads.add(label::PAD_LOCK, view, live.number, Some(source), &mut x, lock::MODULUS);
        wire::write(out, &x, lock::MODULUS);
    }

    /// The share of z = y + c s1, under the values of the unlock key.
    #[inline(never)]
    fn z_share(&self, table: &Table<E>, view: &Digest, live: &Live, unlock_key: &[u8], out: &mut Vec<u8>) {
        let (signer, ring) = (&self.signer, &table.ring);
        let product = ring.times_x(&live.pick.c, &table.signing_row);
        let phase = ring.fractions(&signer.share.phase(ring, &product), LEN_L);
        let source = ciphertext_hash(ring, &product);
        let coins = signer.coins(b"z", live.number, view, Some(&source), sampler::BYTES * LEN_L);
        let mut z = round_noisily(&coins, FLOOD, &phase, Z_SHARE);
        add_nonce(&mut z, &self.own[live.number].y);
        signer.pads.add(label::PAD_Z, view, live.number, Some(&source), &mut z, Z_SHARE);
        add_all(&mut z, &z_mask(&self.id, live.number, signer.party, unlock_key), Z_SHARE);
        wire::write(out, &z, Z_SHARE);
    }
}

impl<E: Engine> StatisticShared<E> {
    /// Online round 3. For each attempt, sends the share of the lock and the hidden share of z. Each attempt has an
    /// unlock key of its own, since the lock of a passed attempt shows it. The nonce's share is then erased. A signer
    /// tests the range of each returned value alone: a false one shuts the lock. A spent batch comes back erased.
    pub fn respond(mut self, table: &Table<E>, reply: &[u8]) -> Result<(Batch<E>, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            self.batch.signer.check_table(table)?;
            let returned = read_values(reply, self.live.len())?;
            let (view, mut message) =
                (hash::view_values(&self.view, &numbers(&self.live), reply), Vec::new());
            for k in 0..self.live.len() {
                let live = &self.live[k];
                let products = self.batch.lock_products(table, live, returned[k]);
                let source = lock_hash(&table.ring, &live.source, &products);
                let unlock_key =
                    self.batch.signer.coins(b"unlock", live.number, &view, Some(&source), UNLOCK_KEY);
                self.batch.lock_share(
                    table,
                    &view,
                    live,
                    returned[k],
                    &products,
                    &source,
                    &unlock_key,
                    &mut message,
                );
                self.batch.z_share(table, &view, live, &unlock_key, &mut message);
            }
            for k in 0..self.live.len() {
                let number = self.live[k].number;
                self.batch.wipe(number);
            }
            self.batch.rest();
            Ok((self.batch, message))
        })
    }

    /// Gives up the session. Its attempts stay used and are wiped. The batch stays, erased if no attempt is left.
    pub fn abandon(mut self) -> Batch<E> {
        ct::wiped!(STACK, {
            for k in 0..self.live.len() {
                let number = self.live[k].number;
                self.batch.wipe(number);
            }
            self.batch.rest();
            self.batch
        })
    }
}
