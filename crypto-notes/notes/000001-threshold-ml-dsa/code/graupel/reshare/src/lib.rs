//! Resharing: a committee of old parties moves its key to a new committee, with a new threshold. The public key and
//! the table stay. Only the opening key is shared, so only its shares move.
//!
//! Each old signer deals its Lagrange-weighted share, with 40 blinds, as the value at 0 of a random polynomial of
//! degree below the new threshold T''. The values at the T'' - 1 lowest new parties come from streams of pair keys,
//! which fixes the polynomial, and each other new party gets its value under a one-time pad. A new party sums its
//! values into its share. The new parties then test their shares on the table's three encryptions of zero: under
//! weights that no dealer could know, each publishes 40 weighted sums of its share of the three phases, each under its
//! blind. The lists must lie on one polynomial of degree below T'', whose value at 0 is small, since true shares give
//! weighted sums of three small errors there. The blinds hide those sums.
//!
//! Pair keys that involve a new party come from ML-KEM-1024 in both directions, under the encapsulation key that each
//! party drew for its committee, so that both ends contribute a secret. Old parties keep their pair keys among
//! themselves. A key serves one place of one committee, since its seed and the seed of a dealer together give their
//! pair key from recorded traffic, and so all that this dealer dealt to that place.
//!
//! Rounds: (1) nonces and capsules; (2) tags on the run, which each old signer tests before it deals; (3) the old
//! signers' values, each signer's with a tag to each new party that says that it deals, after which they are done;
//! (4) each new party tests these tags, sums its values and sends fresh bytes, which name the weights; (5) tags on the
//! weights among the new parties; (6) the lists, which each new party tests; (7) tags on the new handle, which holds
//! the lists, among the new parties. A new party stores its share before it sends these tags, keeps it whatever comes
//! back, and marks it once all tags hold.
#![forbid(unsafe_code)]

mod arith;
mod dealt;
mod ext;
pub mod hash;

use crate::arith::residue;
use graupel::hash::{Digest, Lasting, Seed};
use graupel::key::{GroupKey, Held, KeyShare, held, zero};
use graupel::mark::NAME;
use graupel::pads::PAIR_KEY;
use graupel::sampler::weighted;
use graupel::sharing::{self, lagrange};
use graupel::table::{Table, ZERO_ROWS};
use graupel::wire::piece;
use graupel::{Abort, MAX_PARTIES};
use graupel_fhe::opening::{Ciphertext, DEGREE, LIMBS, PRIMES, Ring, Words};
use zeroize::Zeroizing;

/// The bytes of the stack that a step overwrites when it ends. They cover the calls that work on secrets, which are
/// not inlined for this reason.
const STACK: usize = 1 << 17;
/// The values of a dealt point: a share, and a blind for each value of a list.
const BLINDS: usize = 40;
const POINT: usize = DEGREE + BLINDS;
/// The weights of one value of a list: one for each coefficient of each phase of a zero row.
const WEIGHTS: usize = ZERO_ROWS * DEGREE;
/// A value of a list at 0 must be of size below 2^85.
const CAP: u128 = 1 << 85;
/// The blinds sum 27 weighted draws, of deviation about 2^74 and size below 2^79.
const BLIND_DRAWS: usize = 27;
const BLIND_LAST: i128 = 542 << 61;
/// The bytes of a nonce, a tag, and what a new party sends toward the weights.
const NONCE: usize = 64;
const TAG: usize = 32;
const FRESH: usize = 64;
/// ML-KEM-1024's encapsulation keys and ciphertexts.
const KEM_KEY: usize = 1_568;
const CAPSULE: usize = 1_568;
/// A new party takes the number 128 + i in the run, so that no number names two parties.
const NEW: usize = 128;

/// A committee: its threshold, its place in the order of committees of the key, and each party's ML-KEM-1024
/// encapsulation key. A key file names the order, and hosts erase the shares of lower orders on it.
#[derive(Clone, PartialEq, Eq)]
pub struct Committee {
    /// The threshold.
    pub threshold: u8,
    /// The committee's place in the order of committees, from 0 for the first.
    pub order: u64,
    /// The encapsulation key of party i at place i - 1.
    pub keys: Vec<Vec<u8>>,
}

impl Committee {
    /// The hash by which a task names the committee.
    pub fn hash(&self) -> Digest {
        hash::committee(self.threshold, self.order, &self.keys)
    }

    /// Whether 2 <= T <= N <= 128 and each key passes the checks of FIPS 203 and is not blank.
    fn valid(&self) -> bool {
        let (t, n) = (self.threshold as usize, self.keys.len());
        let mut valid = 2 <= t && t <= n && n <= MAX_PARTIES;
        for k in 0..n {
            valid = valid && self.keys[k].len() == KEM_KEY && ext::valid_key(&self.keys[k]);
        }
        valid
    }
}

/// The encapsulation key of the seed that a party drew for one committee.
pub fn kem_public_key(seed: &[u8; 64]) -> Vec<u8> {
    ct::wiped!(STACK, {
        let key = ext::public_key(seed);
        ct::open_slice(&key);
        key
    })
}

/// The request to reshare: the key, the old committee, the new committee and the old signers.
struct Task {
    id: Digest,
    old: Committee,
    new: Committee,
    signers: Vec<u8>,
}

/// Whether the numbers rise strictly and lie in 1..=most.
fn rising(numbers: &[u8], most: usize) -> bool {
    let (mut rises, mut floor) = (true, 1);
    for k in 0..numbers.len() {
        rises = rises && floor <= numbers[k] as usize && numbers[k] as usize <= most;
        floor = numbers[k] as usize + 1;
    }
    rises
}

/// Whether a key stands among the first count keys of a list.
fn listed(key: &[u8], keys: &[Vec<u8>], count: usize) -> bool {
    let mut found = false;
    for k in 0..count {
        found = found || keys[k][..] == *key;
    }
    found
}

/// Whether no key stands twice in the two committees together.
fn keys_apart(old: &Committee, new: &Committee) -> bool {
    let mut apart = true;
    for k in 0..old.keys.len() {
        apart = apart && !listed(&old.keys[k], &old.keys, k);
    }
    for k in 0..new.keys.len() {
        apart =
            apart && !listed(&new.keys[k], &new.keys, k) && !listed(&new.keys[k], &old.keys, old.keys.len());
    }
    apart
}

/// Whether one of these names of records (graupel::mark::name) has this hash of a committee and this number. Each run
/// gives a new group key and so a new name, and only these two fields show that a place already holds a share.
pub fn place_taken(standing: &[[u8; NAME]], committee: &Digest, party: u8) -> bool {
    let mut taken = false;
    for k in 0..standing.len() {
        taken = taken || (standing[k][64..128] == committee[..] && standing[k][128] == party);
    }
    taken
}

/// The bytes of a request: the key's identifier, both committees' hashes, and the old signers.
pub fn request(group: &GroupKey, old: &Committee, new: &Committee, signers: &[u8]) -> Vec<u8> {
    let mut out = group.id().to_vec();
    out.extend_from_slice(&old.hash());
    out.extend_from_slice(&new.hash());
    out.extend_from_slice(signers);
    out
}

impl Task {
    /// Accepts a request on this key and these committees, with at least T old signers of the old committee.
    fn decode(group: &GroupKey, old: &Committee, new: &Committee, bytes: &[u8]) -> Result<Self, Abort> {
        if bytes.len() < 192 + group.threshold as usize || bytes[..64] != group.id()[..] {
            return Err(Abort::BadTask);
        }
        if bytes[64..128] != old.hash()[..]
            || bytes[128..192] != new.hash()[..]
            || !old.valid()
            || !new.valid()
        {
            return Err(Abort::BadTask);
        }
        let signers = &bytes[192..];
        if old.threshold != group.threshold || old.keys.len() != group.parties as usize {
            return Err(Abort::BadTask);
        }
        if !rising(signers, group.parties as usize) || new.order <= old.order || !keys_apart(old, new) {
            return Err(Abort::BadTask);
        }
        let id = hash::reshare_task(bytes);
        Ok(Self { id, old: old.clone(), new: new.clone(), signers: signers.to_vec() })
    }

    /// The run's numbers of all participants: old signers, then new parties.
    fn numbers(&self) -> Vec<usize> {
        let mut numbers = Vec::with_capacity(self.signers.len() + self.new.keys.len());
        for k in 0..self.signers.len() {
            numbers.push(self.signers[k] as usize);
        }
        for i in 0..self.new.keys.len() {
            numbers.push(NEW + i + 1);
        }
        numbers
    }

    /// The encapsulation key of the participant at a place.
    fn kem_key(&self, place: usize) -> &[u8] {
        let old = self.signers.len();
        if place < old {
            &self.old.keys[self.signers[place] as usize - 1]
        } else {
            &self.new.keys[place - old]
        }
    }

    /// The places with which the participant at this place makes a key by ML-KEM: an old signer with each new party,
    /// and a new party with everyone else.
    fn keyed(&self, place: usize) -> Vec<usize> {
        let (old, all) = (self.signers.len(), self.signers.len() + self.new.keys.len());
        let mut out = Vec::new();
        for other in 0..all {
            if other != place && (place >= old || other >= old) {
                out.push(other);
            }
        }
        out
    }
}

/// The key of a pair from both ML-KEM secrets: the secret of the capsule that a sent to b, and that of b to a. The
/// capsules are named with the lower number's first.
fn kem_pair_key(
    a: usize,
    b: usize,
    task: &Digest,
    from_a: &[u8],
    from_b: &[u8],
    secret_ab: &[u8],
    secret_ba: &[u8],
) -> Zeroizing<[u8; PAIR_KEY]> {
    let (low, high) = if a < b { (from_a, from_b) } else { (from_b, from_a) };
    let first = Zeroizing::new(hash::pair_key_part(secret_ab, a, b, task, low, high));
    let second = Zeroizing::new(hash::pair_key_part(secret_ba, b, a, task, low, high));
    let mut key = Zeroizing::new([0; PAIR_KEY]);
    for k in 0..PAIR_KEY {
        key[k] = first[k] ^ second[k];
    }
    key
}

/// What a participant holds through a run.
struct Run {
    task: Task,
    place: usize,
    numbers: Vec<usize>,
    /// The key of the run's coins: the coin key of an old signer, or the secret of a new party.
    lasting: Zeroizing<Vec<u8>>,
    fresh: Held<48>,
    /// A key for each place, with zero bytes where the participant has none.
    keys: Zeroizing<Vec<u8>>,
    id: Digest,
}

impl Run {
    /// This many bytes of the coins of one draw.
    #[inline(never)]
    fn coins(&self, purpose: &[u8], n: usize, view: &Digest, length: usize) -> Zeroizing<Vec<u8>> {
        hash::reshare_draw(
            &self.lasting[..],
            self.numbers[self.place],
            &self.fresh[..],
            purpose,
            n,
            view,
            length,
        )
    }

    /// Coins that the participant has sent, and that are public.
    fn sent_coins(&self, purpose: &[u8], view: &Digest, length: usize) -> Zeroizing<Vec<u8>> {
        let coins = self.coins(purpose, 0, view, length);
        ct::open_slice(&coins);
        coins
    }

    fn key(&self, other: usize) -> &[u8] {
        &self.keys[PAIR_KEY * other..PAIR_KEY * (other + 1)]
    }

    /// The numbers of this participant and another, the lower first.
    fn pair(&self, other: usize) -> (usize, usize) {
        let (a, b) = (self.numbers[self.place], self.numbers[other]);
        if a < b { (a, b) } else { (b, a) }
    }

    /// The tag on a view from the participant at place from, in its pair with the participant at another place.
    #[inline(never)]
    fn tag_between(&self, other: usize, name: &[u8], view: &Digest, from: usize) -> [u8; TAG] {
        let (low, high) = self.pair(other);
        hash::echo(self.key(other), &self.id, low, high, name, self.numbers[from], view)
    }

    /// The tag on a view that this participant sends to the participant at another place.
    fn tag(&self, other: usize, name: &[u8], view: &Digest) -> [u8; TAG] {
        self.tag_between(other, name, view, self.place)
    }

    /// The tag that the participant at another place owes this one.
    fn tag_from(&self, other: usize, name: &[u8], view: &Digest) -> [u8; TAG] {
        self.tag_between(other, name, view, other)
    }

    /// The values modulo Q of a stream between an old signer and a new party: the point, or the pad on it.
    #[inline(never)]
    fn point_stream(&self, other: usize, name: &[u8]) -> Words {
        let (low, high) = self.pair(other);
        let mut out = Zeroizing::new(Vec::with_capacity(LIMBS * POINT));
        for i in 0..LIMBS {
            let values = hash::reshare_point(self.key(other), &self.id, low, high, name, i, POINT, PRIMES[i]);
            for k in 0..POINT {
                out.push(values[k] as u32);
            }
        }
        out
    }

    /// Adds the value that the old signer at place j sent under its pad, if the bytes are in range.
    fn add_padded(&self, ring: &Ring, point: &mut [u32], j: usize, bytes: &[u8]) -> bool {
        match sharing::read(bytes, POINT) {
            Ok(value) => {
                ring.add(point, &value);
                ring.subtract(point, &self.point_stream(j, b"pad"));
                true
            }
            Err(_) => false,
        }
    }

    /// The first message: a nonce, and a capsule to each keyed place, rising. Gives the capsules and their secrets.
    #[inline(never)]
    fn greet(&self) -> (Vec<u8>, Vec<u8>, Zeroizing<Vec<u8>>) {
        let mut message = self.coins(b"nonce", 0, &self.task.id, NONCE).to_vec();
        let keyed = self.task.keyed(self.place);
        let (mut capsules, mut secrets) = (Vec::new(), Zeroizing::new(Vec::with_capacity(32 * keyed.len())));
        for k in 0..keyed.len() {
            let mut randomness = Zeroizing::new([0u8; 32]);
            randomness.copy_from_slice(&self.coins(b"capsule", self.numbers[keyed[k]], &self.task.id, 32));
            let (capsule, secret) = ext::encapsulate(self.task.kem_key(keyed[k]), &randomness)
                .expect("keys that passed the checks");
            capsules.extend_from_slice(&capsule);
            secrets.extend_from_slice(&secret[..]);
        }
        message.extend_from_slice(&capsules);
        (message, capsules, secrets)
    }

    /// Takes the reply to the first round: the nonces of all, then the capsules to this participant from each keyed
    /// place, rising. Forms the run's identifier and the pair keys.
    #[inline(never)]
    fn keying(&mut self, host: &[u8; 64], reply: &[u8], sent: &[u8], secrets: &[u8]) -> Result<(), Abort> {
        let (all, keyed) = (self.numbers.len(), self.task.keyed(self.place));
        if reply.len() != NONCE * all + CAPSULE * keyed.len() {
            return Err(Abort::Malformed);
        }
        let nonces = &reply[..NONCE * all];
        if *piece(nonces, NONCE, self.place) != self.sent_coins(b"nonce", &self.task.id, NONCE)[..] {
            return Err(Abort::OwnEntryChanged);
        }
        self.id = hash::reshare_id(&self.task.id, &self.task.signers, nonces);
        let (capsules, mut opened) = (&reply[NONCE * all..], true);
        for k in 0..keyed.len() {
            let (to, from) = (piece(sent, CAPSULE, k), piece(capsules, CAPSULE, k));
            opened = opened && self.link(host, keyed[k], to, from, piece(secrets, 32, k));
        }
        if opened { Ok(()) } else { Err(Abort::Malformed) }
    }

    /// Forms the key with the participant at another place from the capsules to and from it.
    fn link(&mut self, host: &[u8; 64], other: usize, to: &[u8], from: &[u8], secret: &[u8]) -> bool {
        match ext::decapsulate(host, from) {
            Some(theirs) => {
                let (a, b) = (self.numbers[self.place], self.numbers[other]);
                let key = kem_pair_key(a, b, &self.task.id, to, from, secret, &theirs[..]);
                self.keys[PAIR_KEY * other..PAIR_KEY * (other + 1)].copy_from_slice(&key[..]);
                true
            }
            None => false,
        }
    }

    /// Tags on the run to each old signer but this participant.
    fn joined_tags(&self) -> Vec<u8> {
        let mut out = Vec::new();
        for other in 0..self.task.signers.len() {
            if other != self.place {
                out.extend_from_slice(&self.tag(other, b"joined", &self.id));
            }
        }
        out
    }

    /// The tags by which an old signer tells each new party that it deals in this run.
    fn dealt_tags(&self) -> Vec<u8> {
        let mut out = Vec::new();
        for other in self.task.signers.len()..self.numbers.len() {
            out.extend_from_slice(&self.tag(other, b"dealt", &self.id));
        }
        out
    }
}

/// A new run at the participant at this place. An old signer passes the pair keys of its share, and keeps those with
/// the other old signers. A new party passes none.
fn new_run(task: Task, place: usize, lasting: &[u8], fresh: &Seed, old_keys: &[u8]) -> Run {
    let numbers = task.numbers();
    let mut keys = Zeroizing::new(vec![0; PAIR_KEY * numbers.len()]);
    let kept = if old_keys.is_empty() { 0 } else { task.signers.len() };
    for k in 0..kept {
        let at = PAIR_KEY * (task.signers[k] as usize - 1);
        keys[PAIR_KEY * k..PAIR_KEY * (k + 1)].copy_from_slice(&old_keys[at..at + PAIR_KEY]);
    }
    Run {
        task,
        place,
        numbers,
        lasting: Zeroizing::new(lasting.to_vec()),
        fresh: held(fresh),
        keys,
        id: [0; 64],
    }
}

/// An old signer after its first message.
pub struct OldGreeted {
    run: Run,
    host: Held<64>,
    share: Words,
    sent: Vec<u8>,
    secrets: Zeroizing<Vec<u8>>,
}

/// Round 1 at an old signer. host is the seed of its ML-KEM key for the old committee, and seed is fresh. The signer
/// deals to the new committee that the caller passes, so it comes over an authentic channel and the caller approves it.
pub fn start_old(
    share: &KeyShare,
    host: &[u8; 64],
    old: &Committee,
    new: &Committee,
    task: &[u8],
    seed: &Seed,
) -> Result<(OldGreeted, Vec<u8>), Abort> {
    ct::wiped!(STACK, {
        let task = Task::decode(share.group(), old, new, task)?;
        if old.hash() != *share.committee() || old.order != share.order() {
            return Err(Abort::BadTask);
        }
        let mut place = 0;
        while place < task.signers.len() && task.signers[place] != share.party() {
            place += 1;
        }
        if place == task.signers.len() || kem_public_key(host) != old.keys[share.party() as usize - 1] {
            return Err(Abort::BadTask);
        }
        let run = new_run(task, place, &share.coin_key()[..], seed, share.pair_keys());
        let (message, sent, secrets) = run.greet();
        let state = OldGreeted {
            run,
            host: held(host),
            share: Zeroizing::new(share.share().to_vec()),
            sent,
            secrets,
        };
        Ok((state, message))
    })
}

/// An old signer that waits for the tags of all others.
pub struct OldJoined {
    run: Run,
    share: Words,
}

impl OldGreeted {
    /// Round 2. Forms the pair keys, and sends its tags on the run.
    pub fn join(mut self, reply: &[u8]) -> Result<(OldJoined, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            self.run.keying(&self.host, reply, &self.sent, &self.secrets)?;
            let tags = self.run.joined_tags();
            Ok((OldJoined { run: self.run, share: self.share }, tags))
        })
    }
}

/// Whether the tags from each other participant, in the order of places, are those due on the view.
fn tags_hold(run: &Run, reply: &[u8], name: &[u8], view: &Digest, senders: usize) -> Result<(), Abort> {
    if reply.len() != TAG * (senders - 1) {
        return Err(Abort::Malformed);
    }
    let (mut wrong, mut at) = (0u8, 0);
    for other in 0..senders {
        if other != run.place {
            let due = run.tag_from(other, name, view);
            for b in 0..TAG {
                wrong |= due[b] ^ reply[TAG * at + b];
            }
            at += 1;
        }
    }
    if ct::open(core::hint::black_box(wrong) == 0) { Ok(()) } else { Err(Abort::BadTag) }
}

/// The blinds, as residues. They take no Lagrange weight, so that their sum stays small.
fn blinds(run: &Run) -> Words {
    let bytes = run.coins(b"blinds", 0, &run.id, 16 * BLIND_DRAWS * BLINDS);
    let mut out = Zeroizing::new(vec![0u32; LIMBS * BLINDS]);
    for k in 0..BLINDS {
        let blind = weighted(&bytes[16 * BLIND_DRAWS * k..], BLIND_DRAWS, BLIND_LAST);
        for i in 0..LIMBS {
            out[i * BLINDS + k] = residue(blind, PRIMES[i]);
        }
    }
    out
}

/// Two vectors modulo Q in a row, limb by limb.
fn in_a_row(first: &[u32], second: &[u32]) -> Words {
    let (m, n) = (first.len() / LIMBS, second.len() / LIMBS);
    let mut out = Zeroizing::new(Vec::with_capacity(LIMBS * (m + n)));
    for i in 0..LIMBS {
        out.extend_from_slice(&first[i * m..(i + 1) * m]);
        out.extend_from_slice(&second[i * n..(i + 1) * n]);
    }
    out
}

/// The value at x of the polynomial through these values at the points 0, 1 and so on.
fn value_at(ring: &Ring, values: &[Words], x: u8) -> Words {
    let mut points = Vec::with_capacity(values.len());
    for k in 0..values.len() {
        points.push(k as u8);
    }
    let mut weights = Vec::with_capacity(values.len());
    for k in 0..values.len() {
        weights.push(lagrange(&points, x, k as u8));
    }
    ring.combine(values, &weights)
}

impl OldJoined {
    /// Round 3. Once every other participant has tagged the same run, deals the weighted share with the blinds. Gives
    /// a tag for each new party, and then the values of the new parties from T'' on, each under its pad. The old signer
    /// is then done.
    pub fn deal(self, ring: &Ring, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let run = &self.run;
            tags_hold(run, reply, b"joined", &run.id, run.numbers.len())?;
            let (old, t, n) =
                (run.task.signers.len(), run.task.new.threshold as usize, run.task.new.keys.len());
            let mut weighted = Zeroizing::new(self.share.to_vec());
            ring.scale(&mut weighted, &lagrange(&run.task.signers, 0, run.task.signers[run.place]));
            let mut values = vec![in_a_row(&weighted, &blinds(run))];
            for i in 1..t {
                values.push(run.point_stream(old + i - 1, b"point"));
            }
            let mut message = Vec::with_capacity(TAG * n + (n - t + 1) * sharing::length(POINT));
            message.extend_from_slice(&run.dealt_tags());
            for i in t..n + 1 {
                let mut value = value_at(ring, &values, i as u8);
                ring.add(&mut value, &run.point_stream(old + i - 1, b"pad"));
                message.extend_from_slice(&sharing::write(&value));
            }
            Ok(message)
        })
    }
}

/// A new party after its first message.
pub struct NewGreeted {
    run: Run,
    host: Held<64>,
    group: GroupKey,
    sent: Vec<u8>,
    secrets: Zeroizing<Vec<u8>>,
}

/// Round 1 at new party number index, from 1. host is the seed of its ML-KEM key for this one committee, which the new
/// committee lists. lasting is a secret that it draws for this committee too, apart from that seed: the coins of the
/// run and the coin key of its share follow from it. seed is fresh. group is the public part of the key that moves, and
/// table must be the one that it names. Both committees come over an authentic channel, and the caller approves them.
/// standing holds the name of each record that stands at the host, damaged or whole, and the call refuses if one of
/// them is for this committee and number. The names do not show an ML-KEM key that a second committee lists again.
pub fn start_new<E>(
    host: &[u8; 64],
    lasting: &Lasting,
    index: u8,
    standing: &[[u8; NAME]],
    group: &GroupKey,
    table: &Table<E>,
    old: &Committee,
    new: &Committee,
    task: &[u8],
    seed: &Seed,
) -> Result<(NewGreeted, Vec<u8>), Abort> {
    ct::wiped!(STACK, {
        if *table.hash() != group.table {
            return Err(Abort::WrongTable);
        }
        let task = Task::decode(group, old, new, task)?;
        if index < 1
            || index as usize > new.keys.len()
            || kem_public_key(host) != new.keys[index as usize - 1]
        {
            return Err(Abort::BadTask);
        }
        if place_taken(standing, &new.hash(), index) {
            return Err(Abort::BadTask);
        }
        let place = task.signers.len() + index as usize - 1;
        let run = new_run(task, place, &lasting[..], seed, &[]);
        let (message, sent, secrets) = run.greet();
        Ok((NewGreeted { run, host: held(host), group: group.clone(), sent, secrets }, message))
    })
}

/// A new party that waits for the values of the old signers.
pub struct NewJoined {
    run: Run,
    group: GroupKey,
}

impl NewGreeted {
    /// Round 2. Forms the pair keys, and sends its tags on the run to the old signers.
    pub fn join(mut self, reply: &[u8]) -> Result<(NewJoined, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            self.run.keying(&self.host, reply, &self.sent, &self.secrets)?;
            let tags = self.run.joined_tags();
            Ok((NewJoined { run: self.run, group: self.group }, tags))
        })
    }
}

/// A new party whose share is summed, which waits for the bytes that name the weights.
pub struct NewAdded {
    run: Run,
    group: GroupKey,
    point: Words,
}

/// Whether the reply to a new party begins with the tag that each old signer sends when it deals.
fn dealt_hold(run: &Run, reply: &[u8]) -> Result<(), Abort> {
    let mut wrong = 0u8;
    for j in 0..run.task.signers.len() {
        let due = run.tag_from(j, b"dealt", &run.id);
        for b in 0..TAG {
            wrong |= due[b] ^ reply[TAG * j + b];
        }
    }
    if ct::open(core::hint::black_box(wrong) == 0) { Ok(()) } else { Err(Abort::BadTag) }
}

impl NewJoined {
    /// Round 4. Tests first that each old signer has dealt, so that no share is formed, stored or used ahead of its
    /// dealing. Then sums the values: from streams for the T'' - 1 lowest new parties, and under pads for the others,
    /// whose reply lists each old signer's value in turn after the tags. Then sends fresh bytes.
    pub fn add(self, ring: &Ring, reply: &[u8]) -> Result<(NewAdded, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            let run = &self.run;
            let (old, index) = (run.task.signers.len(), run.place - run.task.signers.len() + 1);
            let far = index >= run.task.new.threshold as usize;
            if reply.len() != TAG * old + if far { old * sharing::length(POINT) } else { 0 } {
                return Err(Abort::Malformed);
            }
            dealt_hold(run, reply)?;
            let values = &reply[TAG * old..];
            let (mut point, mut read) = (Zeroizing::new(vec![0u32; LIMBS * POINT]), true);
            for j in 0..old {
                if far {
                    read =
                        read && run.add_padded(ring, &mut point, j, piece(values, sharing::length(POINT), j));
                } else {
                    ring.add(&mut point, &run.point_stream(j, b"point"));
                }
            }
            if !read {
                return Err(Abort::Malformed);
            }
            let fresh = run.coins(b"weights", 0, &run.id, FRESH).to_vec();
            Ok((NewAdded { run: self.run, group: self.group, point }, fresh))
        })
    }
}

/// A new party that holds the weights, and waits for the tags on them.
pub struct NewWeighed {
    run: Run,
    group: GroupKey,
    point: Words,
    view: Digest,
    weights: Vec<i8>,
}

/// The 40 vectors of weights, each of 46,080 values on [-128, 128), from the oracle on the run and the list of the new
/// parties' fresh bytes.
fn weights_of(id: &Digest, fresh: &[u8]) -> Vec<i8> {
    let bytes = hash::reshare_weights(id, fresh, BLINDS * WEIGHTS);
    let mut out = Vec::with_capacity(bytes.len());
    for k in 0..bytes.len() {
        out.push((bytes[k] as i16 - 128) as i8);
    }
    out
}

impl NewAdded {
    /// Round 5. The fresh bytes of all new parties name the weights. Sends tags on them to each other new party.
    pub fn weigh(self, reply: &[u8]) -> Result<(NewWeighed, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            let run = &self.run;
            let (old, n) = (run.task.signers.len(), run.task.new.keys.len());
            if reply.len() != FRESH * n {
                return Err(Abort::Malformed);
            }
            if *piece(reply, FRESH, run.place - old) != run.sent_coins(b"weights", &run.id, FRESH)[..] {
                return Err(Abort::OwnEntryChanged);
            }
            let view = hash::reshare_view(&run.id, reply);
            let mut tags = Vec::new();
            for other in old..old + n {
                if other != run.place {
                    tags.extend_from_slice(&run.tag(other, b"weights", &view));
                }
            }
            Ok((
                NewWeighed {
                    weights: weights_of(&run.id, reply),
                    run: self.run,
                    group: self.group,
                    point: self.point,
                    view,
                },
                tags,
            ))
        })
    }
}

/// A new party whose list has left, which waits for all lists.
pub struct NewListed {
    run: Run,
    group: GroupKey,
    share: Words,
    view: Digest,
    list: Vec<u8>,
}

/// The inner product of one vector of weights with one limb of the three phases.
fn inner(weights: &[i8], check: usize, phases: &[Words], limb: usize) -> i64 {
    let mut sum = 0i64;
    for row in 0..ZERO_ROWS {
        let (rho, x) = (
            &weights[(check * ZERO_ROWS + row) * DEGREE..][..DEGREE],
            &phases[row][limb * DEGREE..][..DEGREE],
        );
        for k in 0..DEGREE {
            // Each term lies below 2^35, and 46,080 of them below 2^51, so nothing wraps.
            sum = sum.wrapping_add((rho[k] as i64).wrapping_mul(x[k] as i64));
        }
    }
    sum
}

/// The list of a new party: for each vector of weights, its inner product with the party's share of the three phases
/// c0 + c1 ok, plus the blind.
fn list_of(ring: &Ring, zero: &[Ciphertext; ZERO_ROWS], point: &[u32], weights: &[i8]) -> Words {
    let share = ring.from_residues(&cut(point, 0, DEGREE));
    let mut phases = Vec::with_capacity(ZERO_ROWS);
    for row in 0..ZERO_ROWS {
        let mut phase = ring.mul(&zero[row].c1, &share);
        ring.add(&mut phase, &zero[row].c0);
        phases.push(ring.residues(&phase, DEGREE));
    }
    let mut out = Zeroizing::new(Vec::with_capacity(LIMBS * BLINDS));
    for limb in 0..LIMBS {
        for check in 0..BLINDS {
            out.push(residue(inner(weights, check, &phases, limb) as i128, PRIMES[limb]));
        }
    }
    ring.add(&mut out, &cut(point, DEGREE, POINT));
    out
}

/// These places of each limb.
fn cut(x: &[u32], start: usize, end: usize) -> Words {
    let (count, mut out) = (x.len() / LIMBS, Zeroizing::new(Vec::with_capacity(LIMBS * (end - start))));
    for i in 0..LIMBS {
        out.extend_from_slice(&x[i * count + start..i * count + end]);
    }
    out
}

impl NewWeighed {
    /// Round 6. Once every other new party has tagged the same weights, sends its list.
    pub fn list<E>(self, table: &Table<E>, reply: &[u8]) -> Result<(NewListed, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            if *table.hash() != self.group.table {
                return Err(Abort::WrongTable);
            }
            let (run, old) = (&self.run, self.run.task.signers.len());
            tags_hold_new(run, reply, b"weights", &self.view, old)?;
            let own = list_of(table.ring(), table.zero_rows(), &self.point, &self.weights);
            let message = sharing::write(&own).to_vec();
            ct::open_slice(&message);
            let (share, sent) = (cut(&self.point, 0, DEGREE), message.clone());
            Ok((NewListed { run: self.run, group: self.group, share, view: self.view, list: sent }, message))
        })
    }
}

/// The tags on a view from each other new party.
fn tags_hold_new(run: &Run, reply: &[u8], name: &[u8], view: &Digest, old: usize) -> Result<(), Abort> {
    let n = run.numbers.len() - old;
    if reply.len() != TAG * (n - 1) {
        return Err(Abort::Malformed);
    }
    let (mut wrong, mut at) = (0u8, 0);
    for other in old..old + n {
        if other != run.place {
            let due = run.tag_from(other, name, view);
            for b in 0..TAG {
                wrong |= due[b] ^ reply[TAG * at + b];
            }
            at += 1;
        }
    }
    if ct::open(core::hint::black_box(wrong) == 0) { Ok(()) } else { Err(Abort::BadTag) }
}

/// Whether the lists of the parties from T'' + 1 on lie on the polynomial that the lists of parties 1 to T'' fix.
fn one_polynomial(ring: &Ring, lists: &[Words], t: usize) -> bool {
    let mut points = Vec::with_capacity(t);
    for k in 0..t {
        points.push(k as u8 + 1);
    }
    let mut holds = true;
    for k in t..lists.len() {
        let mut weights = Vec::with_capacity(t);
        for a in 0..t {
            weights.push(lagrange(&points, k as u8 + 1, a as u8 + 1));
        }
        holds = holds && ring.combine(&lists[..t], &weights)[..] == lists[k][..];
    }
    holds
}

/// Whether each value of the lists' polynomial at 0 has size below 2^85. Adding 2^85 - 1 maps such a value to
/// [0, 2^86 - 1), which four primes fix; the other two must agree.
fn small_at_zero(ring: &Ring, lists: &[Words], t: usize) -> bool {
    let mut points = Vec::with_capacity(t);
    for k in 0..t {
        points.push(k as u8 + 1);
    }
    let mut weights = Vec::with_capacity(t);
    for a in 0..t {
        weights.push(lagrange(&points, 0, a as u8 + 1));
    }
    let values = ring.combine(&lists[..t], &weights);
    let mut small = true;
    for place in 0..BLINDS {
        small = small && small_value(&values, place);
    }
    small
}

/// One limb of a value, plus 2^85 - 1.
fn lifted(values: &[u32], place: usize, limb: usize) -> u128 {
    (values[limb * BLINDS + place] as u128 + CAP - 1) % PRIMES[limb] as u128
}

fn small_value(values: &[u32], place: usize) -> bool {
    let (mut x, mut product) = (0u128, 1u128);
    for limb in 0..4 {
        let p = PRIMES[limb] as u128;
        let inverse = inverse_mod((product % p) as u64, p as u64) as u128;
        let digit = (lifted(values, place, limb) + p - x % p) * inverse % p;
        x += digit * product;
        product *= p;
    }
    x < 2 * CAP - 1
        && x % PRIMES[4] as u128 == lifted(values, place, 4)
        && x % PRIMES[5] as u128 == lifted(values, place, 5)
}

fn inverse_mod(x: u64, p: u64) -> u64 {
    let (mut result, mut base, mut e) = (1u64, x % p, p - 2);
    while e > 0 {
        if e & 1 == 1 {
            result = (result as u128 * base as u128 % p as u128) as u64;
        }
        base = (base as u128 * base as u128 % p as u128) as u64;
        e >>= 1;
    }
    result
}

/// The lists of all new parties from a reply, in order.
fn read_lists(reply: &[u8], n: usize) -> Result<Vec<Words>, Abort> {
    if reply.len() != n * sharing::length(BLINDS) {
        return Err(Abort::Malformed);
    }
    let (mut lists, mut read) = (Vec::with_capacity(n), true);
    for k in 0..n {
        match sharing::read(piece(reply, sharing::length(BLINDS), k), BLINDS) {
            Ok(list) => lists.push(list),
            Err(_) => read = false,
        }
    }
    if read { Ok(lists) } else { Err(Abort::Malformed) }
}

/// The handle of the new sharing, from the view after the lists.
fn new_handle(view: &Digest, lists: &[u8]) -> Digest {
    hash::reshare_handle(view, lists)
}

/// The public part of the key after the move: the same public key and table, under a new handle and new sizes.
fn moved(group: &GroupKey, handle: Digest, threshold: usize, parties: usize) -> GroupKey {
    let (threshold, parties) = (threshold as u8, parties as u8);
    GroupKey { handle, threshold, parties, public_key: group.public_key, table: group.table }
}

impl NewListed {
    /// Round 7. standing holds the names of the records that stand at the host now, listed anew for this call and in
    /// one step with the caller's write. The call refuses if one of them is for this committee and number. Then it
    /// tests the lists: the party's own at its place, all on one polynomial of degree below T'', with small values at
    /// 0. Gives the new share, which the caller stores durably before it sends the message: a tag on the new handle,
    /// which holds the lists, to each other new party. The others expect these tags, so they are secret until the
    /// write is durable, and a drop wipes them.
    pub fn store(
        self,
        ring: &Ring,
        standing: &[[u8; NAME]],
        reply: &[u8],
    ) -> Result<(KeyShare, NewStored, Zeroizing<Vec<u8>>), Abort> {
        ct::wiped!(STACK, {
            let run = &self.run;
            let (old, n, t) =
                (run.task.signers.len(), run.task.new.keys.len(), run.task.new.threshold as usize);
            let (committee, party) = (run.task.new.hash(), (run.place - old + 1) as u8);
            if place_taken(standing, &committee, party) {
                return Err(Abort::BadTask);
            }
            let lists = read_lists(reply, n)?;
            if *piece(reply, self.list.len(), run.place - old) != self.list[..] {
                return Err(Abort::OwnEntryChanged);
            }
            if !one_polynomial(ring, &lists, t) {
                return Err(Abort::SharesInconsistent);
            }
            if !small_at_zero(ring, &lists, t) {
                return Err(Abort::SharesFalse);
            }
            let handle = new_handle(&self.view, reply);
            let mut tags = Zeroizing::new(Vec::with_capacity(TAG * n));
            let mut expected = Zeroizing::new(Vec::with_capacity(TAG * n));
            for other in old..old + n {
                if other != run.place {
                    tags.extend_from_slice(&run.tag(other, b"stored", &handle));
                    expected.extend_from_slice(&run.tag_from(other, b"stored", &handle));
                }
            }
            let group = moved(&self.group, handle, t, n);
            // The stored pair keys follow from the run's keys, which have made tags, by the run's identifier.
            let mut pair_keys = Zeroizing::new(vec![0u8; PAIR_KEY * n]);
            for j in 1..n + 1 {
                if j != party as usize {
                    let (low, high) =
                        if j < party as usize { (j, party as usize) } else { (party as usize, j) };
                    let key = Zeroizing::new(hash::stored_pair_key(run.key(old + j - 1), &run.id, low, high));
                    pair_keys[PAIR_KEY * (j - 1)..PAIR_KEY * j].copy_from_slice(&key[..]);
                }
            }
            let record = Zeroizing::new(hash::record(&sharing::write(&self.share), &pair_keys));
            let coin_key = hash::reshare_coin_key(&run.lasting[..], &handle, &record);
            let (order, origin) = (run.task.new.order, self.group.handle);
            let share =
                KeyShare::new(group, party, self.share, pair_keys, coin_key, order, committee, origin);
            let sent = Zeroizing::new(tags.to_vec());
            Ok((share, NewStored { handle, party, sent, expected }, tags))
        })
    }
}

/// What a new party keeps with its stored share until the other new parties confirm it: the handle, its number, the
/// tags that it sends, and those that it expects. It can be written out, so that the mark can come after a restart.
pub struct NewStored {
    handle: Digest,
    party: u8,
    sent: Zeroizing<Vec<u8>>,
    expected: Zeroizing<Vec<u8>>,
}

impl NewStored {
    /// The handle, the party's number, the count of tags, the tags sent and the tags expected, in a row.
    pub fn encode(&self) -> Zeroizing<Vec<u8>> {
        let mut out = Zeroizing::new(Vec::with_capacity(66 + self.sent.len() + self.expected.len()));
        out.extend_from_slice(&self.handle);
        out.push(self.party);
        out.push((self.sent.len() / TAG) as u8);
        out.extend_from_slice(&self.sent);
        out.extend_from_slice(&self.expected);
        out
    }

    /// Reads what encode wrote. A committee has two parties or more, so a record has a tag or more.
    pub fn decode(bytes: &[u8]) -> Result<Self, Abort> {
        if bytes.len() < 66 || bytes[65] == 0 || bytes.len() != 66 + 2 * TAG * bytes[65] as usize {
            return Err(Abort::Malformed);
        }
        let count = TAG * bytes[65] as usize;
        let mut handle = [0; 64];
        handle.copy_from_slice(&bytes[..64]);
        let expected = Zeroizing::new(bytes[66 + count..].to_vec());
        let sent = Zeroizing::new(bytes[66..66 + count].to_vec());
        Ok(Self { handle, party: bytes[64], sent, expected })
    }

    /// The tags to send once the write is durable, and again if a new party asks.
    pub fn sent(&self) -> &[u8] {
        &self.sent
    }

    /// Takes the tags of every other new party on the handle, at any time and by any path, and marks the share once
    /// they hold. Each honest new party then stored a share of the same sharing. The shares are true ones only if T''
    /// new parties are honest. A refusal changes nothing: the share stays, and the call may be made again.
    pub fn finish(&self, share: &mut KeyShare, reply: &[u8]) -> Result<(), Abort> {
        ct::wiped!(STACK, {
            let others = share.group().parties as usize - 1;
            if share.group().handle != self.handle
                || share.party() != self.party
                || self.expected.len() != TAG * others
            {
                return Err(Abort::BadTask);
            }
            if reply.len() != self.expected.len() {
                return Err(Abort::Malformed);
            }
            // A write that was cut short leaves zeros at the end of the record, where the last expected tag stands.
            if ct::open(core::hint::black_box(zero(&self.expected[reply.len() - TAG / 2..])) == 1) {
                return Err(Abort::Malformed);
            }
            let mut wrong = 0u8;
            for b in 0..reply.len() {
                wrong |= reply[b] ^ self.expected[b];
            }
            if !ct::open(core::hint::black_box(wrong) == 0) {
                return Err(Abort::BadTag);
            }
            share.set_mark();
            Ok(())
        })
    }
}

/// Tests that old messages of one length have come, and then new messages of another.
fn sized(
    messages: &[Vec<u8>],
    old: usize,
    from_old: usize,
    new: usize,
    from_new: usize,
) -> Result<(), Abort> {
    if messages.len() != old + new {
        return Err(Abort::Malformed);
    }
    let mut fit = true;
    for k in 0..messages.len() {
        fit = fit && messages[k].len() == if k < old { from_old } else { from_new };
    }
    if fit { Ok(()) } else { Err(Abort::Malformed) }
}

/// The place of an entry for to in a list that from wrote for all but itself.
fn slot(from: usize, to: usize) -> usize {
    if to > from { to - 1 } else { to }
}

/// The tags that all others sent to the participant at this place.
fn tags_to(messages: &[Vec<u8>], to: usize) -> Vec<u8> {
    let mut reply = Vec::new();
    for from in 0..messages.len() {
        if from != to {
            reply.extend_from_slice(piece(&messages[from], TAG, slot(from, to)));
        }
    }
    reply
}

/// Piece number k of each message, in a row.
fn column(messages: &[Vec<u8>], size: usize, k: usize) -> Vec<u8> {
    let mut out = Vec::new();
    for from in 0..messages.len() {
        out.extend_from_slice(piece(&messages[from], size, k));
    }
    out
}

/// Piece number k of what follows the first bytes of each message, in a row.
fn column_after(messages: &[Vec<u8>], first: usize, size: usize, k: usize) -> Vec<u8> {
    let mut out = Vec::new();
    for from in 0..messages.len() {
        out.extend_from_slice(piece(&messages[from][first..], size, k));
    }
    out
}

/// The coordinator of a resharing. It relays and lists, and learns the new key's public part.
pub struct Coordinator {
    task: Digest,
    id: Digest,
    view: Digest,
    signers: Vec<u8>,
    old: usize,
    new: usize,
    threshold: usize,
    group: GroupKey,
    /// Who sent to whom in round 1, for the capsules.
    keyed: Vec<Vec<usize>>,
}

impl Coordinator {
    /// Starts a resharing. Gives the request, which goes to all participants.
    pub fn start(
        group: &GroupKey,
        old: &Committee,
        new: &Committee,
        signers: &[u8],
    ) -> Result<(Self, Vec<u8>), Abort> {
        let bytes = request(group, old, new, signers);
        let task = Task::decode(group, old, new, &bytes)?;
        let mut keyed = Vec::new();
        for place in 0..task.signers.len() + task.new.keys.len() {
            keyed.push(task.keyed(place));
        }
        let coordinator = Self {
            task: task.id,
            id: [0; 64],
            view: [0; 64],
            old: task.signers.len(),
            signers: task.signers,
            new: task.new.keys.len(),
            threshold: task.new.threshold as usize,
            group: group.clone(),
            keyed,
        };
        Ok((coordinator, bytes))
    }

    /// Round 1: each participant's reply is the list of nonces and the capsules addressed to it. Messages come from
    /// the old signers and then from the new parties, in order.
    pub fn greetings(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let all = self.old + self.new;
        let (from_old, from_new) = (NONCE + CAPSULE * self.new, NONCE + CAPSULE * (all - 1));
        sized(messages, self.old, from_old, self.new, from_new)?;
        let mut nonces = Vec::new();
        for k in 0..all {
            nonces.extend_from_slice(&messages[k][..NONCE]);
        }
        self.id = hash::reshare_id(&self.task, &self.signers, &nonces);
        let mut replies = Vec::new();
        for to in 0..all {
            replies.push(self.capsules_to(messages, &nonces, to));
        }
        Ok(replies)
    }

    /// The nonces, and then the capsule that each keyed participant sent to the one at this place.
    fn capsules_to(&self, messages: &[Vec<u8>], nonces: &[u8], to: usize) -> Vec<u8> {
        let mut reply = nonces.to_vec();
        for k in 0..self.keyed[to].len() {
            let from = self.keyed[to][k];
            let slot = if from < self.old { to - self.old } else { slot(from, to) };
            reply.extend_from_slice(piece(&messages[from][NONCE..], CAPSULE, slot));
        }
        reply
    }

    /// Round 2: each old signer gets the tags that the others sent it, in the order of places.
    pub fn joined(&self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        sized(messages, self.old, TAG * (self.old - 1), self.new, TAG * self.old)?;
        let mut replies = Vec::new();
        for to in 0..self.old {
            replies.push(tags_to(messages, to));
        }
        Ok(replies)
    }

    /// Round 3: each new party gets each old signer's tag to it, and then, from T'' on, each old signer's value to it.
    pub fn dealt(&self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let far = self.new - self.threshold + 1;
        sized(messages, self.old, TAG * self.new + far * sharing::length(POINT), 0, 0)?;
        let mut replies = Vec::new();
        for i in 1..self.new + 1 {
            let mut reply = column(messages, TAG, i - 1);
            if i >= self.threshold {
                let (first, size) = (TAG * self.new, sharing::length(POINT));
                reply.extend_from_slice(&column_after(messages, first, size, i - self.threshold));
            }
            replies.push(reply);
        }
        Ok(replies)
    }

    /// Round 4: the list of the new parties' fresh bytes.
    pub fn fresh(&mut self, messages: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        sized(messages, 0, 0, self.new, FRESH)?;
        let list = column(messages, FRESH, 0);
        self.view = hash::reshare_view(&self.id, &list);
        Ok(list)
    }

    /// Round 7: each new party gets the tags of the other new parties on the handle.
    pub fn stored(&self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        self.weighed(messages)
    }

    /// Round 5: each new party gets the tags of the other new parties.
    pub fn weighed(&self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        sized(messages, 0, 0, self.new, TAG * (self.new - 1))?;
        let mut replies = Vec::new();
        for to in 0..self.new {
            replies.push(tags_to(messages, to));
        }
        Ok(replies)
    }

    /// Round 6: the list of all lists, and the new key's public part.
    pub fn lists(&self, messages: &[Vec<u8>]) -> Result<(Vec<u8>, GroupKey), Abort> {
        sized(messages, 0, 0, self.new, sharing::length(BLINDS))?;
        let reply = column(messages, sharing::length(BLINDS), 0);
        let group = moved(&self.group, new_handle(&self.view, &reply), self.threshold, self.new);
        Ok((reply, group))
    }
}
