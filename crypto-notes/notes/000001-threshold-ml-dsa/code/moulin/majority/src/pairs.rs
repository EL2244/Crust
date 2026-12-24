//! Pair keys. In the first round of key generation and of resharing, two parties send each other an ML-KEM ciphertext,
//! and derive their pair key from both secrets.
use moulin_core::hash::{Stream, prf};
use moulin_core::pack::Vector;
use moulin_core::secret::Secret;

use crate::channel::{Channel, Entry, Message, empty, single, source};
use crate::committee::{Committee, KEM_KEY, KEY, Task};
use crate::ext;
use crate::group::{Group, span, without};
use crate::prepare::nonces;
use crate::suite::{FOR_KEM, FOR_NONCE, PAIR};
use crate::wire::{Field, Landed, Route};
use crate::{Abort, require};

/// What a party keeps from the first round: its decapsulation seed, and the ciphertexts and secrets that it made.
pub struct Greeting {
    /// The seed lies in a box, so that a move of the session leaves no copy behind.
    kem_seed: Box<Secret<[u8; 64]>>,
    sent: Vec<u8>,
    secrets: Secret<Vec<u8>>,
}

/// The places with which this one makes a pair key. In resharing, two old parties keep the key that they have.
fn targets(group: &Group, me: usize) -> Vec<usize> {
    if group.new > 0 && me < group.old.len() { group.news() } else { without(&span(0, group.size()), me) }
}

/// The encapsulation key of a place.
fn key_at<'a>(group: &Group, old: &'a Committee, new: &'a Committee, place: usize) -> &'a [u8] {
    if place < group.old.len() { old.key(group.point(place)) } else { new.key(group.point(place)) }
}

/// The place of the old or new party with this key, or the group's size.
fn place_with(group: &Group, old: &Committee, new: &Committee, joins: bool, own: &[u8]) -> usize {
    let mut me = group.size();
    for i in 0..group.size() {
        if (i >= group.old.len()) == joins && key_at(group, old, new, i) == own {
            me = i;
        }
    }
    me
}

/// The keys, or zeros if there are none.
fn or_zeros(keys: Entry, length: usize) -> Entry {
    if keys.is_empty() { Secret::new(vec![0; length]) } else { keys }
}

/// One half of a pair key, from the secret in the ciphertext that went from place i to place j.
fn half(secret: &[u8], i: &[u8], j: &[u8], context: &[u8], low: &[u8], high: &[u8]) -> Secret<[u8; KEY]> {
    Secret::new(prf(secret, PAIR, &[i, j, context, low, high]).bytes())
}

/// Writes a xor b.
fn xor(out: &mut [u8], a: &[u8], b: &[u8]) {
    for n in 0..out.len() {
        out[n] = a[n] ^ b[n];
    }
}

/// Appends a ciphertext to this key and its secret, or gives false if the key is not valid.
pub fn encapsulate(key: &[u8], coins: &[u8; 32], sent: &mut Vec<u8>, secrets: &mut Entry) -> bool {
    match ext::encapsulate(key, coins) {
        Some((ciphertext, secret)) => {
            sent.extend_from_slice(&ciphertext);
            secrets.extend_from_slice(&Secret::new(secret)[..]);
            true
        }
        None => false,
    }
}

/// The secret in a ciphertext whose length has passed its test.
pub fn decapsulate(seed: &[u8; 64], bytes: &[u8]) -> Secret<[u8; 32]> {
    let mut ciphertext = [0; KEM_KEY];
    ciphertext.copy_from_slice(bytes);
    Secret::new(ext::decapsulate(seed, &ciphertext))
}

impl Default for Greeting {
    fn default() -> Self {
        Self { kem_seed: Box::new(Secret::new([0; 64])), sent: Vec::new(), secrets: empty() }
    }
}

impl Greeting {
    /// The fields of round 1.
    pub fn fields(group: &Group, nonce: Entry, sent: &[u8]) -> Message {
        let ((mut fields, mut entries), form) = (single(nonces(group), nonce), [Vector::bytes(KEM_KEY)]);
        let first = if group.new > 0 { group.news() } else { group.olds() };
        fields.push(Field::new(group, Route::Hand, &[], &group.olds(), &first, &form));
        entries.push(Secret::new(sent.to_vec()));
        if group.new > 0 {
            fields.push(Field::new(group, Route::Hand, &[], &group.news(), &span(0, group.size()), &form));
            entries.push(Secret::new(sent.to_vec()));
        }
        (fields, entries)
    }

    /// A ciphertext to the party at this place, on the next coins.
    fn greet(
        &mut self,
        group: &Group,
        old: &Committee,
        new: &Committee,
        place: usize,
        coins: &mut Stream,
    ) -> bool {
        let coins = Secret::new(coins.bytes::<32>());
        encapsulate(key_at(group, old, new, place), &coins, &mut self.sent, &mut self.secrets)
    }

    /// The ciphertexts of the party at place me, and whether all keys were valid.
    fn greet_all(
        group: &Group,
        old: &Committee,
        new: &Committee,
        me: usize,
        seed: &[u8; 64],
    ) -> (Self, bool) {
        let (to, mut coins) = (targets(group, me), source(seed, FOR_KEM));
        let (mut greeting, mut valid) = (Self::default(), true);
        for k in 0..to.len() {
            valid &= greeting.greet(group, old, new, to[k], &mut coins);
        }
        (greeting, valid)
    }

    /// The channel and the first message of the party that holds this seed, in the old or in the new committee. The
    /// pair keys that it already has come by place, or not at all.
    pub fn start(
        task: &Task,
        old: &Committee,
        new: &Committee,
        joins: bool,
        kem_seed: &[u8; 64],
        keys: Entry,
        seeds: [&[u8; 64]; 2],
    ) -> Result<(Channel, Self, Message), Abort> {
        let group = &task.group;
        let me = place_with(group, old, new, joins, &ext::kem_key(kem_seed));
        require(me < group.size(), Abort::Task)?;
        let (mut greeting, valid) = Self::greet_all(group, old, new, me, seeds[0]);
        require(valid, Abort::Task)?;
        *greeting.kem_seed = Secret::new(*kem_seed);
        let first = Self::fields(
            group,
            Secret::new(source(seeds[1], FOR_NONCE).bytes::<KEY>().to_vec()),
            &greeting.sent,
        );
        Ok((Channel::new(group.clone(), me, or_zeros(keys, KEY * group.size())), greeting, first))
    }

    /// The pair key with the k-th target, at place to, whose ciphertext is got.
    fn pair(&self, ch: &mut Channel, context: &[u8], k: usize, to: usize, got: &[u8]) {
        let (sent, me) = (&self.sent[KEM_KEY * k..KEM_KEY * (k + 1)], ch.me);
        let (own, other) = (ch.group.part(me), ch.group.part(to));
        let (low, high) = if me < to { (sent, got) } else { (got, sent) };
        let a = half(&self.secrets[32 * k..32 * (k + 1)], &own, &other, context, low, high);
        let b = half(&decapsulate(&self.kem_seed, got)[..], &other, &own, context, low, high);
        xor(&mut ch.pair_keys[KEY * to..KEY * (to + 1)], &a[..], &b[..]);
    }

    /// The same in a sealed session, on a nonce and a secret of 64 bytes each, in a row. The coins for each receiver
    /// follow from the secret, the task, both numbers and the receiver's key.
    pub fn sealed(
        task: &Task,
        old: &Committee,
        new: &Committee,
        joins: bool,
        kem_seed: &[u8; 64],
        keys: Entry,
        draw: &[u8],
    ) -> Result<(Channel, Self, Message), Abort> {
        let (group, own, mut me) = (&task.group, ext::kem_key(kem_seed), task.group.size());
        for i in 0..group.size() {
            let is_new = i >= group.old.len();
            if is_new == joins && if is_new { new } else { old }.key(group.point(i)) == &own[..] {
                me = i;
            }
        }
        require(me < group.size(), Abort::Task)?;
        let (to, bytes, mut greeting, mut valid) = (targets(group, me), task.write(), Self::default(), true);
        for k in 0..to.len() {
            let key = if to[k] < group.old.len() { old } else { new }.key(group.point(to[k]));
            let coins =
                crate::sealed::coins(&draw[KEY..], &bytes, group.number(me), group.number(to[k]), key);
            valid = valid && encapsulate(key, &coins, &mut greeting.sent, &mut greeting.secrets);
        }
        require(valid, Abort::Task)?;
        *greeting.kem_seed = Secret::new(*kem_seed);
        let first = Self::fields(group, Secret::new(draw[..KEY].to_vec()), &greeting.sent);
        let keys = if keys.is_empty() { Secret::new(vec![0; KEY * group.size()]) } else { keys };
        Ok((Channel::new(group.clone(), me, keys), greeting, first))
    }

    /// The pair keys from the reply to round 1, and then the session keys.
    pub fn finish(self, ch: &mut Channel, task: &Task, landed: &Landed) -> Result<(), Abort> {
        let (mut got, context, me) = (landed.private.at(1).to_vec(), task.context(), ch.me);
        if ch.group.new > 0 {
            got.extend_from_slice(landed.private.at(2));
        }
        let to = if ch.is_party() { targets(&ch.group, me) } else { Vec::new() };
        for k in 0..to.len() {
            self.pair(ch, &context, k, to[k], &got[KEM_KEY * k..KEM_KEY * (k + 1)]);
        }
        ch.derive_session_keys();
        Ok(())
    }
}
