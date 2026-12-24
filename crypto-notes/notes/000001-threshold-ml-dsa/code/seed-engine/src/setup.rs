//! The set-up: pair keys from ML-KEM-1024 under authentic keys, then a seed for each set of f holders or each member
//! of a family, with an echo. A holder sends four messages, or three beside a first set-up, and each step consumes the
//! state.
use crate::Abort;
use crate::Set;
use crate::ext;
use crate::ext::CIPHERTEXT_BYTES;
use crate::ext::KEY_BYTES;
use crate::family::Family;
use crate::hash;
use crate::hash::Digest;
use crate::hash::Key;
use crate::keys;
use crate::keys::Keys;
use crate::keys::Terms;
use zeroize::Zeroize;
use zeroize::Zeroizing;

#[cfg(feature = "sealed")]
mod sealed;

/// The messages that a holder sends.
pub const ROUNDS: usize = 4;
/// Bytes of stack that a step overwrites when it ends.
const STACK: usize = 1 << 13;

/// The encapsulation key of a holder's lasting seed, which the caller makes known to all others in an authentic way.
pub fn kem_key(seed: &[u8; 64]) -> Vec<u8> {
    ext::kem_key(seed)
}

/// The digest of the holders, from their encapsulation keys in order. None if a key has another length.
pub fn holders(kems: &[Vec<u8>]) -> Option<Digest> {
    let (mut all, mut good) = (Vec::new(), true);
    for j in 0..kems.len() {
        good &= kems[j].len() == KEY_BYTES;
        all.extend_from_slice(&kems[j]);
    }
    if good { Some(hash::digest("seed-engine/holders", &[&all])) } else { None }
}

/// Whether these keys give this digest.
fn named(kems: &[Vec<u8>], digest: &Digest) -> bool {
    match holders(kems) {
        Some(own) => own == *digest,
        None => false,
    }
}

/// The maker of the seed of a set, and the next holder. The sum of the members picks the maker among the holders.
pub fn makers(n: usize, set: Set) -> (usize, usize) {
    let (mut holders, mut count, mut sum) = ([0; 32], 0, 0);
    for j in 0..n {
        if (set >> j) & 1 == 1 {
            sum += j;
        } else {
            holders[count] = j;
            count += 1;
        }
    }
    (holders[sum % count], holders[(sum + 1) % count])
}

/// The seeds that j sends to v, at place n j + v.
fn sent(terms: &Terms, on: Option<&Family>) -> Vec<usize> {
    let (n, (mut all, crews)) = (
        terms.n,
        match on {
            Some(family) => (family.sets().to_vec(), family.covers(terms)),
            None => (keys::sets(terms.n, terms.f, 0), terms.covers()),
        },
    );
    for i in 0..crews.len() {
        all.push(!crews[i] & ((1 << n) - 1));
    }
    let mut out = vec![0; n * n];
    for i in 0..all.len() {
        let (maker, next) = makers(n, all[i]);
        for v in 0..n {
            if (all[i] >> v) & 1 == 0 && v != maker && v != next {
                out[n * maker + v] += 1;
            }
        }
    }
    out
}

/// A holder's state between two messages.
pub struct Setup {
    keys: Keys,
    /// The round of the last message sent. Beside a first set-up these are 1 (held as 0), 3 and 4.
    round: usize,
    /// The ML-KEM keys, or the name of the first set-up.
    kems: Vec<u8>,
    /// On the heap, so that a move of the state leaves no copy.
    own: Box<Zeroizing<[u8; 64]>>,
    fresh: Box<Zeroizing<[u8; 64]>>,
    salt: Digest,
    /// The secret of the encapsulation toward each holder, and later the MAC that is expected from it.
    held: Zeroizing<Vec<Key>>,
    without: u64,
    #[cfg(feature = "sealed")]
    sealing: Option<Box<sealed::Sealing>>,
}

#[cfg(feature = "firm")]
impl Setup {
    /// As new, on terms whose digest is firm::claims::holders of the digest of these keys and of claims, the digest of
    /// the keys for claims. The caller has tested these keys.
    pub fn firm(
        terms: &Terms,
        me: usize,
        (kems, claims): (&[Vec<u8>], &Digest),
        own: &[u8; 64],
        fresh: &[u8; 64],
    ) -> Result<(Setup, Vec<u8>), Abort> {
        let plain = Terms { holders: holders(kems).ok_or(Abort::Order)?, ..*terms };
        if terms.holders != crate::firm::claims::holders(&plain.holders, claims) {
            return Err(Abort::Order);
        }
        let (mut setup, salt) = Setup::new(&plain, me, kems, own, fresh)?;
        setup.keys.terms = *terms;
        Ok((setup, salt))
    }
}

impl Setup {
    /// Starts on terms and encapsulation keys that the caller knows to be authentic, in the order of the holders, with
    /// the own lasting seed and 64 fresh bytes. It gives the salt. Order if the terms are not valid, two keys are equal,
    /// the key at the own place is not that of the seed, the terms have another digest than that of these keys, or the
    /// fresh bytes are all zero.
    pub fn new(
        terms: &Terms,
        me: usize,
        kems: &[Vec<u8>],
        own: &[u8; 64],
        fresh: &[u8; 64],
    ) -> Result<(Setup, Vec<u8>), Abort> {
        if keys::blank(fresh) {
            return Err(Abort::Order);
        }
        Setup::started((terms, None), me, kems, own, fresh)
    }

    /// A set-up for signers, on the pair keys of a first one. It has no second round, so the coordinator calls relay_on
    /// with the rounds 1, 3 and 4. Order unless the first keys lie on a covering, and the family is one for signers with
    /// the same terms and bound on cheaters. Order also on bytes that are all zero.
    pub fn beside(first: &Keys, on: &Family, fresh: &[u8; 64]) -> Result<(Setup, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            let (terms, me) = (first.terms, first.me);
            let bound = on.cheaters() == first.cheaters() && !keys::blank(fresh);
            #[cfg(feature = "sealed")]
            let bound = bound && !first.sealed();
            if on.signers() == 0 || !on.fits(&terms) || first.tag.signers != 0 || !bound {
                return Err(Abort::Order);
            }
            let (salt, (sets, crews, tag)) = (salt(fresh), keys::lists(&terms, Some(on), me));
            let (pairs, seeds, covers) = (first.pairs.clone(), vec![[0; 32]; sets.len()], Vec::new());
            let (name, origin) = ([0; 64], keys::Origin::Run);
            #[cfg_attr(lean, allow(unused_mut))]
            let mut setup = Setup {
                keys: Keys {
                    terms,
                    me,
                    name,
                    pairs,
                    sets,
                    seeds,
                    crews,
                    covers,
                    tag,
                    origin,
                    salt: name,
                    #[cfg(feature = "sealed")]
                    seal: None,
                },
                round: 0,
                kems: first.name.to_vec(),
                own: Box::new(Zeroizing::new([0; 64])),
                fresh: Box::new(Zeroizing::new([0; 64])),
                salt,
                held: Zeroizing::new(vec![[0; 32]; terms.n]),
                without: 0,
                #[cfg(feature = "sealed")]
                sealing: None,
            };
            #[cfg(not(lean))]
            setup.keys.origin.clear();
            Ok((setup, salt.to_vec()))
        })
    }

    /// The same as new on a covering, which the name of the set-up hashes. Order on a family for signers.
    pub fn on(
        (terms, family): (&Terms, &Family),
        me: usize,
        kems: &[Vec<u8>],
        own: &[u8; 64],
        fresh: &[u8; 64],
    ) -> Result<(Setup, Vec<u8>), Abort> {
        if family.signers() != 0 || keys::blank(fresh) {
            return Err(Abort::Order);
        }
        Setup::started((terms, Some(family)), me, kems, own, fresh)
    }

    fn started(
        (terms, on): (&Terms, Option<&Family>),
        me: usize,
        kems: &[Vec<u8>],
        own: &[u8; 64],
        fresh: &[u8; 64],
    ) -> Result<(Setup, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            if !keys::serves(terms, on) || me >= terms.n || kems.len() != terms.n || kems[me] != kem_key(own)
            {
                return Err(Abort::Order);
            }
            let (mut all, mut good) = (Vec::with_capacity(terms.n * KEY_BYTES), true);
            for j in 0..terms.n {
                for l in 0..j {
                    good &= kems[j] != kems[l];
                }
                all.extend_from_slice(&kems[j]);
            }
            good &= all.len() == terms.n * KEY_BYTES;
            if !good || !named(kems, &terms.holders) {
                return Err(Abort::Order);
            }
            let (salt, (sets, crews, tag)) = (salt(fresh), keys::lists(terms, on, me));
            let (pairs, seeds) = (vec![[0; 32]; terms.n], vec![[0; 32]; sets.len()]);
            let (covers, name, origin) = (vec![[0; 32]; crews.len()], [0; 64], keys::Origin::Run);
            #[cfg_attr(lean, allow(unused_mut))]
            let mut setup = Setup {
                keys: Keys {
                    terms: *terms,
                    me,
                    name,
                    pairs,
                    sets,
                    seeds,
                    crews,
                    covers,
                    tag,
                    origin,
                    salt: name,
                    #[cfg(feature = "sealed")]
                    seal: None,
                },
                round: 1,
                kems: all,
                own: Box::new(Zeroizing::new(*own)),
                fresh: Box::new(Zeroizing::new(*fresh)),
                salt,
                held: Zeroizing::new(vec![[0; 32]; terms.n]),
                without: 0,
                #[cfg(feature = "sealed")]
                sealing: None,
            };
            #[cfg(not(lean))]
            setup.keys.origin.clear();
            Ok((setup, salt.to_vec()))
        })
    }

    /// Leaves some rules out.
    #[cfg(feature = "lab")]
    pub fn without(mut self, rules: u64) -> Setup {
        self.without = rules;
        self
    }

    /// Takes the reply to a message but the last, and gives the next message.
    pub fn step(mut self, reply: &[u8]) -> Result<(Setup, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            let out = match self.round {
                0 => {
                    self.named(reply)?;
                    self.round = 2;
                    self.seeds()
                }
                1 => self.encapsulate(reply)?,
                2 => self.make(reply)?,
                3 => self.echo(reply)?,
                _ => return Err(Abort::Order),
            };
            ct::open_slice(&out);
            self.round += 1;
            Ok((self, out))
        })
    }

    /// Takes the MACs of all others, and gives the keys if they all hold.
    pub fn finish(self, reply: &[u8]) -> Result<Keys, Abort> {
        ct::wiped!(STACK, {
            let (n, me) = (self.keys.terms.n, self.keys.me);
            if self.round != ROUNDS {
                return Err(Abort::Order);
            }
            if reply.len() != 32 * (n - 1) {
                return Err(Abort::Malformed);
            }
            let mut want = Zeroizing::new(Vec::with_capacity(32 * n));
            for l in 0..n {
                if l != me {
                    want.extend_from_slice(&self.held[l]);
                }
            }
            if hash::same(&want, reply) || crate::rule::off(self.without, crate::rule::SETUP_ECHO) {
                #[cfg(feature = "sealed")]
                if let Some(sealing) = &self.sealing {
                    return Ok(sealing.close(self.keys));
                }
                Ok(self.keys)
            } else {
                Err(Abort::Test)
            }
        })
    }

    /// From the salts to the name of the run.
    fn named(&mut self, salts: &[u8]) -> Result<(), Abort> {
        let (n, me) = (self.keys.terms.n, self.keys.me);
        if salts.len() != 64 * n {
            return Err(Abort::Malformed);
        }
        if salts[64 * me..64 * me + 64] != self.salt && !crate::rule::off(self.without, crate::rule::OWN_SALT)
        {
            return Err(Abort::Order);
        }
        self.keys.name = name(&self.keys.terms, &self.kems, salts, &self.keys.tag.digest);
        #[cfg(feature = "sealed")]
        self.rename()?;
        Ok(())
    }

    /// The same, and one ciphertext for each other holder.
    fn encapsulate(&mut self, salts: &[u8]) -> Result<Vec<u8>, Abort> {
        let (n, me) = (self.keys.terms.n, self.keys.me);
        self.named(salts)?;
        let (mut out, mut good) = (Vec::with_capacity((n - 1) * CIPHERTEXT_BYTES), true);
        for l in 0..n {
            if l != me {
                let (mut coins, ends) = (Zeroizing::new([0u8; 32]), [me as u8, l as u8]);
                let input: [&[u8]; 4] = [&self.own[..], &self.fresh[..], &self.keys.name, &ends];
                hash::oracle("seed-engine/setup-coins", &input).squeeze(&mut coins[..]);
                match ext::encapsulate(&self.kems[KEY_BYTES * l..KEY_BYTES * (l + 1)], &coins) {
                    Some((ciphertext, secret)) => {
                        out.extend_from_slice(&ciphertext);
                        #[cfg(feature = "sealed")]
                        self.sends(l, &ciphertext);
                        self.held[l] = *secret;
                    }
                    None => good = false,
                }
            }
        }
        self.fresh.zeroize();
        if good { Ok(out) } else { Err(Abort::Order) }
    }

    /// From the ciphertexts to the pair keys, the seeds that this holder derives, and the seeds that it sends.
    fn make(&mut self, ciphertexts: &[u8]) -> Result<Vec<u8>, Abort> {
        let (n, me) = (self.keys.terms.n, self.keys.me);
        if ciphertexts.len() != (n - 1) * CIPHERTEXT_BYTES {
            return Err(Abort::Malformed);
        }
        let mut formed = 1;
        for l in 0..n {
            let at = CIPHERTEXT_BYTES * (l - (l > me) as usize);
            if l != me
                && let Some(theirs) = ext::decapsulate(&self.own, &ciphertexts[at..at + CIPHERTEXT_BYTES])
            {
                let (name, mine) = (&self.keys.name, &self.held[l]);
                let mut key = if me < l {
                    hash::oracle("seed-engine/setup-pair", &[name, &[me as u8, l as u8], mine, &theirs[..]])
                } else {
                    hash::oracle("seed-engine/setup-pair", &[name, &[l as u8, me as u8], &theirs[..], mine])
                };
                key.squeeze(&mut self.keys.pairs[l]);
                #[cfg(feature = "sealed")]
                self.binds(l, &ciphertexts[at..at + CIPHERTEXT_BYTES], &theirs);
                formed += 1;
            }
        }
        self.own.zeroize();
        self.held.as_flattened_mut().zeroize();
        if formed != n {
            return Err(Abort::Malformed);
        }
        Ok(self.seeds())
    }

    /// The seeds that this holder derives, and those that it sends.
    fn seeds(&mut self) -> Vec<u8> {
        let (n, me, mut made) = (self.keys.terms.n, self.keys.me, Vec::new());
        for i in 0..self.count() {
            let (set, (maker, next)) = (self.lacking(i), makers(n, self.lacking(i)));
            if maker == me || next == me {
                let label =
                    if i < self.keys.sets.len() { "seed-engine/setup-key" } else { "seed-engine/cover-key" };
                let mut seed = self.keys.stream(maker + next - me, label, &[&set.to_le_bytes()]);
                seed.squeeze(self.key(i));
            }
            if maker == me {
                made.push((i, set | 1 << next));
            }
        }
        let mut out = Vec::with_capacity(32 * made.len() * n);
        for v in 0..n {
            if v != me {
                let mut pads = self.pads(me, v);
                for i in 0..made.len() {
                    if (made[i].1 >> v) & 1 == 0 {
                        out.extend_from_slice(&hidden(self.key(made[i].0), &mut pads));
                    }
                }
            }
        }
        out
    }

    /// The keys for sets: the seeds, then the keys for covers.
    fn count(&self) -> usize {
        self.keys.sets.len() + self.keys.crews.len()
    }

    /// The holders that lack key number i.
    fn lacking(&self, i: usize) -> Set {
        let seeds = self.keys.sets.len();
        if i < seeds {
            self.keys.sets[i]
        } else {
            !self.keys.crews[i - seeds] & ((1 << self.keys.terms.n) - 1)
        }
    }

    fn key(&mut self, i: usize) -> &mut Key {
        let seeds = self.keys.sets.len();
        if i < seeds { &mut self.keys.seeds[i] } else { &mut self.keys.covers[i - seeds] }
    }

    /// The pads of the seeds that one holder sends to another. One of the two is this holder.
    fn pads(&self, from: usize, to: usize) -> mldsa::keccak::Stream {
        self.keys.stream(from + to - self.keys.me, "seed-engine/setup-send", &[&[from as u8, to as u8]])
    }

    /// From the padded seeds to one MAC for each other holder.
    fn echo(&mut self, padded: &[u8]) -> Result<Vec<u8>, Abort> {
        let (n, me, count) = (self.keys.terms.n, self.keys.me, self.count());
        let mut from = vec![Vec::new(); n];
        let mut total = 0;
        for i in 0..count {
            let (maker, next) = makers(n, self.lacking(i));
            if maker != me && next != me {
                from[maker].push(i);
                total += 32;
            }
        }
        if padded.len() != total {
            return Err(Abort::Malformed);
        }
        let mut at = 0;
        for j in 0..n {
            if j != me {
                let mut pads = self.pads(j, me);
                for i in 0..from[j].len() {
                    *self.key(from[j][i]) = hidden(&padded[at..at + 32], &mut pads);
                    at += 32;
                }
            }
        }
        let mut hashes = Zeroizing::new(Vec::with_capacity(count));
        for i in 0..count {
            let label =
                if i < self.keys.sets.len() { "seed-engine/setup-seed" } else { "seed-engine/cover-seed" };
            let (name, set) = (self.keys.name, self.lacking(i).to_le_bytes());
            hashes.push(hash::digest(label, &[self.key(i), &name, &set]));
        }
        let mut out = vec![0u8; 32 * (n - 1)];
        for l in 0..n {
            if l != me {
                let mut both = mldsa::Xof::labelled(b"seed-engine/setup-both");
                for i in 0..count {
                    if (self.lacking(i) >> l) & 1 == 0 {
                        both.absorb(&hashes[i]);
                    }
                }
                let (both, at) = (Zeroizing::new(both.digest64()), 32 * (l - (l > me) as usize));
                let mut mac =
                    self.keys.stream(l, "seed-engine/setup-echo", &[&[me as u8, l as u8], &both[..]]);
                mac.squeeze(&mut out[at..at + 32]);
                mac = self.keys.stream(l, "seed-engine/setup-echo", &[&[l as u8, me as u8], &both[..]]);
                mac.squeeze(&mut self.held[l]);
                #[cfg(feature = "sealed")]
                self.echoes(l, &both);
            }
        }
        Ok(out)
    }
}

/// The salt from fresh bytes.
fn salt(fresh: &[u8; 64]) -> Digest {
    ct::open(hash::digest("seed-engine/setup-salt", &[fresh]))
}

/// The name of a run. Beside a first set-up its name stands for the ML-KEM keys. The terms fix n, so the total lengths
/// 67 + 1,632 n, 131 + 1,632 n and 195 + 64 n of the three forms differ.
fn name(terms: &Terms, kems: &[u8], salts: &[u8], family: &[u8]) -> Digest {
    hash::digest("seed-engine/setup-name", &[&terms.encode(), kems, salts, family])
}

/// 32 bytes plus the next 32 of a stream.
fn hidden(x: &[u8], pads: &mut mldsa::Stream) -> Key {
    let mut out = [0u8; 32];
    pads.squeeze(&mut out);
    for i in 0..32 {
        out[i] ^= x[i];
    }
    out
}

/// The coordinator's replies to the messages of a round, from 1 to ROUNDS, one for each holder.
pub fn relay(terms: &Terms, round: usize, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
    relayed(terms, None, round, messages)
}

/// The same on a family. A family for signers has no round 2.
pub fn relay_on(
    (terms, family): (&Terms, &Family),
    round: usize,
    messages: &[Vec<u8>],
) -> Result<Vec<Vec<u8>>, Abort> {
    if family.signers() != 0 && round == 2 {
        return Err(Abort::Order);
    }
    relayed(terms, Some(family), round, messages)
}

fn relayed(
    terms: &Terms,
    on: Option<&Family>,
    round: usize,
    messages: &[Vec<u8>],
) -> Result<Vec<Vec<u8>>, Abort> {
    let n = terms.n;
    if !keys::serves(terms, on) || messages.len() != n || round == 0 || round > ROUNDS {
        return Err(Abort::Order);
    }
    let mut parts = vec![[64, CIPHERTEXT_BYTES, 0, 32][round - 1]; n * n];
    if round == 3 {
        parts = sent(terms, on);
        for i in 0..n * n {
            parts[i] *= 32;
        }
    }
    let (mut out, mut good) = (vec![Vec::new(); n], true);
    for j in 0..n {
        let mut at = 0;
        for v in 0..n {
            let len = parts[n * j + v];
            if (round == 1 || v != j) && at + len <= messages[j].len() {
                out[v].extend_from_slice(&messages[j][at..at + len]);
            }
            if round > 1 && v != j {
                at += len;
            }
        }
        good &= messages[j].len() == if round == 1 { 64 } else { at };
    }
    if good { Ok(out) } else { Err(Abort::Malformed) }
}
