//! A run that gives a key to each pair of parties, from ML-KEM-1024 under authentic keys. A party sends three messages.
use crate::Abort;
use crate::ext;
use crate::profile::PROFILE_BYTES;
use crate::profile::Profile;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::hash::Key;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The messages that a party sends.
pub const ROUNDS: usize = 3;
const BYTES: usize = 1568;
const STACK: usize = 1 << 13;

/// Bytes of the stored form before the keys.
const HEAD: usize = PROFILE_BYTES + 193;

/// What a party stores.
pub struct Pairs {
    pub(crate) profile: Profile,
    pub(crate) me: usize,
    pub(crate) helpers: Digest,
    lists: Digest,
    name: Digest,
    keys: Vec<Key>,
}

impl Drop for Pairs {
    fn drop(&mut self) {
        self.keys.zeroize();
    }
}

fn ends(a: usize, b: usize) -> [u8; 2] {
    if a < b { [a as u8, b as u8] } else { [b as u8, a as u8] }
}

/// The digest of the profile, of the digest of the helpers' set-up keys and of the keys of both lists, end to end.
pub fn lists(p: &Profile, helpers: &Digest, kems: &[u8]) -> Digest {
    hash::digest("frazil-outside/lists", &[&p.encode(), helpers, kems])
}

/// The digest of the lists and the name of a run, which a record names.
pub fn tie(lists: &Digest, run: &Digest) -> Digest {
    hash::digest("frazil-outside/tie", &[lists, run])
}

impl Pairs {
    /// The profile.
    pub fn profile(&self) -> &Profile {
        &self.profile
    }

    /// The digest of the helpers' set-up keys.
    pub fn helpers(&self) -> &Digest {
        &self.helpers
    }

    /// The name of the run.
    pub fn run(&self) -> &Digest {
        &self.name
    }

    /// The digest of the lists and the run.
    pub fn tie(&self) -> Digest {
        tie(&self.lists, &self.name)
    }

    /// The layer keys under a key, by party.
    pub(crate) fn layer(&self, kid: &Digest) -> Zeroizing<Vec<Key>> {
        let mut out = Zeroizing::new(vec![[0; 32]; self.keys.len()]);
        for l in 0..out.len() {
            out[l] =
                hash::short(&self.keys[l], "frazil-outside/layer", &[kid, &self.name, &ends(self.me, l)]);
        }
        out
    }

    /// The stored form, which ends with its digest.
    pub fn encode(&self) -> Zeroizing<Vec<u8>> {
        ct::wiped!(STACK, {
            let mut out = Zeroizing::new(Vec::with_capacity(HEAD + 32 * self.keys.len() + 64));
            out.extend_from_slice(&self.profile.encode());
            out.push(self.me as u8);
            out.extend_from_slice(&self.helpers);
            out.extend_from_slice(&self.lists);
            out.extend_from_slice(&self.name);
            out.extend_from_slice(self.keys.as_flattened());
            let digest = hash::digest("frazil-outside/pairs-stored", &[&out]);
            out.extend_from_slice(&digest);
            out
        })
    }

    /// From the stored form, which must come from an authentic source. Malformed if it misses its digest.
    pub fn decode(b: &[u8]) -> Result<Pairs, Abort> {
        ct::wiped!(STACK, { Pairs::read(b) })
    }

    fn read(b: &[u8]) -> Result<Pairs, Abort> {
        let at = HEAD;
        if b.len() < at {
            return Err(Abort::Malformed);
        }
        let Some(profile) = Profile::decode(&b[..PROFILE_BYTES]) else { return Err(Abort::Order) };
        let (me, count) = (b[PROFILE_BYTES] as usize, profile.parties());
        let end = at + 32 * count;
        if b.len() != end + 64 || me >= count {
            return Err(Abort::Malformed);
        }
        if !hash::same(&hash::digest("frazil-outside/pairs-stored", &[&b[..end]]), &b[end..]) {
            return Err(Abort::Malformed);
        }
        let mut out = Pairs {
            profile,
            me,
            helpers: [0; 64],
            lists: [0; 64],
            name: [0; 64],
            keys: vec![[0; 32]; count],
        };
        out.helpers.copy_from_slice(&b[at - 192..at - 128]);
        out.lists.copy_from_slice(&b[at - 128..at - 64]);
        out.name.copy_from_slice(&b[at - 64..at]);
        out.keys.as_flattened_mut().copy_from_slice(&b[at..end]);
        Ok(out)
    }

    /// Keys from a dealer, for tests.
    #[cfg(feature = "lab")]
    pub fn deal(p: &Profile, seed: &[u8; 64]) -> Vec<Pairs> {
        let key = |a, b| hash::digest("frazil-outside/lab", &[seed, &ends(a, b)])[..32].try_into().unwrap();
        let (lists, name) = ([1; 64], hash::digest("frazil-outside/lab", &[seed]));
        let keys = |me| (0..p.parties()).map(|l| key(me, l)).collect();
        (0..p.parties())
            .map(|me| Pairs { profile: *p, me, helpers: [2; 64], lists, name, keys: keys(me) })
            .collect()
    }

    /// The layer key with another party, as a cheater reads its own.
    #[cfg(feature = "lab")]
    pub fn layer_key(&self, kid: &Digest, other: usize) -> Key {
        self.layer(kid)[other]
    }
}

/// Whether the keys of the helpers' set-up differ from one another and from all keys of both lists.
fn apart(setup: &[Vec<u8>], kems: &[Vec<u8>]) -> bool {
    let mut out = true;
    for j in 0..setup.len() {
        for l in 0..j {
            out &= setup[j] != setup[l];
        }
        for l in 0..kems.len() {
            out &= setup[j] != kems[l];
        }
    }
    out
}

/// A party's state between two messages.
pub struct Pairing {
    pairs: Pairs,
    round: usize,
    kems: Vec<u8>,
    own: Box<Zeroizing<[u8; 64]>>,
    fresh: Box<Zeroizing<[u8; 64]>>,
    salt: Digest,
}

impl Pairing {
    /// Starts on the authentic encapsulation keys of all helpers and then all holders, which serve such runs alone, those
    /// of the helpers' set-up, the own lasting seed and 64 fresh bytes. It gives the salt. Order if a count or length is
    /// wrong, two of all these keys are equal, or the own key is not at the own place.
    pub fn new(
        p: &Profile,
        me: usize,
        (kems, setup): (&[Vec<u8>], &[Vec<u8>]),
        own: &[u8; 64],
        fresh: &[u8; 64],
    ) -> Result<(Pairing, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            let count = p.parties();
            if !p.valid() || me >= count || kems.len() != count || kems[me] != ext::public_key(own) {
                return Err(Abort::Order);
            }
            let (mut all, mut good) = (Vec::with_capacity(count * BYTES), true);
            for j in 0..count {
                good &= kems[j].len() == BYTES;
                for l in 0..j {
                    good &= kems[j] != kems[l];
                }
                all.extend_from_slice(&kems[j]);
            }
            if !good || setup.len() != p.m || !apart(setup, kems) {
                return Err(Abort::Order);
            }
            let Some(helpers) = seed_engine::setup::holders(setup) else { return Err(Abort::Order) };
            let lists = lists(p, &helpers, &all);
            let salt = ct::open(hash::digest("frazil-outside/pairs-salt", &[fresh, &lists, &[me as u8]]));
            let pairs = Pairs { profile: *p, me, helpers, lists, name: [0; 64], keys: vec![[0; 32]; count] };
            let (own, fresh) = (Box::new(Zeroizing::new(*own)), Box::new(Zeroizing::new(*fresh)));
            Ok((Pairing { pairs, round: 1, kems: all, own, fresh, salt }, salt.to_vec()))
        })
    }

    /// Takes the reply to the first or second message, and gives the next message.
    pub fn step(mut self, reply: &[u8]) -> Result<(Pairing, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            let out = match self.round {
                1 => self.encapsulate(reply)?,
                2 => self.pair(reply)?,
                _ => return Err(Abort::Order),
            };
            ct::open_slice(&out);
            self.round += 1;
            Ok((self, out))
        })
    }

    /// Takes the MACs of all others, and gives the keys if they all hold.
    pub fn finish(self, reply: &[u8]) -> Result<Pairs, Abort> {
        ct::wiped!(STACK, {
            if self.round != ROUNDS {
                return Err(Abort::Order);
            }
            let want = Zeroizing::new(self.echo(false));
            if reply.len() != want.len() {
                Err(Abort::Malformed)
            } else if hash::same(&want, reply) {
                Ok(self.pairs)
            } else {
                Err(Abort::Test)
            }
        })
    }

    fn encapsulate(&mut self, salts: &[u8]) -> Result<Vec<u8>, Abort> {
        let (count, me) = (self.pairs.keys.len(), self.pairs.me);
        if salts.len() != 64 * count {
            return Err(Abort::Malformed);
        }
        if salts[64 * me..64 * me + 64] != self.salt {
            return Err(Abort::Order);
        }
        self.pairs.name = hash::digest("frazil-outside/pairs-name", &[&self.pairs.lists, salts]);
        let (mut out, mut good) = (Vec::with_capacity(count * BYTES), true);
        for l in 0..count {
            if l != me {
                let (mut coins, ends) = (Zeroizing::new([0u8; 32]), [me as u8, l as u8]);
                let input: [&[u8]; 4] = [&self.own[..], &self.fresh[..], &self.pairs.name, &ends];
                hash::oracle("frazil-outside/pairs-coins", &input).squeeze(&mut coins[..]);
                match ext::encapsulate(&self.kems[BYTES * l..BYTES * (l + 1)], &coins) {
                    Some((ciphertext, secret)) => {
                        out.extend_from_slice(&ciphertext);
                        self.pairs.keys[l] = *secret;
                    }
                    None => good = false,
                }
            }
        }
        self.fresh.zeroize();
        if good { Ok(out) } else { Err(Abort::Order) }
    }

    fn pair(&mut self, ciphertexts: &[u8]) -> Result<Vec<u8>, Abort> {
        let (count, me, mut formed) = (self.pairs.keys.len(), self.pairs.me, 1);
        if ciphertexts.len() != (count - 1) * BYTES {
            return Err(Abort::Malformed);
        }
        for l in 0..count {
            let at = BYTES * (l - (l > me) as usize);
            if l != me
                && let Some(theirs) = ext::decapsulate(&self.own, &ciphertexts[at..at + BYTES])
            {
                let (mine, theirs): (&[u8], &[u8]) = (&self.pairs.keys[l], &theirs[..]);
                let (low, high) = if me < l { (mine, theirs) } else { (theirs, mine) };
                let input = [&self.pairs.name[..], &ends(me, l), low, high];
                hash::oracle("frazil-outside/pair", &input).squeeze(&mut self.pairs.keys[l]);
                formed += 1;
            }
        }
        self.own.zeroize();
        if formed == count { Ok(self.echo(true)) } else { Err(Abort::Malformed) }
    }

    /// The MACs that it sends, or those that it expects.
    fn echo(&self, sends: bool) -> Vec<u8> {
        let (me, mut out) = (self.pairs.me, Vec::with_capacity(32 * self.pairs.keys.len()));
        for l in 0..self.pairs.keys.len() {
            if l != me {
                let way = if sends { [me as u8, l as u8] } else { [l as u8, me as u8] };
                out.extend_from_slice(&hash::short(
                    &self.pairs.keys[l],
                    "frazil-outside/pairs-echo",
                    &[&self.pairs.name, &way],
                ));
            }
        }
        out
    }
}

/// The coordinator's replies to the messages of a round, from 1 to ROUNDS, one for each party. Order for a profile
/// outside the table.
pub fn relay(p: &Profile, round: usize, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
    let count = p.parties();
    if !p.valid() || messages.len() != count || round == 0 || round > ROUNDS {
        return Err(Abort::Order);
    }
    let (len, mut out) = ([64, BYTES, 32][round - 1], vec![Vec::new(); count]);
    for j in 0..count {
        if messages[j].len() != if round == 1 { len } else { len * (count - 1) } {
            return Err(Abort::Malformed);
        }
        for v in 0..count {
            let at = if round == 1 { 0 } else { len * (v - (v > j) as usize) };
            if round == 1 || v != j {
                out[v].extend_from_slice(&messages[j][at..at + len]);
            }
        }
    }
    Ok(out)
}
