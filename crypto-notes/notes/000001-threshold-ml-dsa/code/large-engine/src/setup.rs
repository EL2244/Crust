//! The run of pair keys on ML-KEM-1024 under authentic keys. A holder sends three messages, and each step consumes the
//! state.
use crate::Abort;
use crate::ext;
use crate::hash;
use crate::hash::Digest;
use crate::hash::Key;
use crate::keys::Keys;
use crate::keys::blank;
use crate::points::Terms;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The messages that a holder sends.
pub const ROUNDS: usize = 3;
/// Bytes of an encapsulation key and of a ciphertext.
const KEM: usize = 1568;
/// Bytes of stack that a step overwrites when it ends.
const STACK: usize = 1 << 13;

/// The encapsulation key of a holder's lasting seed, which the caller makes known to all others in an authentic way.
pub fn kem_key(seed: &[u8; 64]) -> Vec<u8> {
    ext::public_key(seed)
}

/// The digest of the holders, from their encapsulation keys in order. None for a key of another length.
pub fn holders(kems: &[Vec<u8>]) -> Option<Digest> {
    let mut good = true;
    for j in 0..kems.len() {
        good &= kems[j].len() == KEM;
    }
    if good { Some(hash::digest("large-engine/holders", &[&kems.concat()])) } else { None }
}

/// A holder's state between two messages.
pub struct Setup {
    keys: Keys,
    round: usize,
    kems: Vec<u8>,
    own: Box<Zeroizing<[u8; 64]>>,
    fresh: Box<Zeroizing<[u8; 64]>>,
    salt: Digest,
    /// The secret of the encapsulation toward each holder, and later the MAC that is expected from it.
    held: Zeroizing<Vec<Key>>,
}

impl Setup {
    /// Starts on terms and encapsulation keys that the caller knows to be authentic, in the order of the holders, with
    /// the own lasting seed and 64 fresh bytes. It gives the salt. Order if the terms are not valid, two keys are equal,
    /// the key at the own place is not that of the seed, or the fresh bytes are all zero.
    pub fn new(
        terms: &Terms,
        me: usize,
        kems: &[Vec<u8>],
        own: &[u8; 64],
        fresh: &[u8; 64],
    ) -> Result<(Setup, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            if !terms.valid()
                || !terms.whole()
                || me >= terms.n
                || kems.len() != terms.n
                || kems[me] != kem_key(own)
                || blank(fresh)
            {
                return Err(Abort::Order);
            }
            let (mut all, mut good) = (Vec::with_capacity(terms.n * KEM), true);
            for j in 0..terms.n {
                for l in 0..j {
                    good &= kems[j] != kems[l];
                }
                all.extend_from_slice(&kems[j]);
            }
            let (true, Some(holders)) = (good, holders(kems)) else { return Err(Abort::Order) };
            let salt = ct::open(hash::digest("large-engine/setup-salt", &[fresh, own]));
            let setup = Setup {
                keys: Keys {
                    terms: *terms,
                    me,
                    name: [0; 64],
                    holders,
                    pairs: vec![[0; 32]; terms.n],
                    groups: Vec::new(),
                },
                round: 1,
                kems: all,
                own: Box::new(Zeroizing::new(*own)),
                fresh: Box::new(Zeroizing::new(*fresh)),
                salt,
                held: Zeroizing::new(vec![[0; 32]; terms.n]),
            };
            Ok((setup, salt.to_vec()))
        })
    }

    /// Takes the reply to the first or second message, and gives the next message.
    pub fn step(mut self, reply: &[u8]) -> Result<(Setup, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            let out = match self.round {
                1 => self.encapsulate(reply)?,
                2 => self.confirm(reply)?,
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
            let all = self.held.as_flattened();
            let good = hash::same(&all[..32 * me], &reply[..32 * me])
                & hash::same(&all[32 * (me + 1)..], &reply[32 * me..]);
            if good { Ok(self.keys) } else { Err(Abort::Test) }
        })
    }

    /// From the salts to the name of the run and one ciphertext for each other holder.
    fn encapsulate(&mut self, salts: &[u8]) -> Result<Vec<u8>, Abort> {
        let (n, me) = (self.keys.terms.n, self.keys.me);
        if salts.len() != 64 * n {
            return Err(Abort::Malformed);
        }
        if salts[64 * me..64 * me + 64] != self.salt {
            return Err(Abort::Order);
        }
        self.keys.name =
            hash::digest("large-engine/setup-name", &[&self.keys.terms.encode(), &self.kems, salts]);
        let (mut out, mut good) = (Vec::with_capacity((n - 1) * KEM), true);
        for l in 0..n {
            if l != me {
                let (mut coins, ends) = (Zeroizing::new([0u8; 32]), [me as u8, l as u8]);
                let input: [&[u8]; 4] = [&self.own[..], &self.fresh[..], &self.keys.name, &ends];
                hash::oracle("large-engine/setup-coins", &input).squeeze(&mut coins[..]);
                match ext::encapsulate(&self.kems[KEM * l..KEM * (l + 1)], &coins) {
                    Some((ciphertext, secret)) => {
                        out.extend_from_slice(&ciphertext);
                        self.held[l] = *secret;
                    }
                    None => good = false,
                }
            }
        }
        self.fresh.zeroize();
        if good { Ok(out) } else { Err(Abort::Order) }
    }

    /// From the ciphertexts to the pair keys and one MAC for each other holder.
    fn confirm(&mut self, ciphertexts: &[u8]) -> Result<Vec<u8>, Abort> {
        let (n, me, name) = (self.keys.terms.n, self.keys.me, self.keys.name);
        if ciphertexts.len() != (n - 1) * KEM {
            return Err(Abort::Malformed);
        }
        let (mut formed, mut out) = (1, Vec::with_capacity(32 * (n - 1)));
        for l in 0..n {
            let at = KEM * (l - (l > me) as usize);
            if l != me
                && let Some(theirs) = ext::decapsulate(&self.own, &ciphertexts[at..at + KEM])
            {
                let (mine, ends) = (&self.held[l], [me.min(l) as u8, me.max(l) as u8]);
                let (first, second) =
                    if me < l { (&mine[..], &theirs[..]) } else { (&theirs[..], &mine[..]) };
                hash::oracle("large-engine/setup-pair", &[&name, &ends, first, second])
                    .squeeze(&mut self.keys.pairs[l]);
                let key = &self.keys.pairs[l];
                out.extend_from_slice(&hash::short(
                    key,
                    "large-engine/setup-echo",
                    &[&name, &[me as u8, l as u8]],
                ));
                self.held[l] = hash::short(key, "large-engine/setup-echo", &[&name, &[l as u8, me as u8]]);
                formed += 1;
            }
        }
        self.own.zeroize();
        if formed == n { Ok(out) } else { Err(Abort::Malformed) }
    }
}

/// The coordinator's replies to the messages of a round, from 1 to ROUNDS, one for each holder of a whole list.
pub fn relay(terms: &Terms, round: usize, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
    let n = terms.n;
    if !terms.valid() || !terms.whole() || messages.len() != n || round == 0 || round > ROUNDS {
        return Err(Abort::Order);
    }
    let (len, mut good) = ([64, KEM, 32][round - 1], true);
    for j in 0..n {
        good &= messages[j].len() == if round == 1 { len } else { len * (n - 1) };
    }
    if !good {
        return Err(Abort::Malformed);
    }
    let mut out = vec![Vec::with_capacity(len * n); n];
    for v in 0..n {
        for j in 0..n {
            let at = if round == 1 { 0 } else { len * (v - (v > j) as usize) };
            if round == 1 || v != j {
                out[v].extend_from_slice(&messages[j][at..at + len]);
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(lie: impl Fn(usize, &mut Vec<Vec<u8>>)) -> Vec<Result<Keys, Abort>> {
        let terms = Terms::most(7, 2);
        let kems: Vec<_> = (0..7).map(|j| kem_key(&[j + 1; 64])).collect();
        let start = |j: usize| Setup::new(&terms, j, &kems, &[j as u8 + 1; 64], &[99 - j as u8; 64]).unwrap();
        let (mut states, mut sent): (Vec<_>, Vec<_>) = (0..7).map(start).unzip();
        for round in 1..ROUNDS {
            let mut replies = relay(&terms, round, &sent).unwrap();
            lie(round, &mut replies);
            (states, sent) = states.into_iter().zip(&replies).map(|(s, r)| s.step(r).unwrap()).unzip();
        }
        let replies = relay(&terms, ROUNDS, &sent).unwrap();
        states.into_iter().zip(&replies).map(|(s, r)| s.finish(r)).collect()
    }

    #[test]
    fn pairs_agree_and_a_changed_reply_is_refused() {
        let keys: Vec<Keys> = run(|_, _| {}).into_iter().map(Result::unwrap).collect();
        assert!((0..49).all(|i| keys[i / 7].pairs[i % 7] == keys[i % 7].pairs[i / 7]));
        assert!(keys[0].pairs[1] != keys[0].pairs[2] && keys[0].name == keys[6].name);
        for at in 1..3 {
            let ends = run(|round, replies| replies[3][0] ^= (round == at) as u8);
            assert!(ends[3].is_err() && ends[0].is_err() && ends[1].is_ok() == (at == 2));
        }
    }
}
