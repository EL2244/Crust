//! The set-up of keys of three holders, from pair keys. A holder sends three messages, and each step consumes the state.
use crate::Abort;
use crate::hash;
use crate::hash::Digest;
use crate::keys::Keys;
use crate::keys::blank;
use crate::points::Terms;
use crate::rule;
use zeroize::Zeroizing;

/// The messages that a holder sends.
pub const ROUNDS: usize = 3;
/// Bytes of stack that a step overwrites when it ends.
const STACK: usize = 1 << 13;

/// The groups of a holder, each with rising members, by the greater and then the lesser of the two others.
pub(crate) fn of(n: usize, me: usize) -> Vec<[u8; 3]> {
    let mut out = Vec::with_capacity((n - 1) * (n - 2) / 2);
    for b in 0..n {
        for a in 0..if b == me { 0 } else { b } {
            let (low, high) = (a.min(me), b.max(me));
            if a != me {
                out.push([low as u8, (a + b + me - low - high) as u8, high as u8]);
            }
        }
    }
    out
}

/// The maker of the key of a group, the next member and the third one. The sum of the members picks the maker.
fn roles(g: &[u8; 3]) -> [usize; 3] {
    let first = (g[0] as usize + g[1] as usize + g[2] as usize) % 3;
    [g[first] as usize, g[(first + 1) % 3] as usize, g[(first + 2) % 3] as usize]
}

/// The numbers of the groups of holder me whose key goes from j to v, at place j + v - me.
fn carried(n: usize, me: usize, sends: bool) -> Vec<Vec<usize>> {
    let (all, mut out) = (of(n, me), vec![Vec::new(); n]);
    for i in 0..all.len() {
        let [maker, _, third] = roles(&all[i]);
        if (if sends { maker } else { third }) == me {
            out[maker + third - me].push(i);
        }
    }
    out
}

/// A holder's state between two messages.
pub struct Setup {
    keys: Keys,
    round: usize,
    salt: Digest,
    /// The MAC that is expected from each holder.
    held: Zeroizing<Vec<u8>>,
    without: u64,
}

impl Setup {
    /// Starts on pair keys and 64 fresh bytes, and gives the salt. Order if the keys hold keys of groups or are those of
    /// a part, or if the bytes are all zero.
    pub fn new(keys: &Keys, fresh: &[u8; 64]) -> Result<(Setup, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            if !keys.groups.is_empty() || !keys.terms.whole() || blank(fresh) {
                return Err(Abort::Order);
            }
            let salt =
                ct::open(hash::digest("large-engine/group-salt", &[fresh, &keys.name, &[keys.me as u8]]));
            let held = Zeroizing::new(Vec::with_capacity(32 * keys.terms.n));
            Ok((Setup { keys: keys.clone(), round: 1, salt, held, without: 0 }, salt.to_vec()))
        })
    }

    /// Leaves some rules out.
    #[cfg(feature = "lab")]
    pub fn without(mut self, rules: u64) -> Setup {
        self.without = rules;
        self
    }

    /// Takes the reply to the first or second message, and gives the next message.
    pub fn step(mut self, reply: &[u8]) -> Result<(Setup, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            let out = match self.round {
                1 => self.make(reply)?,
                2 => self.echo(reply)?,
                _ => return Err(Abort::Order),
            };
            ct::open_slice(&out);
            self.round += 1;
            Ok((self, out))
        })
    }

    /// Takes the MACs of all others. If they hold, it gives the keys under the name of this set-up.
    pub fn finish(self, reply: &[u8]) -> Result<Keys, Abort> {
        ct::wiped!(STACK, {
            if self.round != ROUNDS {
                return Err(Abort::Order);
            }
            if reply.len() != self.held.len() {
                return Err(Abort::Malformed);
            }
            let good = hash::same(&self.held, reply) || rule::off(self.without, rule::GROUP_ECHO);
            if good { Ok(self.keys) } else { Err(Abort::Test) }
        })
    }

    /// The pads of the keys that one holder sends to another.
    fn pads(&self, from: usize, to: usize) -> mldsa::keccak::Stream {
        let pair = &self.keys.pairs[from + to - self.keys.me];
        hash::prf(pair, "large-engine/group-send", &[&self.keys.name, &[from as u8, to as u8]])
    }

    fn make(&mut self, salts: &[u8]) -> Result<Vec<u8>, Abort> {
        let (n, me) = (self.keys.terms.n, self.keys.me);
        if salts.len() != 64 * n {
            return Err(Abort::Malformed);
        }
        if salts[64 * me..64 * me + 64] != self.salt {
            return Err(Abort::Order);
        }
        self.keys.name = hash::digest("large-engine/group-name", &[&self.keys.name, salts]);
        let (all, to) = (of(n, me), carried(n, me, true));
        self.keys.groups = vec![[0; 32]; all.len()];
        for i in 0..all.len() {
            let [maker, next, third] = roles(&all[i]);
            if third != me {
                let pair = &self.keys.pairs[maker + next - me];
                self.keys.groups[i] =
                    hash::short(pair, "large-engine/group-key", &[&self.keys.name, &all[i]]);
            }
        }
        let (mut out, mut pad) = (Vec::with_capacity(32 * all.len()), Zeroizing::new([0u8; 32]));
        for v in 0..n {
            let mut pads = self.pads(me, v);
            for i in 0..32 * to[v].len() {
                if i % 32 == 0 {
                    pads.squeeze(&mut pad[..]);
                }
                out.push(self.keys.groups[to[v][i / 32]][i % 32] ^ pad[i % 32]);
            }
        }
        Ok(out)
    }

    fn echo(&mut self, padded: &[u8]) -> Result<Vec<u8>, Abort> {
        let (n, me, mut at) = (self.keys.terms.n, self.keys.me, 0);
        let (all, from, name) = (of(n, me), carried(n, me, false), self.keys.name);
        for j in 0..n {
            at += 32 * from[j].len();
        }
        if padded.len() != at {
            return Err(Abort::Malformed);
        }
        at = 0;
        for j in 0..n {
            let mut pads = self.pads(j, me);
            for i in 0..from[j].len() {
                let key = &mut self.keys.groups[from[j][i]];
                pads.squeeze(key);
                for k in 0..32 {
                    key[k] ^= padded[at + k];
                }
                at += 32;
            }
        }
        let (mut hashes, mut out) = (Zeroizing::new(vec![[0u8; 64]; n * n]), Vec::with_capacity(32 * n));
        for i in 0..all.len() {
            let (g, one) =
                (all[i], hash::digest("large-engine/group-hash", &[&self.keys.groups[i], &name, &all[i]]));
            let (a, b) =
                (g[(g[0] as usize == me) as usize] as usize, g[2 - (g[2] as usize == me) as usize] as usize);
            (hashes[a * n + b], hashes[b * n + a]) = (one, one);
        }
        for l in 0..n {
            let row = hashes[l * n..(l + 1) * n].as_flattened();
            let (low, high) = (64 * l.min(me), 64 * l.max(me));
            if l != me {
                let parts = [&row[..low], &row[low + 64..high], &row[high + 64..]];
                let both = Zeroizing::new(hash::digest("large-engine/group-both", &parts));
                let (pair, label) = (&self.keys.pairs[l], "large-engine/group-echo");
                out.extend_from_slice(&hash::short(pair, label, &[&name, &[me as u8, l as u8], &both[..]]));
                let expected =
                    Zeroizing::new(hash::short(pair, label, &[&name, &[l as u8, me as u8], &both[..]]));
                self.held.extend_from_slice(&expected[..]);
            }
        }
        Ok(out)
    }
}

/// The coordinator's replies to the messages of a round, from 1 to ROUNDS, one for each holder of a whole list.
pub fn relay(terms: &Terms, round: usize, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
    let n = terms.n;
    if round != 2 {
        return crate::setup::relay(terms, round, messages);
    }
    if !terms.valid() || !terms.whole() || messages.len() != n {
        return Err(Abort::Order);
    }
    let (mut out, mut good) = (vec![Vec::new(); n], true);
    for j in 0..n {
        let (to, mut at) = (carried(n, j, true), 0);
        for v in 0..n {
            let len = 32 * to[v].len();
            if at + len <= messages[j].len() {
                out[v].extend_from_slice(&messages[j][at..at + len]);
            }
            at += len;
        }
        good &= messages[j].len() == at;
    }
    if good { Ok(out) } else { Err(Abort::Malformed) }
}
