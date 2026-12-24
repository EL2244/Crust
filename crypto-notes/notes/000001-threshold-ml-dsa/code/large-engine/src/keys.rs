//! A holder's pair keys, salts, requests and the name of a batch.
use crate::Abort;
use crate::hash;
use crate::hash::Digest;
use crate::hash::Key;
use crate::points::Terms;
use crate::program::Plan;
use zeroize::Zeroize;

/// What a holder keeps from the run of pair keys.
#[derive(Clone)]
pub struct Keys {
    /// The terms.
    pub(crate) terms: Terms,
    /// The own number, or the rank on the keys of a part.
    pub(crate) me: usize,
    /// The name of the run, or of the set-up of keys of three.
    pub(crate) name: Digest,
    /// The digest of the holders.
    pub(crate) holders: Digest,
    /// The key with each other holder.
    pub(crate) pairs: Vec<Key>,
    /// The keys of three holders, or none.
    pub(crate) groups: Vec<Key>,
}

impl Drop for Keys {
    fn drop(&mut self) {
        self.pairs.zeroize();
        self.groups.zeroize();
    }
}

/// Bytes of the stored form before the keys.
const HEAD: usize = 132;

fn sum(b: &[u8]) -> zeroize::Zeroizing<Digest> {
    ct::wiped!(1 << 12, { zeroize::Zeroizing::new(hash::digest("large-engine/keys", &[b])) })
}

impl Keys {
    /// The stored form: terms, number, name, holders, keys and the digest of all these.
    pub fn encode(&self) -> zeroize::Zeroizing<Vec<u8>> {
        ct::wiped!(1 << 12, {
            let mut out = zeroize::Zeroizing::new(Vec::with_capacity(
                HEAD + 65 + 33 * self.terms.n + 32 * self.groups.len(),
            ));
            out.extend_from_slice(&self.terms.encode());
            out.push(self.me as u8);
            out.extend_from_slice(&self.name);
            out.extend_from_slice(&self.holders);
            out.extend_from_slice(self.pairs.as_flattened());
            out.extend_from_slice(self.groups.as_flattened());
            let end = sum(&out);
            out.extend_from_slice(&end[..]);
            out
        })
    }

    /// From these bytes. The digest finds a torn write, and no forgery.
    pub fn decode(b: &[u8]) -> Result<Keys, Abort> {
        ct::wiped!(1 << 12, {
            if b.len() < HEAD + 64 || !hash::same(&sum(&b[..b.len() - 64])[..], &b[b.len() - 64..]) {
                return Err(Abort::Malformed);
            }
            let b = &b[..b.len() - 64];
            let (terms, me) = (Terms::new(b[0] as usize, b[1] as usize, b[2] as usize), b[3] as usize);
            let (end, n) = (HEAD + 32 * terms.n, terms.n);
            let good = terms.valid() && me < n && (b.len() == end || b.len() == end + 16 * (n - 1) * (n - 2));
            if !good {
                return Err(Abort::Malformed);
            }
            let mut out = Keys {
                terms,
                me,
                name: [0; 64],
                holders: [0; 64],
                pairs: vec![[0; 32]; n],
                groups: vec![[0; 32]; (b.len() - end) / 32],
            };
            out.name.copy_from_slice(&b[4..68]);
            out.holders.copy_from_slice(&b[68..HEAD]);
            out.pairs.as_flattened_mut().copy_from_slice(&b[HEAD..end]);
            out.groups.as_flattened_mut().copy_from_slice(&b[end..]);
            Ok(out)
        })
    }

    /// The terms.
    pub fn terms(&self) -> Terms {
        self.terms
    }

    /// The own number, or the rank on the keys of a part.
    pub fn me(&self) -> usize {
        self.me
    }

    /// The name of the set-up.
    pub fn name(&self) -> Digest {
        self.name
    }

    /// The same keys under another name.
    #[cfg(feature = "lab")]
    pub fn renamed(mut self, name: Digest) -> Keys {
        self.name = name;
        self
    }

    /// The keys toward some of the holders, by rank, for runs and lists among them. None unless the terms are valid,
    /// belong to this list and hold this holder.
    pub fn among(&self, terms: &Terms) -> Option<Keys> {
        ct::wiped!(1 << 12, {
            let (mut members, mut me) = (Vec::with_capacity(terms.n), terms.n);
            for i in 0..terms.n.min(256) {
                members.push(terms.number(i));
                me = if terms.number(i) == self.me { i } else { me };
            }
            if !terms.valid() || me == terms.n || self.terms.among(&members, terms.slots) != *terms {
                return None;
            }
            let groups = if self.has_groups() { crate::groups::of(terms.n, me) } else { Vec::new() };
            let (pairs, held) = (vec![[0; 32]; terms.n], vec![[0; 32]; groups.len()]);
            let mut out =
                Keys { terms: *terms, me, name: self.name, holders: self.holders, pairs, groups: held };
            for i in 0..terms.n {
                out.pairs[i] = self.pairs[members[i]];
            }
            for i in 0..groups.len() {
                let (mut others, mut at) = ([0; 2], 0);
                for k in 0..3 {
                    let number = members[groups[i][k] as usize];
                    if number != self.me {
                        others[at] = number - (number > self.me) as usize;
                        at += 1;
                    }
                }
                out.groups[i] = self.groups[others[1] * (others[1] - 1) / 2 + others[0]];
            }
            Some(out)
        })
    }

    /// The digest of the holders among whom the keys were made (setup::holders).
    pub fn holders(&self) -> &Digest {
        &self.holders
    }

    /// Whether it holds keys of three.
    pub fn has_groups(&self) -> bool {
        !self.groups.is_empty()
    }

    /// The layer keys of a signing key, one for each other holder.
    pub fn layer(&self, kid: &Digest) -> zeroize::Zeroizing<Vec<Key>> {
        ct::wiped!(1 << 12, {
            let mut out = zeroize::Zeroizing::new(vec![[0; 32]; self.terms.n]);
            for l in 0..self.terms.n {
                let ends = self.terms.ends(self.me.min(l), self.me.max(l));
                if l != self.me {
                    out[l] = hash::short(&self.pairs[l], "large-engine/layer", &[&self.name, kid, &ends]);
                }
            }
            out
        })
    }
}

/// A trusted dealer's keys, for tests.
#[cfg(feature = "lab")]
pub fn deal(terms: &Terms, fresh: &[u8; 64]) -> Vec<Keys> {
    let name = hash::digest("large-engine/dealt-name", &[fresh, &terms.encode()]);
    let pair = |a: usize, b: usize| {
        let mut key = [0; 32];
        hash::oracle("large-engine/dealt-pair", &[fresh, &[a.min(b) as u8, a.max(b) as u8]])
            .squeeze(&mut key);
        if a == b { [0; 32] } else { key }
    };
    let one = |me| Keys {
        terms: *terms,
        me,
        name,
        holders: [1; 64],
        pairs: (0..terms.n).map(|l| pair(me, l)).collect(),
        groups: Vec::new(),
    };
    (0..terms.n).map(one).collect()
}

/// The same with keys of three.
#[cfg(feature = "lab")]
pub fn deal_groups(terms: &Terms, fresh: &[u8; 64]) -> Vec<Keys> {
    let mut out = deal(terms, fresh);
    let key = |g: &[u8; 3]| hash::digest("large-engine/dealt-group", &[fresh, g])[..32].try_into().unwrap();
    out.iter_mut().for_each(|k| k.groups = crate::groups::of(terms.n, k.me).iter().map(key).collect());
    out
}

/// Whether these bytes are all zero, as an unfilled buffer leaves them. The verdict is opened.
pub(crate) fn blank(x: &[u8]) -> bool {
    let mut acc = 0u8;
    for i in 0..x.len() {
        acc |= x[i];
    }
    ct::open(acc == 0)
}

/// A party's newest salt, for one key and one set-up (Keys::name). Naming a batch consumes it.
pub struct Salt {
    pub(crate) kid: Digest,
    /// The name of the set-up, or another value if the salt serves no request.
    pub(crate) setup: Digest,
    pub(crate) bytes: Digest,
}

impl Salt {
    /// From 64 fresh bytes, which must never repeat. No request admits a salt on bytes that are all zero.
    pub fn draw(keys: &Keys, kid: &Digest, fresh: &[u8; 64]) -> Salt {
        ct::wiped!(1 << 12, {
            let bytes = hash::digest(
                "large-engine/salt",
                &[fresh, kid, &keys.name, &[keys.terms.number(keys.me) as u8]],
            );
            let mut setup = keys.name;
            if blank(fresh) {
                setup[0] ^= 1;
            }
            Salt { kid: *kid, setup, bytes: ct::open(bytes) }
        })
    }

    /// The bytes that the party sends.
    pub fn bytes(&self) -> Digest {
        self.bytes
    }
}

/// A request: kid, the name of the set-up, the length of the body in four bytes, the body and all salts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Request {
    /// The name of the key.
    pub kid: Digest,
    /// The name of the set-up (Keys::name): of the run of pair keys, or of the set-up of keys of three.
    pub setup: Digest,
    /// What fixes the program.
    pub body: Vec<u8>,
    /// The salts of the holders that run the batch, by rank.
    pub salts: Vec<Digest>,
}

impl Request {
    /// The bytes.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(132 + self.body.len() + 64 * self.salts.len());
        out.extend_from_slice(&self.kid);
        out.extend_from_slice(&self.setup);
        out.extend_from_slice(&(self.body.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.body);
        out.extend_from_slice(self.salts.as_flattened());
        out
    }

    /// From these bytes, for n holders.
    pub fn decode(b: &[u8], n: usize) -> Result<Request, Abort> {
        if b.len() < 132 + 64 * n {
            return Err(Abort::Malformed);
        }
        let len = u32::from_le_bytes([b[128], b[129], b[130], b[131]]) as usize;
        if b.len() - 132 - 64 * n != len {
            return Err(Abort::Malformed);
        }
        let mut out = Request {
            kid: [0; 64],
            setup: [0; 64],
            body: b[132..132 + len].to_vec(),
            salts: vec![[0; 64]; n],
        };
        out.kid.copy_from_slice(&b[..64]);
        out.setup.copy_from_slice(&b[64..128]);
        out.salts.as_flattened_mut().copy_from_slice(&b[132 + len..]);
        Ok(out)
    }

    /// The name rid of the batch with this plan.
    pub fn name(&self, plan: &Plan) -> Digest {
        hash::digest("large-engine/name", &[&plan.digest(), &self.encode()])
    }
}
