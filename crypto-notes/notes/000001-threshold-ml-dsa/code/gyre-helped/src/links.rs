//! Pair keys from ML-KEM-1024. The caller of each party gives the authentic encapsulation key of every party. Each
//! party sends one encapsulation to each other party under that key, and the pair key of two parties hashes the two
//! shared secrets in a fixed order, the lower party's first, so that both ends hold one key.
//!
//! Key generation also needs run keys that nobody can recover once the run has erased them. So each party makes a
//! fresh key pair for the run and sends its encapsulation key with its first message. In the second message each
//! party encapsulates under each other party's fresh key, with a MAC under the pair key on both fresh keys and the
//! ciphertext, so that a key changed on the way is refused. A run key hashes the two fresh secrets of a pair.
use crate::ext::{self, CIPHERTEXT_BYTES, KEY_BYTES};
use crate::hash;
use crate::hash::Digest;
use crate::wire::{Abort, same};
use alloc::vec::Vec;
use zeroize::Zeroize;

/// The most parties in one key generation.
pub const MOST_PARTIES: usize = 2048;

/// Bytes of a party's first message: its fresh encapsulation key and one ciphertext for each other party.
pub fn first_bytes(parties: usize) -> usize {
    KEY_BYTES + (parties - 1) * CIPHERTEXT_BYTES
}

/// Bytes of a party's second message: a ciphertext and a MAC for each other party.
pub fn second_bytes(parties: usize) -> usize {
    (parties - 1) * (CIPHERTEXT_BYTES + 32)
}

/// The place of party q among the parties other than p, in the order of their numbers.
fn place(p: usize, q: usize) -> usize {
    if q < p { q } else { q - 1 }
}

/// The key of parties low < high under a label, from the secret of low's encapsulation to high and that of high's
/// encapsulation to low.
pub fn pair_key(
    label: &[u8],
    name: &Digest,
    low: usize,
    high: usize,
    secrets: (&[u8; 32], &[u8; 32]),
) -> [u8; 32] {
    let (a, b) = ((low as u32).to_le_bytes(), (high as u32).to_le_bytes());
    hash::short(label, &[name, &a, &b, secrets.0, secrets.1])
}

/// The key of parties p and q from p's secret toward q and q's secret toward p, in the fixed order.
fn ordered(
    label: &[u8],
    name: &Digest,
    (p, q): (usize, usize),
    mine: &[u8; 32],
    theirs: &[u8; 32],
) -> [u8; 32] {
    if p < q {
        pair_key(label, name, p, q, (mine, theirs))
    } else {
        pair_key(label, name, q, p, (theirs, mine))
    }
}

/// The MAC of sender on its fresh key, the receiver's fresh key as the sender holds it, and the ciphertext.
fn link_mac(
    key: &[u8; 32],
    name: &Digest,
    (sender, receiver): (usize, usize),
    keys: (&[u8], &[u8]),
    ciphertext: &[u8],
) -> [u8; 32] {
    let (a, b) = ((sender as u32).to_le_bytes(), (receiver as u32).to_le_bytes());
    hash::short(b"gyre-helped/link", &[key, name, &a, &b, keys.0, keys.1, ciphertext])
}

/// The keys that a party holds toward each party once the links stand.
pub struct Links {
    /// Pair keys, with a private seed at the party's own place.
    pub lasting: Vec<[u8; 32]>,
    /// Run keys, with the party's key with itself (from its lasting seed and the run's name) at its own place.
    pub run: Vec<[u8; 32]>,
}

impl Links {
    /// Erases the run keys.
    pub fn forget_run(&mut self) {
        for i in 0..self.run.len() {
            self.run[i].zeroize();
        }
    }
}

impl Drop for Links {
    fn drop(&mut self) {
        for i in 0..self.lasting.len() {
            self.lasting[i].zeroize();
        }
        self.forget_run();
    }
}

/// A party on its way through the two messages of the links.
pub struct Linking {
    me: usize,
    name: Digest,
    keys: Vec<Vec<u8>>,
    // The three seeds live on the heap, so that a move of the state copies no secret and the wipe on drop reaches
    // the only copy.
    own: alloc::boxed::Box<[u8; 64]>,
    fresh: alloc::boxed::Box<[u8; 64]>,
    coins: alloc::boxed::Box<[u8; 32]>,
    sent: Vec<[u8; 32]>,
    fresh_keys: Vec<Vec<u8>>,
    fresh_sent: Vec<[u8; 32]>,
    lasting: Vec<[u8; 32]>,
}

impl Drop for Linking {
    fn drop(&mut self) {
        self.own.zeroize();
        self.fresh.zeroize();
        self.coins.zeroize();
        for i in 0..self.sent.len() {
            self.sent[i].zeroize();
            self.fresh_sent[i].zeroize();
            self.lasting[i].zeroize();
        }
    }
}

impl Linking {
    /// Party me of the run of key generation with this name (it hashes the task, the committee and the parties'
    /// authentic keys), with the authentic encapsulation key of each party, its own decapsulation seed
    /// and a fresh seed. It refuses unless there are 2 to MOST_PARTIES parties, each key has its length, and its own
    /// key is the key of its seed. private is the seed that stands for a pair key with itself.
    pub fn new(
        me: usize,
        name: &Digest,
        keys: Vec<Vec<u8>>,
        own: &[u8; 64],
        seed: &[u8; 32],
        private: &[u8; 32],
    ) -> Result<Linking, Abort> {
        let n = keys.len();
        if n < 2 || n > MOST_PARTIES || me >= n {
            return Err(Abort::Rule);
        }
        let mut ok = true;
        for i in 0..n {
            if keys[i].len() != KEY_BYTES {
                ok = false;
            }
        }
        if !ok || ext::kem_key(own) != keys[me] {
            return Err(Abort::Rule);
        }
        // The run's fresh decapsulation seed and coins hash the lasting decapsulation seed beside the fresh seed.
        let mut stream = hash::stream(b"gyre-helped/link-seeds", &[seed, own, name]);
        let (mut fresh, mut coins) = ([0u8; 64], [0u8; 32]);
        stream.squeeze(&mut fresh);
        stream.squeeze(&mut coins);
        let mut lasting = alloc::vec![[0u8; 32]; n];
        lasting[me] = *private;
        let (own, fresh_box, coins_box) =
            (alloc::boxed::Box::new(*own), alloc::boxed::Box::new(fresh), alloc::boxed::Box::new(coins));
        fresh.zeroize();
        coins.zeroize();
        Ok(Linking {
            me,
            name: *name,
            keys,
            own,
            fresh: fresh_box,
            coins: coins_box,
            sent: alloc::vec![[0u8; 32]; n],
            fresh_keys: alloc::vec![Vec::new(); n],
            fresh_sent: alloc::vec![[0u8; 32]; n],
            lasting,
        })
    }

    /// The coins of this party's encapsulation to q in pass 0 (authentic keys) or 1 (fresh keys). They hash the
    /// lasting decapsulation seed and q's key beside the fresh seed, so that a stuck or known random source does not
    /// give them away.
    fn coin(&self, pass: u8, q: usize) -> [u8; 32] {
        let peer: &[u8] = if pass == 0 { &self.keys[q] } else { &self.fresh_keys[q] };
        hash::short(
            b"gyre-helped/link-coins",
            &[&self.coins[..], &self.own[..], peer, &[pass], &(q as u32).to_le_bytes()],
        )
    }

    /// The first message: this run's encapsulation key, then a ciphertext under each other party's authentic key.
    pub fn first(&mut self) -> Result<Vec<u8>, Abort> {
        let n = self.keys.len();
        let mut out = ext::kem_key(&self.fresh);
        self.fresh_keys[self.me] = out.clone();
        let mut ok = true;
        for q in 0..n {
            if q != self.me && ok {
                match ext::encapsulate(&self.keys[q], &self.coin(0, q)) {
                    Some((ciphertext, secret)) => {
                        out.extend_from_slice(&ciphertext);
                        self.sent[q] = secret;
                    }
                    None => ok = false,
                }
            }
        }
        if ok { Ok(out) } else { Err(Abort::Rule) }
    }

    /// Takes each other party's fresh key and its ciphertext to this party, in the order of their numbers, and
    /// gives the second message: a ciphertext under each fresh key and a MAC on both fresh keys and the ciphertext.
    pub fn second(&mut self, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let n = self.keys.len();
        if incoming.len() != (n - 1) * (KEY_BYTES + CIPHERTEXT_BYTES) {
            return Err(Abort::Malformed);
        }
        let mut out = Vec::with_capacity(second_bytes(n));
        let mut ok = true;
        for p in 0..n {
            if p != self.me && ok {
                ok = self.answer(incoming, p, &mut out);
            }
        }
        if ok { Ok(out) } else { Err(Abort::Malformed) }
    }

    /// Takes party p's fresh key and ciphertext, and appends this party's ciphertext under that key and its MAC. It
    /// gives false if the ciphertext or the key is refused.
    fn answer(&mut self, incoming: &[u8], p: usize, out: &mut Vec<u8>) -> bool {
        let at = place(self.me, p) * (KEY_BYTES + CIPHERTEXT_BYTES);
        self.fresh_keys[p] = incoming[at..at + KEY_BYTES].to_vec();
        let ciphertext = &incoming[at + KEY_BYTES..at + KEY_BYTES + CIPHERTEXT_BYTES];
        let mut secret = match ext::decapsulate(&self.own, ciphertext) {
            Some(s) => s,
            None => return false,
        };
        self.lasting[p] = ordered(b"gyre-helped/pair", &self.name, (self.me, p), &self.sent[p], &secret);
        secret.zeroize();
        let (fresh_ct, fresh_secret) = match ext::encapsulate(&self.fresh_keys[p], &self.coin(1, p)) {
            Some(pair) => pair,
            None => return false,
        };
        self.fresh_sent[p] = fresh_secret;
        let keys = (&self.fresh_keys[self.me][..], &self.fresh_keys[p][..]);
        let mac = link_mac(&self.lasting[p], &self.name, (self.me, p), keys, &fresh_ct);
        out.extend_from_slice(&fresh_ct);
        out.extend_from_slice(&mac);
        true
    }

    /// Takes each other party's ciphertext under this party's fresh key and its MAC, tests every MAC, and gives
    /// the pair keys and the run keys. The two decapsulation seeds are erased, and the rest as the state drops.
    pub fn third(&mut self, incoming: &[u8]) -> Result<Links, Abort> {
        let n = self.keys.len();
        if incoming.len() != second_bytes(n) {
            return Err(Abort::Malformed);
        }
        let mut ok = true;
        for p in 0..n {
            if p != self.me {
                let at = place(self.me, p) * (CIPHERTEXT_BYTES + 32);
                let ciphertext = &incoming[at..at + CIPHERTEXT_BYTES];
                let keys = (&self.fresh_keys[p][..], &self.fresh_keys[self.me][..]);
                let mac = link_mac(&self.lasting[p], &self.name, (p, self.me), keys, ciphertext);
                if !same(&mac, &incoming[at + CIPHERTEXT_BYTES..at + CIPHERTEXT_BYTES + 32]) {
                    ok = false;
                }
            }
        }
        if !ok {
            return Err(Abort::Echo);
        }
        // The keys stand in their struct from the start, so that a refusal wipes them too.
        let mut links = Links { lasting: self.lasting.clone(), run: alloc::vec![[0u8; 32]; n] };
        let mut read = true;
        for p in 0..n {
            if p != self.me && read {
                let at = place(self.me, p) * (CIPHERTEXT_BYTES + 32);
                match ext::decapsulate(&self.fresh, &incoming[at..at + CIPHERTEXT_BYTES]) {
                    Some(mut secret) => {
                        links.run[p] = ordered(
                            b"gyre-helped/run",
                            &self.name,
                            (self.me, p),
                            &self.fresh_sent[p],
                            &secret,
                        );
                        secret.zeroize();
                    }
                    None => read = false,
                }
            }
        }
        if !read {
            return Err(Abort::Malformed);
        }
        // A party's run key with itself is a secret of its own, from its lasting seed and the run's name; batches of
        // key generation key its nonces with it.
        links.run[self.me] = hash::short(b"gyre-helped/run-self", &[&self.name, &self.own[..]]);
        self.own.zeroize();
        self.fresh.zeroize();
        Ok(links)
    }
}

/// The coordinator's routing of first messages (each from byte from on, of first_bytes): to each party q, from
/// each other party p in order, p's fresh key and p's ciphertext to q.
pub fn route_first(replies: &[Vec<u8>], from: usize) -> Result<Vec<Vec<u8>>, Abort> {
    let n = replies.len();
    let mut ok = true;
    for p in 0..n {
        ok = ok && replies[p].len() == from + first_bytes(n);
    }
    if !ok {
        return Err(Abort::Malformed);
    }
    let mut out = Vec::with_capacity(n);
    for q in 0..n {
        let mut to = Vec::with_capacity((n - 1) * (KEY_BYTES + CIPHERTEXT_BYTES));
        for p in 0..n {
            if p != q {
                let at = from + KEY_BYTES + place(p, q) * CIPHERTEXT_BYTES;
                to.extend_from_slice(&replies[p][from..from + KEY_BYTES]);
                to.extend_from_slice(&replies[p][at..at + CIPHERTEXT_BYTES]);
            }
        }
        out.push(to);
    }
    Ok(out)
}

/// The coordinator's routing of second messages (each from byte from on): to each party q, from each other party
/// p in order, p's ciphertext to q and its MAC.
pub fn route_second(replies: &[Vec<u8>], from: usize) -> Result<Vec<Vec<u8>>, Abort> {
    let n = replies.len();
    let each = CIPHERTEXT_BYTES + 32;
    let mut ok = true;
    for p in 0..n {
        ok = ok && replies[p].len() == from + second_bytes(n);
    }
    if !ok {
        return Err(Abort::Malformed);
    }
    let mut out = Vec::with_capacity(n);
    for q in 0..n {
        let mut to = Vec::with_capacity(second_bytes(n));
        for p in 0..n {
            if p != q {
                let at = from + place(p, q) * each;
                to.extend_from_slice(&replies[p][at..at + each]);
            }
        }
        out.push(to);
    }
    Ok(out)
}
