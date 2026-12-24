//! The sealed form, which bears copied processes and repeated or known draws beside one good guard (section 12).
//! A Process numbers the sealed Keys values that it makes, and each value holds its print and counts its salts.
use crate::Abort;
use crate::Set;
use crate::hash;
use crate::hash::Digest;
use crate::hash::Key;
use crate::keys::Keys;
use crate::keys::Origin;
use crate::program::members;
use mldsa::keccak::Xof;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Bytes of stack that a call overwrites when it ends.
const STACK: usize = 1 << 13;

/// Rules of this form that tests leave out under the feature lab.
pub mod rule {
    /// The stream on a sealed message reads the tags.
    pub const TAGS: u64 = 1 << 34;
    /// The test of the sum of the tags.
    pub const SUM: u64 = 1 << 35;
}

/// One start of the holder's program. The caller makes one, and keeps it until the program ends.
pub struct Process {
    build: Digest,
    /// The values and set-ups made so far.
    made: u32,
    /// The names and numbers of loaded and dealt keys, with their digests.
    names: Vec<Held>,
    digests: Zeroizing<Vec<Digest>>,
}

/// The name of a set-up and the number of a holder.
pub(crate) type Held = (Digest, usize);

/// What a value takes from its process.
#[derive(Clone, Copy)]
pub(crate) struct Birth {
    pub build: Digest,
    pub number: u32,
}

impl Process {
    /// From the digest of the build.
    pub fn new(build: &Digest) -> Process {
        Process { build: *build, made: 0, names: Vec::new(), digests: Zeroizing::new(Vec::new()) }
    }

    /// The next number, and the keys that are held. Order after 2^32 - 1 numbers.
    pub(crate) fn next(&mut self) -> Result<(Birth, &[Held]), Abort> {
        let number = self.made;
        self.made = number.checked_add(1).ok_or(Abort::Order)?;
        Ok((Birth { build: self.build, number }, &self.names))
    }

    /// Whether keys are held under this name and number, and whether they have another digest.
    fn knows(&self, name: &Held, digest: &Digest) -> (bool, bool) {
        let (mut known, mut other) = (false, false);
        for i in 0..self.names.len() {
            if self.names[i] == *name && !other {
                known = true;
                other = !hash::same(&self.digests[i], digest);
            }
        }
        (known, other)
    }

    /// Notes the keys. Used if other keys are held under their name and number.
    fn hold(&mut self, keys: Keys) -> Result<Keys, Abort> {
        let (digest, name) = (keys.digest(), (keys.name, keys.me));
        let (known, other) = self.knows(&name, &digest);
        if other {
            return Err(Abort::Used);
        }
        if !known {
            let mut all = Zeroizing::new(Vec::with_capacity(self.names.len() + 1));
            all.extend_from_slice(&self.digests);
            all.push(*digest);
            self.names.push(name);
            self.digests = all;
        }
        Ok(keys)
    }
}

/// Order on whitened streams, which no proof covers on sealed keys.
#[cfg(feature = "whitened")]
pub(crate) fn unwhitened(terms: &crate::keys::Terms) -> Result<(), Abort> {
    if terms.long == crate::keys::Long::Whitened { Err(Abort::Order) } else { Ok(()) }
}

/// Order on a lasting key of zeros.
pub(crate) fn filled(lasting: &Key) -> Result<(), Abort> {
    if hash::same(lasting, &[0; 32]) { Err(Abort::Order) } else { Ok(()) }
}

/// What sealed keys add.
pub(crate) struct Hedge {
    /// The key for salts, own keys and private values.
    key: Key,
    /// What each input of Keys::stream with a holder also holds. Pads of rounds read no mark.
    pub marks: Vec<Digest>,
    /// The digest of the store and of the build.
    pub print: Digest,
    drawn: u64,
}

impl Drop for Hedge {
    fn drop(&mut self) {
        self.key.zeroize();
        self.marks.zeroize();
        self.print.zeroize();
    }
}

impl Hedge {
    /// With no key and no print yet, for a set-up in work.
    pub fn blank(n: usize) -> Box<Hedge> {
        Box::new(Hedge { key: [0; 32], marks: vec![[0; 64]; n], print: [0; 64], drawn: 0 })
    }
}

/// Appends the marks of all other holders.
fn put_marks(keys: &Keys, seal: &Hedge, out: &mut Vec<u8>) {
    for l in 0..keys.terms.n {
        if l != keys.me {
            out.extend_from_slice(&seal.marks[l]);
        }
    }
}

/// The digest that ends the stored form, from that of the plain form. It reads the key through F alone.
pub(crate) fn digest(keys: &Keys, seal: &Hedge, plain: &[u8]) -> Zeroizing<Digest> {
    let mut b = Zeroizing::new(Vec::with_capacity(32 + 64 * keys.terms.n));
    b.extend_from_slice(&hash::short(&seal.key, "seed-engine/print-mark", &[&[keys.me as u8], &keys.name]));
    put_marks(keys, seal, &mut b);
    Zeroizing::new(hash::digest("seed-engine/sealed-form", &[plain, &b]))
}

/// Turns each bit of the last 64 bytes, so that no start of a sealed form is a plain one.
fn turn(b: &mut [u8]) {
    for i in b.len() - 64..b.len() {
        b[i] = !b[i];
    }
}

/// Appends to the plain form what sealed keys add.
pub(crate) fn append(keys: &Keys, out: &mut Vec<u8>) {
    if let Some(seal) = &keys.seal {
        let end = digest(keys, seal, &out[out.len() - 64..]);
        turn(out);
        out.extend_from_slice(&seal.key);
        put_marks(keys, seal, out);
        out.extend_from_slice(&end[..]);
    }
}

/// Puts the seal on the keys, with its print.
fn printed(mut keys: Keys, seal: Box<Hedge>, birth: &Birth) -> Keys {
    keys.seal = Some(seal);
    let stored = keys.digest();
    if let Some(seal) = &mut keys.seal {
        seal.print = hash::digest("seed-engine/print-keys", &[&birth.build, &stored[..]]);
        seal.drawn = (birth.number as u64) << 32;
    }
    keys
}

/// Ends a sealed set-up: the key comes from the lasting one, and the marks are the digests of the echo.
pub(crate) fn close(keys: Keys, lasting: &Key, marks: &[Digest], birth: &Birth) -> Keys {
    let mut seal = Hedge::blank(keys.terms.n);
    seal.key = hash::short(lasting, "seed-engine/kept", &[&[keys.me as u8], &keys.name]);
    seal.marks.copy_from_slice(marks);
    printed(keys, seal, birth)
}

/// The keys draw no salt until load has read their stored form. Other calls take them.
pub(crate) fn spent(mut keys: Keys) -> Keys {
    if let Some(seal) = &mut keys.seal {
        seal.drawn = u64::MAX;
    }
    keys
}

/// Seals dealt keys under the holder's lasting key, once and only after the clearance is stored, for a stored form that
/// replaces the plain one. They have no echo. Order on keys of a run, on a family, on sealed keys, on whitened streams
/// and on a lasting key of zeros, and Used as at load.
pub fn attach(keys: Keys, lasting: &Key, process: &mut Process) -> Result<Keys, Abort> {
    ct::wiped!(STACK, {
        if keys.origin() == Origin::Run || !keys.family().is_empty() || keys.sealed() {
            return Err(Abort::Order);
        }
        #[cfg(feature = "whitened")]
        unwhitened(&keys.terms)?;
        filled(lasting)?;
        let (marks, birth) = (vec![[0; 64]; keys.terms.n], process.next()?.0);
        process.hold(close(keys, lasting, &marks, &birth))
    })
}

/// From the stored form of sealed keys (Keys::encode). Order on whitened streams, and Used if the process holds others
/// of this name and holder.
pub fn load(b: &[u8], process: &mut Process) -> Result<Keys, Abort> {
    ct::wiped!(STACK, {
        if b.is_empty() || b[0] == 0 || b.len() < 96 + 64 * b[0] as usize {
            return Err(Abort::Malformed);
        }
        let (end, plain) = (b.len() - 64, b.len() - 32 - 64 * b[0] as usize);
        let mut first = Zeroizing::new(b[..plain].to_vec());
        turn(&mut first);
        let keys = Keys::decode(&first)?;
        #[cfg(feature = "whitened")]
        unwhitened(&keys.terms)?;
        let (mut seal, mut at) = (Hedge::blank(keys.terms.n), plain + 32);
        seal.key.copy_from_slice(&b[plain..at]);
        for l in 0..keys.terms.n {
            if l != keys.me {
                seal.marks[l].copy_from_slice(&b[at..at + 64]);
                at += 64;
            }
        }
        if !hash::same(&digest(&keys, &seal, &first[plain - 64..])[..], &b[end..]) {
            return Err(Abort::Malformed);
        }
        let birth = process.next()?.0;
        process.hold(printed(keys, seal, &birth))
    })
}

impl Keys {
    /// Whether the keys are sealed.
    pub fn sealed(&self) -> bool {
        self.seal.is_some()
    }

    /// The own key of a share, from a digest of its group and points. None for plain keys.
    pub fn own(&self, share: &Digest) -> Option<Zeroizing<Key>> {
        ct::wiped!(STACK, {
            let Some(seal) = &self.seal else { return None };
            Some(Zeroizing::new(hash::short(
                &seal.key,
                "seed-engine/own",
                &[&[self.me as u8], &self.name, share],
            )))
        })
    }

    /// Fills out with a private value of key generation, for the name of the batch and a place that serves once.
    /// Order for plain keys.
    pub fn private(&self, rid: &Digest, place: &[u8], out: &mut [u8]) -> Result<(), Abort> {
        ct::wiped!(STACK, {
            let Some(seal) = &self.seal else { return Err(Abort::Order) };
            hash::prf(&seal.key, "seed-engine/private", &[&[self.me as u8], &self.name, rid, place])
                .squeeze(out);
            Ok(())
        })
    }

    /// The bytes of the next salt, where share is a digest of the share, or of the profile.
    pub(crate) fn next_salt(&mut self, kid: &Digest, share: &Digest, fresh: &[u8; 64]) -> Option<Digest> {
        let Some(seal) = &mut self.seal else { return None };
        let print = Zeroizing::new(hash::digest("seed-engine/print", &[&seal.print, kid, share]));
        let (count, mut out) = (seal.drawn.to_le_bytes(), [0; 64]);
        if seal.drawn as u32 == u32::MAX {
            return None;
        }
        seal.drawn += 1;
        let parts: [&[u8]; 5] = [&[self.me as u8], &self.name, &print[..], &count, fresh];
        hash::prf(&seal.key, "seed-engine/sealed-salt", &parts).squeeze(&mut out);
        Some(ct::open(out))
    }

    /// A copy of the print, on the heap.
    pub(crate) fn print(&self) -> Option<Box<Zeroizing<Digest>>> {
        let Some(seal) = &self.seal else { return None };
        Some(Box::new(Zeroizing::new(seal.print)))
    }

    /// Absorbs the mark of holder l, if the keys are sealed.
    pub(crate) fn mark(&self, l: usize, x: &mut Xof) {
        if let Some(seal) = &self.seal {
            x.absorb(&seal.marks[l]);
        }
    }

    /// Whether the keys have this print, or are plain where there is none.
    pub(crate) fn prints(&self, print: &Option<Box<Zeroizing<Digest>>>) -> bool {
        match (&self.seal, print) {
            (Some(seal), Some(print)) => hash::same(&seal.print, &print[..]),
            (None, None) => true,
            _ => false,
        }
    }

    /// The tag of a guard toward a sender: of holder l toward this one, or of this one as a guard toward l.
    fn tag(&self, r: usize, view: &Digest, l: usize, guards: bool) -> Key {
        let ends = if guards { [self.me as u8, l as u8] } else { [l as u8, self.me as u8] };
        let (mut out, round) = ([0; 32], (r as u16).to_le_bytes());
        self.stream(l, "seed-engine/seal-tag", &[&round, view, &ends]).squeeze(&mut out);
        out
    }

    /// The other holders in a set.
    fn others(&self, set: Set) -> Vec<usize> {
        members(set & !(1 << self.me))
    }

    /// The tags of all other guards toward this holder, in order.
    pub(crate) fn tags_in(&self, r: usize, view: &Digest, guards: Set) -> Zeroizing<Vec<u8>> {
        let all = self.others(guards);
        let mut out = Zeroizing::new(Vec::with_capacity(32 * all.len()));
        for i in 0..all.len() {
            out.extend_from_slice(&self.tag(r, view, all[i], false));
        }
        out
    }

    /// Appends the tags of this holder toward all other senders.
    pub(crate) fn tags_out(&self, r: usize, view: &Digest, senders: Set, out: &mut Vec<u8>) {
        let all = self.others(senders);
        for i in 0..all.len() {
            out.extend_from_slice(&self.tag(r, view, all[i], true));
        }
    }
}

/// Adds the stream of a seal to the message of sender j.
pub(crate) fn add_stream(guards: Set, r: usize, view: &Digest, j: usize, tags: &[u8], message: &mut [u8]) {
    let mut head = [0u8; 7];
    head[..4].copy_from_slice(&guards.to_le_bytes());
    head[4..6].copy_from_slice(&(r as u16).to_le_bytes());
    head[6] = j as u8;
    let (mut stream, mut block) = (hash::oracle("seed-engine/seal", &[&head, view, tags]), [0u8; 136]);
    for b in 0..message.len().div_ceil(136) {
        let at = 136 * b;
        let len = if message.len() - at < 136 { message.len() - at } else { 136 };
        stream.squeeze(&mut block[..len]);
        for i in 0..len {
            message[at + i] ^= block[i];
        }
    }
    block.zeroize();
}

/// Takes a seal off, on the tags that a cheater holds.
#[cfg(feature = "lab")]
pub fn open(guards: Set, r: usize, view: &Digest, j: usize, tags: &[u8], message: &mut [u8]) {
    add_stream(guards, r, view, j, tags, message)
}

/// The sum of tags.
pub(crate) fn sum(tags: &[u8]) -> Key {
    let mut out = [0; 32];
    for i in 0..tags.len() {
        out[i % 32] ^= tags[i];
    }
    out
}
