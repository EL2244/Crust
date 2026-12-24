//! What all parties know before a session, and what each keeps for good.
use crate::ext;
use crate::hash;
use crate::wire::{Digest, same};
use zeroize::{Zeroize, Zeroizing};

/// The values of a tag, of a mask and of the part of a pad that gives the seed: 21 values hold 245.7 bits.
pub const WIDTH: usize = 21;
/// The further values of a pad on a keyed view.
pub const TAIL: usize = 205;
/// The values of the coin, enough for a Hankel matrix on the longest pad.
pub const COIN: usize = 2 * WIDTH + TAIL - 1;
/// The most parties.
pub const MAX_PARTIES: usize = 128;

/// The table has one row for each of the views 1 to views, and spare rows that later views share in windows
/// of growing length. The views first, first + every, .. (count of them) are keyed: their pads are longer,
/// for a timelock.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Plan {
    /// The number of views, from 1 to 2^20.
    pub views: usize,
    /// The number of spare rows, at most 960, which serve all views below 2^63.
    pub spare: usize,
    /// The first keyed view.
    pub first: usize,
    /// The step between keyed views.
    pub every: usize,
    /// The number of keyed views, at most 2^14.
    pub count: usize,
    /// Whether the log is known to be timely. Only then may the keys be made without silent parties.
    pub timely: bool,
}

impl Plan {
    /// A plan with no spare row and no keyed view.
    pub fn plain(views: usize) -> Plan {
        Plan { views, spare: 0, first: 1, every: 1, count: 0, timely: false }
    }

    /// The number of rows.
    pub fn rows(&self) -> usize {
        self.views + self.spare
    }

    /// The row that a view reads. Past the last view with a row of its own, 16 windows have length 1, the next
    /// 16 have length 2, and so on.
    pub fn row(&self, view: u64) -> Option<usize> {
        if view == 0 {
            return None;
        }
        if view <= self.views as u64 {
            return Some(view as usize);
        }
        let x = (view - self.views as u64) as u128 + 15;
        let mut a = 0;
        while x >> a >= 32 {
            a += 1;
        }
        let spare = 16 * a + (x >> a) as usize - 16;
        if spare < self.spare { Some(self.views + 1 + spare) } else { None }
    }

    fn valid(&self) -> bool {
        let sizes = self.views >= 1 && self.views <= 1 << 20 && self.spare <= 960 && self.count <= 1 << 14;
        let steps = self.first >= 1 && self.first <= 1 << 20 && self.every >= 1 && self.every <= 1 << 16;
        sizes && steps && (self.count == 0 || self.first + (self.count - 1) * self.every <= self.views)
    }

    /// The keyed view of this rank, from 0.
    pub fn keyed(&self, rank: usize) -> usize {
        self.first + rank * self.every
    }

    /// The number of keyed views below u.
    fn keyed_below(&self, u: usize) -> usize {
        if u <= self.first {
            return 0;
        }
        let passed = (u - self.first - 1) / self.every + 1;
        if passed < self.count { passed } else { self.count }
    }

    /// The rank of a keyed view.
    pub fn rank(&self, u: usize) -> Option<usize> {
        let below = self.keyed_below(u);
        if below < self.count && self.keyed(below) == u { Some(below) } else { None }
    }

    /// The values of a pad of row u.
    pub fn pad_len(&self, u: usize) -> usize {
        if self.rank(u).is_some() { WIDTH + TAIL } else { WIDTH }
    }

    /// A party's pads and masks stand in one vector: the pads of all rows, then the masks. This is the place
    /// of the pad of row u.
    pub fn pad_at(&self, u: usize) -> usize {
        WIDTH * (u - 1) + TAIL * self.keyed_below(u)
    }

    /// The place of the mask of row u.
    pub fn mask_at(&self, u: usize) -> usize {
        self.pad_at(self.rows() + 1) + WIDTH * (u - 1)
    }

    /// The values of all pads and masks.
    pub fn pairs_len(&self) -> usize {
        self.mask_at(self.rows() + 1)
    }
}

/// A party's public keys.
#[derive(Clone)]
pub struct Listing {
    /// Its ML-DSA-65 key.
    pub verifying: Vec<u8>,
    /// Its ML-KEM-1024 key.
    pub encapsulation: Vec<u8>,
}

/// Signature keys of some parties.
pub struct Keyring {
    parties: Vec<u16>,
    keys: Vec<ext::PublicKey>,
}

impl Keyring {
    /// No key.
    pub fn new() -> Keyring {
        Keyring { parties: Vec::new(), keys: Vec::new() }
    }

    /// Adds the key of party j.
    pub fn add(&mut self, j: u16, key: ext::PublicKey) {
        self.parties.push(j);
        self.keys.push(key);
    }

    /// Whether each of these parties has a key here.
    pub fn holds(&self, parties: &[u16]) -> bool {
        let mut all = true;
        for i in 0..parties.len() {
            all = all && place(&self.parties, parties[i]).is_some();
        }
        all
    }

    /// Whether party j has the public key of this signing key here. Both hold its hash.
    fn pairs(&self, j: u16, key: &ext::SigningKey) -> bool {
        match place(&self.parties, j) {
            Some(at) => same(&self.keys[at].tr, &key.0.tr()),
            None => false,
        }
    }

    /// Whether party j has a key here and signed the message under this context.
    pub fn signed(&self, j: u16, context: &[u8], message: &[u8], sig: &[u8]) -> bool {
        match place(&self.parties, j) {
            Some(at) => ext::verify(&self.keys[at], context, message, sig),
            None => false,
        }
    }
}

impl Default for Keyring {
    fn default() -> Keyring {
        Keyring::new()
    }
}

/// The committee and the plan of one session. Party j, from 1, holds the point j.
pub struct Setup {
    /// The name of the session, which binds the caller's name, the plan and all keys.
    pub sid: Digest,
    /// The number of parties.
    pub n: usize,
    /// The number of corrupt parties borne.
    pub f: usize,
    /// The threshold N - f.
    pub t: usize,
    /// The plan.
    pub plan: Plan,
    /// The lasting signature keys.
    pub keys: Keyring,
    pub(crate) encapsulation: Vec<Vec<u8>>,
}

impl Setup {
    /// name stands for the chain, the epoch and the attempt. It gives None for a plan or a size out of range
    /// or a malformed key. A party that lists another's key silences itself, since posts name their sender.
    pub fn new(name: &[u8; 32], plan: Plan, listings: &[Listing]) -> Option<Setup> {
        let n = listings.len();
        if n < 4 || n > MAX_PARTIES || !plan.valid() {
            return None;
        }
        let encapsulation = encapsulation_keys(listings)?;
        let keys = signature_keys(listings)?;
        let f = (n - 1) / 3;
        Some(Setup {
            sid: hash::sid(name, &described(plan, listings)),
            n,
            f,
            t: n - f,
            plan,
            keys,
            encapsulation,
        })
    }

    /// Whether both keys of this identity stand at place j.
    pub fn lists(&self, identity: &Identity, j: u16) -> bool {
        identity.listed(&self.keys, &self.encapsulation, j)
    }
}

/// The ML-KEM keys of a committee, if all are well formed.
fn encapsulation_keys(listings: &[Listing]) -> Option<Vec<Vec<u8>>> {
    let mut out = Vec::new();
    for i in 0..listings.len() {
        if !ext::kem_key_valid(&listings[i].encapsulation) {
            return None;
        }
        out.push(listings[i].encapsulation.clone());
    }
    Some(out)
}

/// The ML-DSA keys of a committee, if all are well formed.
fn signature_keys(listings: &[Listing]) -> Option<Keyring> {
    let mut out = Keyring::new();
    for i in 0..listings.len() {
        out.add(i as u16 + 1, ext::lasting_key(&listings[i].verifying)?);
    }
    Some(out)
}

/// The bytes of a plan and of all keys.
fn described(plan: Plan, listings: &[Listing]) -> Vec<u8> {
    let mut out = (plan.views as u32).to_le_bytes().to_vec();
    out.extend_from_slice(&(plan.spare as u32).to_le_bytes());
    out.extend_from_slice(&(plan.first as u32).to_le_bytes());
    out.extend_from_slice(&(plan.every as u32).to_le_bytes());
    out.extend_from_slice(&(plan.count as u32).to_le_bytes());
    out.push(plan.timely as u8);
    for i in 0..listings.len() {
        out.extend_from_slice(&listings[i].verifying);
        out.extend_from_slice(&listings[i].encapsulation);
    }
    out
}

/// A party's lasting secrets. They lie on the heap, so that a move leaves no copy.
pub struct Identity {
    pub(crate) signing: ext::SigningKey,
    pub(crate) secret: Box<[u8; 64]>,
    /// The secret of the party's own short keys.
    pub(crate) own: Box<[u8; 32]>,
}

impl Identity {
    /// The keys of a party, from a seed for its signing key and an independent secret of 64 bytes.
    pub fn new(signing_seed: &[u8; 32], secret: &[u8; 64]) -> Option<(Identity, Listing)> {
        ct::wiped!(524288, {
            let (signing, verifying) = ext::lasting_pair(signing_seed)?;
            let identity = Identity { signing, secret: Box::new(*secret), own: Box::new(hash::own(secret)) };
            let encapsulation = ext::kem_key(&identity.kem_seed());
            Some((identity, Listing { verifying, encapsulation }))
        })
    }

    pub(crate) fn kem_seed(&self) -> Zeroizing<[u8; 64]> {
        Zeroizing::new(hash::kem_seed(&self.secret))
    }

    /// Whether the party's signature key and ML-KEM key are those of party j among these.
    pub fn listed(&self, keys: &Keyring, encapsulation: &[Vec<u8>], j: u16) -> bool {
        ct::wiped!(16384, {
            if j < 1 || j as usize > encapsulation.len() || !keys.pairs(j, &self.signing) {
                return false;
            }
            same(&ext::kem_key(&self.kem_seed()), &encapsulation[j as usize - 1])
        })
    }

    /// The lasting signing key, which signs joins and roots.
    pub fn signing_key(&self) -> &ext::SigningKey {
        &self.signing
    }

    /// ML-DSA.Sign. It refuses contexts that begin with varve-, which belong to these protocols.
    pub fn sign(&self, context: &[u8], message: &[u8], rnd: &[u8; 32]) -> Option<Vec<u8>> {
        if context.len() >= 6 && same(&context[..6], b"varve-") {
            return None;
        }
        ext::sign(&self.signing, context, message, rnd)
    }
}

impl Drop for Identity {
    fn drop(&mut self) {
        self.secret.zeroize();
        self.own.zeroize();
    }
}

/// The place of x in a list.
pub fn place(list: &[u16], x: u16) -> Option<usize> {
    for i in 0..list.len() {
        if list[i] == x {
            return Some(i);
        }
    }
    None
}

/// The parties 1 to n that are not in a list.
pub fn others(n: usize, list: &[u16]) -> Vec<u16> {
    let mut out = Vec::new();
    for j in 1..n as u16 + 1 {
        if place(list, j).is_none() {
            out.push(j);
        }
    }
    out
}

/// A set of parties as 16 bytes, with party j at bit j - 1.
pub fn set_bytes(list: &[u16]) -> [u8; 16] {
    let mut out = [0; 16];
    for i in 0..list.len() {
        let bit = list[i] as usize - 1;
        out[bit / 8] |= 1 << (bit % 8);
    }
    out
}

/// The parties of 16 bytes from the place at on, rising, or None if one lies above n.
pub fn set_of(bytes: &[u8], at: usize, n: usize) -> Option<Vec<u16>> {
    let mut out = Vec::new();
    for bit in 0..MAX_PARTIES {
        if (bytes[at + bit / 8] >> (bit % 8)) & 1 == 1 {
            if bit >= n {
                return None;
            }
            out.push(bit as u16 + 1);
        }
    }
    Some(out)
}
