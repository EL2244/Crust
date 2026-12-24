//! A committee, the share that a party stores, and the task that opens a session, with their bytes.
use moulin_core::field::{Fp, Fq};
use moulin_core::fips::{LEN_K, LEN_L, Matrix, PublicKey};
use moulin_core::hash::{Digest, digest, encode, encode_owned, hash, hash_owned, spans, spans_most};
use moulin_core::pack::{Vector, fits, read_into, read_values, write_values};
use moulin_core::params::Params;
use moulin_core::secret::Secret;

use crate::channel::same;
use crate::group::{Group, Kind, span};
use crate::suite::{COMMITTEE, IMAGE, KEY_HASH, PARAMS, RECORD, SESSION, TASK, VERSION};

/// The bytes of an ML-KEM-1024 encapsulation key, and of a ciphertext.
pub const KEM_KEY: usize = 1_568;
/// The bytes of a pair key, a session key, a seed and a nonce.
pub const KEY: usize = 64;
/// The bytes by which an application names a committee.
pub const CONTEXT: usize = 96;
/// The third byte of a committee, which names the parameter set.
const PARAMETERS: u8 = 97;
/// The values of a share mod P: the key s, and then the 128 coefficients of its scaled autocorrelation.
pub const SHARE: usize = 2_944;

/// The threshold T, the size N, each party's encapsulation key, and the application's context.
#[derive(Clone, Debug)]
pub struct Committee {
    bytes: Vec<u8>,
    form: Form,
}

/// What a protocol on this engine fixes for its committees.
#[derive(Clone, Debug)]
pub struct Form {
    /// The bytes before the first key.
    pub header: usize,
    /// The bytes after the last key.
    pub context: usize,
    /// The corrupt parties that the committee bears.
    pub f: usize,
    /// The protocol's name, which each task holds.
    pub version: Vec<u8>,
    /// The values of a stored share mod P and mod q.
    pub held: [usize; 2],
    /// The further random values that key generation keeps, and the further values in its sum after the commit point.
    pub key_extra: [[usize; 2]; 2],
}

/// Whether each of at most 128 keys has the length of an encapsulation key.
pub fn sized(keys: &[Vec<u8>]) -> bool {
    let mut sized = keys.len() <= 128;
    for i in 0..keys.len() {
        sized = sized && keys[i].len() == KEM_KEY;
    }
    sized
}

impl Committee {
    /// The committee with these keys in the order of indices, if read takes it.
    pub fn new(t: u8, keys: &[Vec<u8>], context: &[u8; CONTEXT]) -> Option<Self> {
        if !sized(keys) {
            return None;
        }
        let mut bytes = [t, keys.len() as u8, PARAMETERS].to_vec();
        for i in 0..keys.len() {
            bytes.extend_from_slice(&keys[i]);
        }
        bytes.extend_from_slice(context);
        Self::read(&bytes)
    }

    /// The committee of these bytes, if 3 <= T <= N <= 128 and its keys are distinct.
    pub fn read(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < 3 {
            return None;
        }
        if bytes[0] < 3 || bytes[2] != PARAMETERS {
            return None;
        }
        let f = (bytes[0] as usize - 1) / 2;
        Self::with(
            bytes,
            Form {
                header: 3,
                context: CONTEXT,
                f,
                version: VERSION.to_vec(),
                held: [SHARE, LEN_L],
                key_extra: [[0; 2]; 2],
            },
        )
    }

    /// The committee of these bytes in a given form, if it has room for a batch, N <= 128 and its keys are distinct.
    /// The bytes start with T and N.
    pub fn with(bytes: &[u8], form: Form) -> Option<Self> {
        if bytes.len() < 2 {
            return None;
        }
        let n = bytes[1] as usize;
        let (committee, mut distinct) = (Self { bytes: bytes.to_vec(), form }, true);
        if n < committee.least()
            || n > 128
            || bytes.len() != committee.form.header + KEM_KEY * n + committee.form.context
        {
            return None;
        }
        for i in 1..n {
            for j in 0..i {
                distinct = distinct && committee.key(i as u8 + 1) != committee.key(j as u8 + 1);
            }
        }
        if distinct { Some(committee) } else { None }
    }

    /// The form.
    pub fn form(&self) -> &Form {
        &self.form
    }

    /// The bytes.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// The hash, by which tasks name the committee.
    pub fn hash(&self) -> Digest {
        hash(COMMITTEE, &[&self.bytes])
    }

    /// The threshold T.
    pub fn t(&self) -> usize {
        self.bytes[0] as usize
    }

    /// The size N.
    pub fn n(&self) -> usize {
        self.bytes[1] as usize
    }

    /// The corrupt parties that the committee bears. In majority Moulin any T parties have an honest majority.
    pub fn f(&self) -> usize {
        self.form.f
    }

    /// The least size of a batch: T parties, and an honest majority.
    pub fn least(&self) -> usize {
        if self.t() > 2 * self.f() { self.t() } else { 2 * self.f() + 1 }
    }

    /// Whether the committee has this crate's form, and not that of a crate above it.
    pub fn is_own(&self) -> bool {
        self.form.version[..] == VERSION[..]
    }

    /// The encapsulation key of the party with this index.
    pub fn key(&self, index: u8) -> &[u8] {
        let end = self.form.header + KEM_KEY * index as usize;
        &self.bytes[end - KEM_KEY..end]
    }

    /// Whether these are rising indices of the committee, and at least T of them.
    pub fn admits(&self, indices: &[u8]) -> bool {
        let (mut last, mut rises) = (0, true);
        for i in 0..indices.len() {
            rises = rises && last < indices[i];
            last = indices[i];
        }
        rises && indices.len() >= self.t() && last as usize <= self.n()
    }
}

/// The public part of a sharing of a key, which the coordinator needs too.
#[derive(Clone)]
pub struct Shared {
    /// The transcript hash of the session that made the sharing, which names it.
    pub name: Digest,
    /// The committee that holds it.
    pub committee: Committee,
    /// The public key with the whole vector t.
    pub key: PublicKey,
}

/// What a party stores for a key.
pub struct Share {
    /// The public part.
    pub public: Shared,
    /// The party's index.
    pub index: u8,
    /// Its points mod P of the key and the autocorrelation, at degree f.
    pub mod_p: Secret<Vec<Fp>>,
    /// Its points mod q of s1.
    pub mod_q: Secret<Vec<Fq>>,
    /// One pair key for each index of the committee, with zeros at its own.
    pub pair_keys: Secret<Vec<u8>>,
}

/// The hash of a key. It covers a product with A, so that parties whose arithmetic differs refuse each other's tasks.
pub fn key_hash(key: &PublicKey) -> Digest {
    hash_owned(KEY_HASH, &key_parts(key))
}

/// The seed of A, the vector t, and the hash of a product with A.
pub fn key_parts(key: &PublicKey) -> Vec<Vec<u8>> {
    let mut parts = Vec::new();
    parts.push(key.matrix().rho().to_vec());
    parts.push(write_values(key.t()));
    parts.push(hash(IMAGE, &[&write_values(&key.matrix().times(&key.t()[..LEN_L]))]).to_vec());
    parts
}

impl Share {
    /// The bytes to store, which end with their hash.
    pub fn write(&self) -> Secret<Vec<u8>> {
        ct::wiped!(131_072, {
            let (p, q) = (Secret::new(write_values(&self.mod_p)), Secret::new(write_values(&self.mod_q)));
            let (public, t) = (&self.public, write_values(self.public.key.t()));
            let rho = public.key.matrix().rho();
            let mut bytes = encode(&[
                &public.name,
                public.committee.bytes(),
                &[self.index],
                rho,
                &t,
                &p,
                &q,
                &self.pair_keys,
            ]);
            let end = hash(RECORD, &[&bytes]);
            bytes.extend_from_slice(&end);
            bytes
        })
    }

    /// The length of stored bytes without their hash, if that hash holds.
    pub fn intact(bytes: &[u8]) -> Option<usize> {
        if bytes.len() < 64 {
            return None;
        }
        let end = bytes.len() - 64;
        if same(&hash(RECORD, &[&bytes[..end]]), &bytes[end..]) { Some(end) } else { None }
    }

    /// The share of stored bytes, if their hash holds and each part has its form.
    pub fn read(bytes: &[u8]) -> Option<Self> {
        let end = Self::intact(bytes)?;
        Self::read_on(bytes, Committee::read(spans(&bytes[..end], 8)?[1].of(bytes))?)
    }

    /// The same for a share that this committee holds.
    pub fn read_on(bytes: &[u8], committee: Committee) -> Option<Self> {
        ct::wiped!(131_072, {
            let parts = spans(&bytes[..Self::intact(bytes)?], 8)?;
            let (name, held) = (digest(parts[0].of(bytes))?, committee.form.held);
            let (index, rho, t) = (parts[2].of(bytes), parts[3].of(bytes), parts[4].of(bytes));
            let (p, q, keys) = (parts[5].of(bytes), parts[6].of(bytes), parts[7].of(bytes));
            if index.len() != 1
                || index[0] < 1
                || index[0] as usize > committee.n()
                || keys.len() != KEY * committee.n()
            {
                return None;
            }
            let formed = fits(&[Vector::values(held[0])], p) && fits(&[Vector::values_q(held[1])], q);
            if !formed || parts[1].of(bytes) != committee.bytes() || !fits(&[Vector::values_q(LEN_K)], t) {
                return None;
            }
            let key = PublicKey::new(Matrix::expand(&rho.try_into().ok()?), read_values(t));
            let (mut mod_p, mut mod_q) = (Secret::new(Vec::new()), Secret::new(Vec::new()));
            read_into(p, &mut mod_p);
            read_into(q, &mut mod_q);
            let public = Shared { name, committee, key };
            Some(Self { public, index: index[0], mod_p, mod_q, pair_keys: Secret::new(keys.to_vec()) })
        })
    }
}

/// What the coordinator asks a set of parties to run.
#[derive(Clone)]
pub struct Task {
    /// The parties and their roles.
    pub group: Group,
    /// The signing attempts that a batch prepares, and 0 in other sessions.
    pub attempts: usize,
    /// Further random values mod P and mod q that a batch keeps. Majority Moulin itself needs none.
    pub extra: [usize; 2],
    /// The candidates that the audit of the rounding opens. The parts must fix this count.
    pub audits: usize,
    /// The parameters of the signing step. The parts must fix them.
    pub params: Params,
    /// Whether the sealed layer wraps the session. The last part then says so.
    pub sealed: bool,
    /// The parts of the task's bytes.
    pub parts: Vec<Vec<u8>>,
}

/// A count, and then the numbers.
pub fn counted(numbers: &[u8]) -> Vec<u8> {
    let mut out = [numbers.len() as u8].to_vec();
    out.extend_from_slice(numbers);
    out
}

impl Task {
    fn of(group: Group, attempts: usize, committee: &Committee, set: Vec<u8>, name: &[u8]) -> Self {
        let mut parts = Vec::new();
        parts.push(committee.form.version.clone());
        parts.push([group.kind as u8].to_vec());
        parts.push([attempts as u8].to_vec());
        parts.push(committee.hash().to_vec());
        parts.push(set);
        parts.push(name.to_vec());
        Self { group, attempts, extra: [0; 2], audits: 0, params: PARAMS, sealed: false, parts }
    }

    /// Key generation among all parties of a committee.
    pub fn keygen(committee: &Committee) -> Self {
        let mut old = Vec::new();
        for i in 1..committee.n() + 1 {
            old.push(i as u8);
        }
        let (set, holders) = (counted(&old), span(0, old.len()));
        let group = Group {
            kind: Kind::KeyGen,
            old,
            new: 0,
            f: committee.f(),
            new_f: 0,
            k: 0,
            holders,
            joining: Vec::new(),
        };
        Self::of(group, 0, committee, set, &[])
    }

    /// A batch of 4, 8, .., 32 attempts on the set S. With k = 0 it is plain. With k >= 2 it packs k values in each
    /// polynomial, and the w least parties of S hold the outputs.
    pub fn batch(on: &Shared, set: &[u8], attempts: usize, k: usize, w: usize) -> Option<Self> {
        if attempts % 4 != 0 || attempts > 32 { None } else { Self::sized(on, set, attempts, k, w) }
    }

    /// The same with 1 to 255 attempts, for a program with blocks of another size. A plain batch audits one candidate
    /// for each attempt, and a packed batch a quarter of that and at least four.
    pub fn sized(on: &Shared, set: &[u8], attempts: usize, k: usize, w: usize) -> Option<Self> {
        let (committee, f) = (&on.committee, on.committee.f());
        let packs = k >= 2 && 2 * (f + k - 1) < set.len() && committee.least() <= w && w <= set.len();
        if !committee.admits(set)
            || set.len() < committee.least()
            || attempts < 1
            || attempts > 255
            || !(k == 0 || packs)
        {
            return None;
        }
        let (kind, holders) =
            if k == 0 { (Kind::Plain, span(0, set.len())) } else { (Kind::Packed, span(0, w)) };
        let group = Group { kind, old: set.to_vec(), new: 0, f, new_f: 0, k, holders, joining: Vec::new() };
        let mut task = Self::of(group, attempts, committee, counted(set), &on.name);
        task.audits = if k == 0 { attempts } else { (attempts / 4).max(4) };
        if k > 0 {
            task.parts.push([k as u8, w as u8].to_vec());
        }
        task.parts.push(key_hash(&on.key).to_vec());
        Some(task)
    }

    /// Resharing from the set S to another committee.
    pub fn reshare(on: &Shared, set: &[u8], to: &Committee) -> Option<Self> {
        if !on.committee.admits(set) || to.hash() == on.committee.hash() {
            return None;
        }
        let mut wide = [set.len() as u8].to_vec();
        for i in 0..set.len() {
            wide.extend_from_slice(&[set[i], 0]);
        }
        let (old, holders, f) = (set.to_vec(), span(0, set.len()), on.committee.f());
        let (joining, kind) = (Self::keygen(to).group.old, Kind::Reshare);
        let group = Group { kind, old, new: to.n(), f, new_f: to.f(), k: 0, holders, joining };
        let mut task = Self::of(group, 0, &on.committee, wide, &on.name);
        task.parts.push(to.hash().to_vec());
        task.parts.push(key_hash(&on.key).to_vec());
        Some(task)
    }

    /// Whether a batch's task names this sharing and its committee, and takes its degree and sizes from them.
    pub fn suits(&self, on: &Shared) -> bool {
        let (group, committee) = (&self.group, &on.committee);
        let sized = group.f == committee.f()
            && committee.admits(&group.old)
            && group.holders.len() >= committee.least();
        sized
            && self.parts.len() > 5
            && self.parts[3][..] == committee.hash()[..]
            && self.parts[5][..] == on.name[..]
    }

    /// The bytes that the coordinator sends.
    pub fn write(&self) -> Vec<u8> {
        encode_owned(&self.parts).to_vec()
    }

    /// The batch that these bytes ask for on this sharing, if they are the bytes of such a task.
    pub fn read_batch(bytes: &[u8], on: &Shared) -> Option<Self> {
        let parts = spans_most(bytes, 8)?;
        if parts.len() < 7 || parts[2].of(bytes).len() != 1 || parts[4].of(bytes).is_empty() {
            return None;
        }
        let shape = if parts.len() == 8 { parts[6].of(bytes) } else { &[0, 0] };
        if shape.len() != 2 {
            return None;
        }
        let (set, attempts) = (&parts[4].of(bytes)[1..], parts[2].of(bytes)[0] as usize);
        let task = Self::batch(on, set, attempts, shape[0] as usize, shape[1] as usize)?;
        if task.write() == bytes { Some(task) } else { None }
    }

    /// The resharing that these bytes ask for, from this sharing to this committee.
    pub fn read_reshare(bytes: &[u8], on: &Shared, to: &Committee) -> Option<Self> {
        let parts = spans(bytes, 8)?;
        let (wide, mut set) = (parts[4].of(bytes), Vec::new());
        for i in 0..wide.len() / 2 {
            set.push(wide[2 * i + 1]);
        }
        let task = Self::reshare(on, &set, to)?;
        if task.write() == bytes { Some(task) } else { None }
    }

    /// What new pair keys are bound to: the committee in key generation, and the whole task in resharing.
    pub fn context(&self) -> Vec<u8> {
        if self.group.new == 0 { self.parts[3].clone() } else { hash_owned(TASK, &self.parts).to_vec() }
    }

    /// The session identifier, from the task and the nonces of all parties, 64 bytes each. The parts fix their count.
    pub fn session(&self, nonces: &[u8]) -> Digest {
        let mut parts = self.parts.clone();
        for i in 0..nonces.len() / KEY {
            parts.push(nonces[KEY * i..KEY * (i + 1)].to_vec());
        }
        hash_owned(SESSION, &parts)
    }
}
