//! The public keys of the keyed views, sealing and opening.
use crate::hash;
use crate::ring::{self, VECTOR};
use crate::secret;
use varve::ext;
use varve::field;
use varve::open::packed;
use varve::setup::{Setup, TAIL, WIDTH};
use varve::tree;
use varve::wire::{CAPSULE, Digest, same};
use zeroize::Zeroizing;

/// The bytes of a sealed message.
pub const SEALED: usize = CAPSULE + 32 + 32;
const VECTOR_BYTES: usize = CAPSULE - 32;

/// The key of one view.
#[derive(Clone)]
pub struct Key {
    /// The name of the session, and so of the epoch.
    sid: Digest,
    run: Digest,
    view: usize,
    /// The encapsulation key.
    pub ek: Vec<u8>,
    /// The packed secret less the tail.
    pub offset: Vec<u16>,
}

/// The leaf of a keyed view: the key and the offset, or nothing if the view has no key.
pub fn leaf(key: &Option<Key>) -> Vec<u8> {
    let mut out = Vec::new();
    if let Some(key) = key {
        out.extend_from_slice(&key.ek);
        field::pack(&key.offset, &mut out);
    }
    out
}

/// The keys of all keyed views.
pub struct Keys {
    sid: Digest,
    run: Digest,
    /// The keys by rank.
    pub keys: Vec<Option<Key>>,
    tree: Vec<Digest>,
}

impl Keys {
    pub(crate) fn new(setup: &Setup, run: Digest, keys: Vec<Option<Key>>) -> Keys {
        let mut leaves = Vec::new();
        for rank in 0..keys.len() {
            leaves.push(hash::key_leaf(&run, setup.plan.keyed(rank), &leaf(&keys[rank])));
        }
        Keys { sid: setup.sid, run, keys, tree: tree::build(&leaves) }
    }

    /// The root, which binds the session.
    pub fn root(&self) -> Digest {
        hash::keys_root(&self.sid, &self.run, &self.tree[1])
    }

    /// The path of the keyed view of this rank. It is empty if there is no such view.
    pub fn path(&self, rank: usize) -> Vec<Digest> {
        if rank >= self.keys.len() {
            return Vec::new();
        }
        tree::path(&self.tree, rank)
    }

    /// The top of the tree, which stands as the path of a view that is not keyed.
    pub fn top(&self) -> Digest {
        self.tree[1]
    }
}

/// That a view which is not keyed has no key, if the root is one of this setup.
fn unkeyed(
    setup: &Setup,
    keys_root: &Digest,
    run: &Digest,
    leaf: &[u8],
    path: &[Digest],
) -> Option<Option<Key>> {
    if leaf.is_empty() && path.len() == 1 && hash::keys_root(&setup.sid, run, &path[0]) == *keys_root {
        Some(None)
    } else {
        None
    }
}

/// What a leaf says, if its path leads to the root: the key of the view, or that it has none. A view that is not
/// keyed has none. It comes with no leaf and with the top of the tree as its path, so that a setup with another
/// plan gives no verdict.
pub fn from_path(
    setup: &Setup,
    keys_root: &Digest,
    run: &Digest,
    view: u64,
    leaf: &[u8],
    path: &[Digest],
) -> Option<Option<Key>> {
    if view > setup.plan.views as u64 {
        return unkeyed(setup, keys_root, run, leaf, path);
    }
    let view = view as usize;
    let rank = match setup.plan.rank(view) {
        Some(rank) => rank,
        None => return unkeyed(setup, keys_root, run, leaf, path),
    };
    let top = tree::climb(setup.plan.count, rank, hash::key_leaf(run, view, leaf), path)?;
    if hash::keys_root(&setup.sid, run, &top) != *keys_root {
        return None;
    }
    if leaf.is_empty() {
        return Some(None);
    }
    if leaf.len() < CAPSULE || !ext::kem_key_valid(&leaf[..CAPSULE]) {
        return None;
    }
    let offset = field::unpack(&leaf[CAPSULE..], TAIL)?;
    Some(Some(Key { sid: setup.sid, run: *run, view, ek: leaf[..CAPSULE].to_vec(), offset }))
}

impl Key {
    pub(crate) fn new(
        sid: Digest,
        run: Digest,
        view: usize,
        vector: &[u16],
        rho: &[u8; 32],
        offset: &[u16],
    ) -> Key {
        let mut ek = packed(vector);
        ek.extend_from_slice(rho);
        Key { sid, run, view, ek, offset: offset.to_vec() }
    }

    /// Whether the key is one of this setup, for a view past this one.
    fn serves(&self, setup: &Setup, open_up_to: u64) -> bool {
        same(&self.sid, &setup.sid) && self.view as u64 > open_up_to
    }

    fn wrap(&self, label: &[u8], message: &[u8; 32], capsule: &[u8], shared: &[u8; 32]) -> Vec<u8> {
        ct::wiped!(16384, {
            let tag = hash::tag(&self.run, self.view, shared, label, capsule, message);
            let mut out = capsule.to_vec();
            out.extend_from_slice(&tag);
            out.extend_from_slice(&masked(shared, &tag, message));
            out
        })
    }

    /// Seals a message on fresh coins. The caller gives the setup of the running or the next epoch, and the highest
    /// view of that epoch that may be open. It refuses a key of another setup, and a view up to that one.
    pub fn seal(
        &self,
        setup: &Setup,
        label: &[u8],
        message: &[u8; 32],
        open_up_to: u64,
        coins: &[u8; 32],
    ) -> Option<Vec<u8>> {
        ct::wiped!(16384, {
            if !self.serves(setup, open_up_to) {
                return None;
            }
            let (capsule, shared) = ext::encapsulate(&self.ek, coins)?;
            Some(self.wrap(label, message, &capsule, &shared))
        })
    }

    /// The same on the output of any ML-KEM.Encaps on ek.
    pub fn seal_with(
        &self,
        setup: &Setup,
        label: &[u8],
        message: &[u8; 32],
        open_up_to: u64,
        capsule: &[u8],
        shared: &[u8; 32],
    ) -> Option<Vec<u8>> {
        if self.serves(setup, open_up_to) { Some(self.wrap(label, message, capsule, shared)) } else { None }
    }

    /// The packed secret, from the value P_u(0) that the votes on the view open.
    pub fn released(&self, value: &[u16]) -> Option<Vec<u16>> {
        if value.len() != WIDTH + TAIL {
            return None;
        }
        let mut out = self.offset.clone();
        field::add_assign(&mut out, &value[WIDTH..]);
        Some(out)
    }

    /// The decapsulation key, if the candidate is the packed form of a short s with t - A s short. The candidate
    /// may come from anyone.
    pub fn open(&self, candidate: &[u16]) -> Option<Opened> {
        ct::wiped!(16384, {
            let mut s = secret::unpack(candidate)?;
            ring::ntt(&mut s);
            let mut e = field::unpack(&self.ek[..VECTOR_BYTES], VECTOR)?;
            field::sub_assign(&mut e, &ring::matrix_times(&self.ek[VECTOR_BYTES..], &s));
            ring::inverse_ntt(&mut e);
            if !secret::short(&e) {
                return None;
            }
            let mut dk = packed(&s);
            dk.extend_from_slice(&self.ek);
            dk.extend_from_slice(&hash::key_hash(&self.ek));
            dk.extend_from_slice(&hash::reject(&self.run, self.view, &packed(candidate)));
            Some(Opened { key: self.clone(), dk })
        })
    }
}

fn masked(shared: &[u8; 32], tag: &[u8], message: &[u8]) -> [u8; 32] {
    let mut out = hash::mask(shared, tag);
    for i in 0..32 {
        out[i] ^= message[i];
    }
    out
}

/// The key of a view that has opened. Nothing in it is secret.
pub struct Opened {
    key: Key,
    /// The decapsulation key in the expanded form of FIPS 203.
    pub dk: Vec<u8>,
}

impl Opened {
    /// The message, or None for a refusal. All readers give the same verdict.
    pub fn unseal(&self, label: &[u8], sealed: &[u8]) -> Option<[u8; 32]> {
        ct::wiped!(16384, {
            if sealed.len() != SEALED {
                return None;
            }
            let (capsule, tag) = (&sealed[..CAPSULE], &sealed[CAPSULE..CAPSULE + 32]);
            let shared: Zeroizing<[u8; 32]> = ext::decapsulate(&self.dk, capsule)?;
            let message = masked(&shared, tag, &sealed[CAPSULE + 32..]);
            let expected = hash::tag(&self.key.run, self.key.view, &shared, label, capsule, &message);
            if same(&expected, tag) { Some(message) } else { None }
        })
    }
}
