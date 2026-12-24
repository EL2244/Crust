//! The stored form of a key: one string that holds the public data, all secrets of a holder or a helper and a hash
//! of the key's image, closed by a MAC on all that stands before it, under a guard key that the host keeps apart. It
//! stops slips, faults at rest, changes by a writer who lacks the guard and a load by a build with another image, and
//! not a host that edits a string and seals it again.
use crate::extension::{Ext, F11};
use crate::hash::{Digest, short};
use crate::image::image;
use crate::key::{HelperKey, HolderKey, N1, N2, Public, V_LEN};
use crate::wire::same;
use alloc::vec::Vec;
use zeroize::{Zeroize, Zeroizing};

/// The first byte of a stored key.
const VERSION: u8 = 1;
/// The second byte: the role.
const HOLDER: u8 = 1;
const HELPER: u8 = 2;
/// Where kid, the shape, rho and t begin, after version, role and number.
const KID: usize = 6;
const SHAPE: usize = KID + 64;
const RHO: usize = SHAPE + 24;
const T: usize = RHO + 32;
/// Bytes of the public part.
const HEAD: usize = T + 3 * N2;
/// Bytes of an element of F.
const ELEMENT: usize = 33;
/// Bytes of the hash of the image and of the MAC.
const TAIL: usize = 64;

/// Bytes of a holder's stored key.
pub fn holder_len(public: &Public) -> usize {
    let elements = 256 * public.holders + V_LEN;
    HEAD + 3 * N1 + ELEMENT * elements + 32 * (public.holders + public.helpers) + TAIL
}

/// Bytes of a helper's stored key.
pub fn helper_len(public: &Public) -> usize {
    HEAD + ELEMENT * V_LEN * public.holders + 32 * (public.holders + public.helpers) + TAIL
}

fn put_number(value: usize, out: &mut Vec<u8>) {
    for i in 0..4 {
        out.push((value >> (8 * i)) as u8);
    }
}

/// A public number of four bytes.
fn get_number(bytes: &[u8], at: usize) -> usize {
    let mut value = 0;
    for i in 0..4 {
        value |= (ct::open(bytes[at + i]) as usize) << (8 * i);
    }
    value
}

fn put_values(values: &[u32], out: &mut Vec<u8>) {
    for i in 0..values.len() {
        out.push(values[i] as u8);
        out.push((values[i] >> 8) as u8);
        out.push((values[i] >> 16) as u8);
    }
}

fn get_value(bytes: &[u8], at: usize) -> u32 {
    bytes[at] as u32 | (bytes[at + 1] as u32) << 8 | (bytes[at + 2] as u32) << 16
}

fn get_values(bytes: &[u8], at: usize, count: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        out.push(get_value(bytes, at + 3 * i));
    }
    out
}

fn put_elements(elements: &[F11], out: &mut Vec<u8>) {
    for p in 0..elements.len() {
        put_values(&elements[p].0, out);
    }
}

fn get_element(bytes: &[u8], at: usize) -> F11 {
    let mut out = [0; 11];
    for i in 0..11 {
        out[i] = get_value(bytes, at + 3 * i);
    }
    Ext(out)
}

fn get_elements(bytes: &[u8], at: usize, count: usize) -> Vec<F11> {
    let mut out = Vec::with_capacity(count);
    for p in 0..count {
        out.push(get_element(bytes, at + ELEMENT * p));
    }
    out
}

fn put_lists(lists: &[Vec<F11>], out: &mut Vec<u8>) {
    for i in 0..lists.len() {
        put_elements(&lists[i], out);
    }
}

fn get_lists(bytes: &[u8], at: usize, lists: usize, count: usize) -> Vec<Vec<F11>> {
    let mut out = Vec::with_capacity(lists);
    for i in 0..lists {
        out.push(get_elements(bytes, at + ELEMENT * count * i, count));
    }
    out
}

fn put_keys(keys: &[[u8; 32]], out: &mut Vec<u8>) {
    for i in 0..keys.len() {
        out.extend_from_slice(&keys[i]);
    }
}

fn get_keys(bytes: &[u8], at: usize, count: usize) -> Vec<[u8; 32]> {
    let mut out = alloc::vec![[0; 32]; count];
    for i in 0..count {
        out[i].copy_from_slice(&bytes[at + 32 * i..at + 32 * i + 32]);
    }
    out
}

/// Appends version, role, number and the public data.
fn put_head(public: &Public, role: u8, me: usize, out: &mut Vec<u8>) {
    out.push(VERSION);
    out.push(role);
    put_number(me, out);
    out.extend_from_slice(&public.kid);
    let shape = public.shape();
    for i in 0..6 {
        put_number(shape[i], out);
    }
    out.extend_from_slice(&public.rho);
    put_values(&public.t, out);
}

/// The short hash of the image that this build forms.
fn mark(public: &Public) -> [u8; 32] {
    short(b"gyre-helped/image", &[&image(public)])
}

/// Appends the hash of the image, and then the MAC on all that stands.
fn close(guard: &[u8; 32], public: &Public, out: &mut Vec<u8>) {
    out.extend_from_slice(&mark(public));
    let mut seal = short(b"gyre-helped/stored", &[guard, out]);
    out.extend_from_slice(&seal);
    seal.zeroize();
}

/// Whether the last 32 bytes are the MAC on those before them.
fn closed(guard: &[u8; 32], bytes: &[u8]) -> bool {
    let body = bytes.len() - 32;
    let mut due = short(b"gyre-helped/stored", &[guard, &bytes[..body]]);
    let ok = same(&due, &bytes[body..]);
    due.zeroize();
    ok
}

/// The public data of a closed string, if it names this role, number and kid and holds the hash of the image that
/// this build forms. The MAC comes first, since the head of a damaged string may hold secret bytes.
fn get_head(guard: &[u8; 32], bytes: &[u8], role: u8, me: usize, kid: &Digest) -> Option<Public> {
    if bytes.len() < HEAD + TAIL || !closed(guard, bytes) {
        return None;
    }
    ct::open_slice(&bytes[..HEAD]);
    if bytes[0] != VERSION || bytes[1] != role || get_number(bytes, 2) != me || !same(&bytes[KID..SHAPE], kid)
    {
        return None;
    }
    let mut shape = [0; 6];
    for i in 0..6 {
        shape[i] = get_number(bytes, SHAPE + 4 * i);
    }
    let mut rho = [0; 32];
    rho.copy_from_slice(&bytes[RHO..T]);
    let public = Public::new(&rho, &get_values(bytes, T, N2), kid, shape)?;
    let tail = bytes.len() - TAIL;
    if same(&mark(&public), &bytes[tail..tail + 32]) { Some(public) } else { None }
}

impl HolderKey {
    /// The string that the caller stores, right after key generation. It holds all secrets of the key. None if the
    /// key serves other public data.
    pub fn store(&self, public: &Public, guard: &[u8; 32]) -> Option<Zeroizing<Vec<u8>>> {
        ct::wiped!(crate::STACK, {
            if !self.serves(public) {
                return None;
            }
            let mut out = Zeroizing::new(Vec::with_capacity(holder_len(public)));
            put_head(public, HOLDER, self.me, &mut out);
            put_values(&self.s1, &mut out);
            put_lists(&self.sigma, &mut out);
            put_elements(&self.k, &mut out);
            put_keys(&self.holders, &mut out);
            put_keys(&self.helpers, &mut out);
            close(guard, public, &mut out);
            Some(out)
        })
    }

    /// The key of holder me under kid with its public data. None unless MAC, names, image, length and ranges
    /// hold.
    pub fn load(guard: &[u8; 32], kid: &Digest, me: usize, bytes: &[u8]) -> Option<(Public, HolderKey)> {
        ct::wiped!(crate::KEYGEN_STACK, {
            let public = get_head(guard, bytes, HOLDER, me, kid)?;
            if bytes.len() != holder_len(&public) {
                return None;
            }
            let (n, at) = (public.holders, HEAD + 3 * N1);
            let own = at + ELEMENT * 256 * n;
            let pairs = own + ELEMENT * V_LEN;
            let s1 = get_values(bytes, HEAD, N1);
            let sigma = get_lists(bytes, at, n, 256);
            let k = get_elements(bytes, own, V_LEN);
            let holders = get_keys(bytes, pairs, n);
            let helpers = get_keys(bytes, pairs + 32 * n, public.helpers);
            let key = HolderKey::new(&public, me, s1, sigma, k, holders, helpers)?;
            Some((public, key))
        })
    }
}

impl HelperKey {
    /// The string that the caller stores, right after key generation. It holds all secrets of the key. None if the
    /// key serves other public data.
    pub fn store(&self, public: &Public, guard: &[u8; 32]) -> Option<Zeroizing<Vec<u8>>> {
        ct::wiped!(crate::STACK, {
            if !self.serves(public) {
                return None;
            }
            let mut out = Zeroizing::new(Vec::with_capacity(helper_len(public)));
            put_head(public, HELPER, self.me, &mut out);
            put_lists(&self.k, &mut out);
            put_keys(&self.holders, &mut out);
            put_keys(&self.peers, &mut out);
            close(guard, public, &mut out);
            Some(out)
        })
    }

    /// The key of helper me under kid with its public data. None unless MAC, names, image, length and ranges
    /// hold.
    pub fn load(guard: &[u8; 32], kid: &Digest, me: usize, bytes: &[u8]) -> Option<(Public, HelperKey)> {
        ct::wiped!(crate::KEYGEN_STACK, {
            let public = get_head(guard, bytes, HELPER, me, kid)?;
            if bytes.len() != helper_len(&public) {
                return None;
            }
            let n = public.holders;
            let pairs = HEAD + ELEMENT * V_LEN * n;
            let k = get_lists(bytes, HEAD, n, V_LEN);
            let holders = get_keys(bytes, pairs, n);
            let peers = get_keys(bytes, pairs + 32 * n, public.helpers);
            let key = HelperKey::new(&public, me, k, holders, peers)?;
            Some((public, key))
        })
    }
}
