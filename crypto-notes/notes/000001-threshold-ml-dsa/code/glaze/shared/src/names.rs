//! The public names and hashes that signers and the coordinator compute alike.
pub mod bound;

use crate::Abort;
use crate::engine::Coins;
use crate::engine::Layout;
use crate::field::Fe;
use crate::hash;
use crate::hash::Digest;
use crate::hash::number;
use crate::params::Derived;
use crate::params::FOLD;
use crate::params::KAPPA;
use crate::params::KAPPA_SIZE;
use crate::params::Row;
use crate::params::SIZES;
use crate::tree;
use crate::wire;
use mldsa::keccak::Stream;
use mldsa::ring;
use mldsa::ring::Poly;
use zeroize::Zeroize;

/// Cells of one commitment.
pub const CELLS: usize = 6 * 256;
/// Bytes of the cells of one attempt, at 10 bits each.
pub const CELL_BYTES: usize = CELLS * 10 / 8;
/// Bytes of a response, at 23 bits a coefficient.
pub const RESPONSE: usize = 5 * 256 * 23 / 8;
/// Bytes of sd.
pub const SD: usize = 48;
/// Bytes of a commitment hash.
pub const HASH: usize = 48;
/// The sizes of the coefficients of kappa.
pub const KAPPA_SIZES: [u8; KAPPA] = [KAPPA_SIZE; KAPPA];

/// The turns that a pool uses.
pub fn turns(row: &Row, layout: Layout) -> usize {
    if layout.blocks < row.turns() { layout.blocks } else { row.turns() }
}

/// The number of a place among the active signers of a turn, if it is active.
pub fn slot(row: &Row, turn: usize, place: usize) -> Option<usize> {
    let s = (place + row.t - turn) % row.t;
    if s < row.active { Some(s) } else { None }
}

/// The request of Name: the signer set, the blocks and the attempts of a block.
pub fn request(set: &[usize], layout: Layout) -> Vec<u8> {
    let mut out = Vec::with_capacity(2 * set.len() + 4);
    for p in 0..set.len() {
        out.extend_from_slice(&number(set[p]));
    }
    out.extend_from_slice(&number(layout.blocks));
    out.extend_from_slice(&number(layout.attempts));
    out
}

/// pid, from the key's identifier, the request and the list of fresh bytes.
pub fn pool(kid: &Digest, request: &[u8], list: &[u8]) -> Digest {
    hash::digest("pingo/pool", &[kid, request, list])
}

/// A digest and up to three numbers, as the input of a stream or the name of a tree.
pub fn input(digest: &Digest, numbers: &[usize]) -> Vec<u8> {
    let mut out = digest.to_vec();
    for i in 0..numbers.len() {
        out.extend_from_slice(&number(numbers[i]));
    }
    out
}

/// Bytes of one masked kappa.
pub fn kappa_len(d: &Derived) -> usize {
    wire::masked_len(&KAPPA_SIZES, d.extra)
}

/// What one signer sent in Roots.
pub struct Roots {
    /// Its masked kappa for each turn, empty where it is idle.
    pub kappa: Vec<Vec<i128>>,
    /// Its root for each block, zero where it is idle.
    pub roots: Vec<Digest>,
}

/// Bytes that the signer at a place sends in Roots.
pub fn roots_len(d: &Derived, layout: Layout, place: usize) -> usize {
    let mut out = 0;
    for turn in 0..turns(&d.row, layout) {
        out += if slot(&d.row, turn, place).is_some() { kappa_len(d) } else { 0 };
    }
    for b in 0..layout.blocks {
        out += if slot(&d.row, b % d.row.turns(), place).is_some() { 64 } else { 0 };
    }
    out
}

/// Reads what the signer at a place sent in Roots.
pub fn read_roots(d: &Derived, layout: Layout, place: usize, bytes: &[u8]) -> Result<Roots, Abort> {
    let mut r = wire::Reader::new(bytes);
    let kappa = read_kappa(d, layout, place, &mut r)?;
    let roots = read_tops(d, layout, place, &mut r)?;
    r.done()?;
    Ok(Roots { kappa, roots })
}

/// The masked kappa of each turn.
fn read_kappa(
    d: &Derived,
    layout: Layout,
    place: usize,
    r: &mut wire::Reader,
) -> Result<Vec<Vec<i128>>, Abort> {
    let mut kappa = Vec::new();
    for turn in 0..turns(&d.row, layout) {
        kappa.push(match slot(&d.row, turn, place) {
            Some(_) => wire::unpack_masked(r.take(kappa_len(d))?, &KAPPA_SIZES, d.extra)?,
            None => Vec::new(),
        });
    }
    Ok(kappa)
}

/// The root of each block.
fn read_tops(d: &Derived, layout: Layout, place: usize, r: &mut wire::Reader) -> Result<Vec<Digest>, Abort> {
    let mut roots = Vec::with_capacity(layout.blocks);
    for b in 0..layout.blocks {
        roots.push(match slot(&d.row, b % d.row.turns(), place) {
            Some(_) => r.array::<64>()?,
            None => [0; 64],
        });
    }
    Ok(roots)
}

/// lst, from pid and the messages of Roots by place.
pub fn list(pid: &Digest, messages: &[Vec<u8>]) -> Digest {
    let mut out = [0u8; 64];
    hash::xof_two("pingo/list", &[pid], messages).squeeze(&mut out);
    out
}

/// The pool's tr, from lst, the coins and the coefficients of the toss.
pub fn turn(lst: &Digest, coins: &Coins, coefficients: &[u8]) -> Digest {
    let mut masked = Vec::with_capacity(2 * coins.masked.len());
    for k in 0..coins.masked.len() {
        masked.extend_from_slice(&coins.masked[k].to_le_bytes());
    }
    hash::digest("pingo/turn", &[lst, &coins.digest, &masked, coefficients])
}

/// A leaf. name is (pid, block, party). masked holds the masked direction, u and, under late binding, radii.
pub fn leaf(name: &[u8], k: usize, salt: &[u8; 32], masked: &[i128]) -> Digest {
    let mut values = Vec::with_capacity(16 * masked.len());
    for i in 0..masked.len() {
        values.extend_from_slice(&masked[i].to_le_bytes());
    }
    let out = hash::digest("pingo/leaf", &[name, &number(k), salt, &values]);
    values.zeroize();
    out
}

/// cm and the pad of the cells of a block, from sd. name is (pid, block, party), then tr in the bound form.
pub fn commit(name: &[u8], sd: &[u8; SD], attempts: usize) -> (Digest, Vec<u32>) {
    let mut s = hash::xof("pingo/commit", &[name, sd]);
    let (mut cm, mut bytes) = ([0u8; 64], vec![0u8; attempts * CELL_BYTES]);
    s.squeeze(&mut cm);
    s.squeeze(&mut bytes);
    let mut pad = Vec::with_capacity(attempts * CELLS);
    for i in 0..bytes.len() / 5 {
        let mut word = 0u64;
        for j in 0..5 {
            word |= (bytes[5 * i + j] as u64) << (8 * j);
        }
        for j in 0..4 {
            pad.push((word >> (10 * j)) as u32 & 1023);
        }
    }
    bytes.zeroize();
    (cm, pad)
}

/// The digest of a padded sum.
pub fn sum(pid: &Digest, b: usize, padded: &[u8]) -> Digest {
    hash::digest("pingo/sum", &[pid, &number(b), padded])
}

/// The content of a block.
pub fn content(tr: &Digest, b: usize, mu: &Digest, cms: &[u8], sum: &Digest) -> Digest {
    hash::digest("pingo/content", &[tr, &number(b), mu, cms, sum])
}

/// Adds to sd, or takes from it, the cover that the gate of another signer gives for an active one.
pub fn cover(ct: &Digest, idle: usize, keeper: usize, gate: &[u8], sd: &mut [u8; SD]) {
    let c = hash::bytes::<SD>("pingo/cover", &[ct, &number(idle), &number(keeper), gate]);
    for i in 0..SD {
        sd[i] ^= c[i];
    }
}

/// The summed cells of each attempt of a block, once each sd has opened its cm. parties lists the active ones.
pub fn open(
    pid: &Digest,
    b: usize,
    parties: &[usize],
    cms: &[u8],
    padded: &[u8],
    sds: &[[u8; SD]],
) -> Result<Vec<[u16; 256]>, Abort> {
    let attempts = padded.len() / CELL_BYTES;
    let mut cells = wire::unpack(padded, 10, attempts * CELLS)?;
    for a in 0..parties.len() {
        let (cm, pad) = commit(&input(pid, &[b, parties[a]]), &sds[a], attempts);
        if cm[..] != cms[64 * a..64 * a + 64] {
            return Err(Abort::Test);
        }
        for x in 0..cells.len() {
            cells[x] = cells[x].wrapping_sub(pad[x]) & 1023;
        }
    }
    let mut out = vec![[0u16; 256]; cells.len() / 256];
    for x in 0..cells.len() {
        out[x / 256][x % 256] = cells[x] as u16;
    }
    Ok(out)
}

/// Whether a masked coin and the listed scores sum to a value of the window.
pub fn passes(d: &Derived, coin: u16, scores: &[u16]) -> bool {
    let mut v = coin as u32;
    for a in 0..scores.len() {
        v += scores[a] as u32;
    }
    d.in_window(v)
}

/// Bytes of a proof: salt, path, masked entries and folding.
pub fn proof_len(d: &Derived, layout: Layout) -> usize {
    32 + 64 * tree::depth(layout.attempts) + wire::masked_len(&SIZES, d.extra) + 32 * FOLD
}

/// The name of a proof. name is the input (pid, block, party).
pub fn statement(name: &[u8], ct: &Digest, k: usize, hash: &[u8]) -> Vec<u8> {
    let mut out = name.to_vec();
    out.extend_from_slice(ct);
    out.extend_from_slice(&number(k));
    out.extend_from_slice(hash);
    out
}

/// The view and the weight of each proof. call holds the attempt, the commitment hash and the scores, as sent.
pub fn view(ct: &Digest, call: &[u8], proofs: &[Vec<u8>]) -> (Digest, Vec<Fe>) {
    let mut s = hash::xof_two("pingo/view", &[ct, call], proofs);
    let mut vw = [0u8; 64];
    s.squeeze(&mut vw);
    let mut weights = Vec::with_capacity(proofs.len());
    for _ in 0..proofs.len() {
        weights.push(hash::field(&mut s));
    }
    (vw, weights)
}

/// Adds to z, or takes from it, a vector modulo q whose values are 80 bits of a stream each.
pub fn shift(s: &mut Stream, up: bool, z: &mut [Poly]) {
    let high = ring::reduce(1 << 40);
    let mut bytes = [0u8; 2560];
    for l in 0..z.len() {
        s.squeeze(&mut bytes);
        for i in 0..256 {
            let (mut x, mut y) = (0u64, 0u64);
            for j in 0..5 {
                x |= (bytes[10 * i + j] as u64) << (8 * j);
                y |= (bytes[10 * i + 5 + j] as u64) << (8 * j);
            }
            let m = ring::add(ring::mul(ring::reduce(y), high), ring::reduce(x));
            z[l][i] = if up { ring::add(z[l][i], m) } else { ring::sub(z[l][i], m) };
        }
    }
    bytes.zeroize();
}

/// The stream of a keeper's lock.
pub fn lock(vw: &Digest, keeper: usize, key: &Fe) -> Stream {
    hash::xof("pingo/lock", &[vw, &number(keeper), &key.encode()])
}

/// The challenge of a commitment hash, modulo q and as integers.
pub fn challenge(hash: &[u8]) -> (Poly, [i64; 256]) {
    let c = mldsa::sample::challenge(crate::params::FORMAT.set(), hash);
    let mut out = [0i64; 256];
    for i in 0..256 {
        out[i] = ring::centre(c[i]) as i64;
    }
    (c, out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_view_reads_content_call_and_each_proof() {
        let view = |ct, call: &[u8], p: &[&[u8]; 2]| view(ct, call, &p.map(|x| x.to_vec()));
        let one = view(&[0; 64], b"call", &[b"a", b"b"]);
        assert_eq!(one, view(&[0; 64], b"call", &[b"a", b"b"]));
        let others = [
            view(&[1; 64], b"call", &[b"a", b"b"]),
            view(&[0; 64], b"calm", &[b"a", b"b"]),
            view(&[0; 64], b"call", &[b"c", b"b"]),
            view(&[0; 64], b"call", &[b"a", b"c"]),
            view(&[0; 64], b"call", &[b"b", b"a"]),
            view(&[0; 64], b"calla", &[b"", b"b"]),
        ];
        assert!(others.iter().all(|x| x.0 != one.0 && x.1[0] != one.1[0] && x.1[1] != one.1[1]));
    }
}
