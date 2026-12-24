//! The strings that signers and the coordinator both form: packings, pads, the tree of padded sums and the digests
//! that bind a block.
use crate::keys::Group;
use glaze::draw::Draw;
use glaze_proof::Fp;
use glaze_proof::pack;
use mldsa::keccak::Xof;

/// A digest of 64 bytes.
pub type Digest = [u8; 64];
/// Bytes at the head of a request: the first 8 bytes of the pool's name and the block (4).
pub const HEAD: usize = 12;
/// Bytes of a share of a link.
pub const LINK: usize = 22;
/// Bits of a coefficient of a response.
pub const RESPONSE_BITS: u32 = 20;

/// The digest of a list of strings under a label.
pub fn digest(label: &str, parts: &[&[u8]]) -> Digest {
    let mut out = [0u8; 64];
    Draw::new(label, parts).fill(&mut out);
    out
}

/// The head of a request.
pub fn head(sid: &Digest, block: usize) -> Vec<u8> {
    let mut out = sid[..8].to_vec();
    out.extend_from_slice(&(block as u32).to_le_bytes());
    out
}

/// Bytes of the cells of one attempt.
pub fn cells_bytes(g: &Group) -> usize {
    g.row.core.format.k() * 32 * g.row.core.cell_bits as usize
}

/// Bytes of a response.
pub fn response_bytes(g: &Group) -> usize {
    g.row.core.format.l() * 32 * RESPONSE_BITS as usize
}

/// Bytes of the seed of a block's pads, with the root of the radii in the late form.
pub fn seed_bytes(g: &Group) -> usize {
    g.row.form.secret() + crate::late::root_bytes(g)
}

/// Bytes of a commitment hash.
pub fn hash_bytes(g: &Group) -> usize {
    g.row.core.format.set().params().hash
}

/// Packs values below 2^bits, lowest bits first.
pub fn pack_bits(vals: &[u32], bits: u32, out: &mut Vec<u8>) {
    let (mut acc, mut n) = (0u64, 0u32);
    for i in 0..vals.len() {
        acc |= (vals[i] as u64) << n;
        n += bits;
        while n >= 8 {
            out.push(acc as u8);
            acc >>= 8;
            n -= 8;
        }
    }
    if n > 0 {
        out.push(acc as u8);
    }
}

/// Unpacks count values that fill the bytes exactly, or gives None.
pub fn unpack_bits(b: &[u8], bits: u32, count: usize) -> Option<Vec<u32>> {
    if 8 * b.len() != count * bits as usize {
        return None;
    }
    let mut out = Vec::with_capacity(count);
    let (mut acc, mut n, mut at) = (0u64, 0u32, 0);
    for _ in 0..count {
        while n < bits {
            acc |= (b[at] as u64) << n;
            at += 1;
            n += 8;
        }
        out.push((acc & ((1u64 << bits) - 1)) as u32);
        acc >>= bits;
        n -= bits;
    }
    Some(out)
}

/// Field elements at 44 bits each.
pub fn put_fps(x: &[Fp]) -> Vec<u8> {
    let mut w = crate::argument::Writer::new(pack::fp_bytes(x.len()));
    w.fps(x);
    w.finish()
}

/// Exactly n field elements below P, with zero bits after the last.
pub fn get_fps(b: &[u8], n: usize) -> Option<Vec<Fp>> {
    let mut r = pack::Reader::new(b);
    let x = r.fps(n);
    if r.end() { Some(x) } else { None }
}

/// n strings of K bytes that fill b.
pub fn arrays<const K: usize>(b: &[u8]) -> Vec<[u8; K]> {
    let mut out = Vec::with_capacity(b.len() / K);
    for i in 0..b.len() / K {
        let mut a = [0u8; K];
        a.copy_from_slice(&b[i * K..(i + 1) * K]);
        out.push(a);
    }
    out
}

/// The pad of the cells of attempt k of a block: count values below 2^bits.
pub fn cell_pad(context: &[u8], seed: &[u8], k: usize, count: usize, bits: u32) -> Vec<u16> {
    let mut d = Draw::new("glaze-joined/cell-pad", &[context, seed, &(k as u16).to_le_bytes()]);
    let mut b = zeroize::Zeroizing::new(vec![0u8; 2 * count]);
    d.fill(&mut b);
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        out.push(u16::from_le_bytes([b[2 * i], b[2 * i + 1]]) & ((1u16 << bits) - 1));
    }
    out
}

/// The commitment to the seed of a block's pads.
pub fn pad_commit(context: &[u8], seed: &[u8]) -> Digest {
    digest("glaze-joined/pad-commit", &[context, seed])
}

/// The leaf of the padded sum of attempt k.
pub fn sum_leaf(sid: &Digest, block: usize, k: usize, sum: &[u8]) -> Digest {
    digest("glaze-joined/sum-leaf", &[sid, &(block as u32).to_le_bytes(), &(k as u16).to_le_bytes(), sum])
}

fn sum_node(left: &Digest, right: &Digest) -> Digest {
    Xof::labelled(b"glaze-joined/sum-tree").with(left).with(right).digest64()
}

/// The levels of the tree over the leaves of the padded sums, padded with zero digests to a power of two.
pub fn sum_tree(leaves: &[Digest]) -> Vec<Vec<Digest>> {
    let mut level = leaves.to_vec();
    level.resize(1 << crate::blocks::depth(leaves.len()), [0u8; 64]);
    let mut levels = Vec::new();
    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len() / 2);
        for j in 0..level.len() / 2 {
            next.push(sum_node(&level[2 * j], &level[2 * j + 1]));
        }
        levels.push(level);
        level = next;
    }
    levels.push(level);
    levels
}

/// The root that the leaf at place k leads to with these siblings.
pub fn sum_root(leaf: &Digest, k: usize, path: &[Digest]) -> Digest {
    let (mut h, mut at) = (*leaf, k);
    for j in 0..path.len() {
        h = if at % 2 == 0 { sum_node(&h, &path[j]) } else { sum_node(&path[j], &h) };
        at /= 2;
    }
    h
}

/// The digest that Reveal binds: the commitments to the pads, in the order of the set, and the root of the sums.
pub fn bound(cms: &[Digest], root: &Digest) -> Digest {
    let mut x = Xof::labelled(b"glaze-joined/pads-listed");
    for i in 0..cms.len() {
        x.absorb_string(&cms[i]);
    }
    digest("glaze-joined/bound", &[&x.digest64(), root])
}

/// The opened sum of cells of attempt k: the padded sum less the pad of each member. The seeds stand in a row.
pub fn open_sum(
    g: &Group,
    sid: &Digest,
    set: &[usize],
    block: usize,
    k: usize,
    sum: &[u8],
    seeds: &[u8],
) -> Option<Vec<[u16; 256]>> {
    let (rows, bits, size) = (g.row.core.format.k(), g.row.core.cell_bits, seed_bytes(g));
    let vals = unpack_bits(sum, bits, rows * 256)?;
    if seeds.len() != size * set.len() {
        return None;
    }
    let mut cells = vec![[0u16; 256]; rows];
    for x in 0..rows * 256 {
        cells[x / 256][x % 256] = vals[x] as u16;
    }
    for l in 0..set.len() {
        let context = crate::toss::context(sid, set[l], block as u32);
        let pad = cell_pad(&context, &seeds[size * l..size * (l + 1)], k, rows * 256, bits);
        for x in 0..rows * 256 {
            cells[x / 256][x % 256] = cells[x / 256][x % 256].wrapping_sub(pad[x]) & ((1u16 << bits) - 1);
        }
    }
    Some(cells)
}

/// Whether the sum of the sent scores lies in the window.
pub fn in_window(g: &Group, scores: &[Fp]) -> bool {
    let mut v = Fp::ZERO;
    for i in 0..scores.len() {
        v += scores[i];
    }
    let (x, d) = (v.to_u64() as i64, &g.follows.score);
    x >= d.level && x < d.level + d.window
}

/// The challenge of a commitment hash, with entries in {-1, 0, 1}.
pub fn challenge(g: &Group, c_tilde: &[u8]) -> [i64; 256] {
    let c = mldsa::sample::challenge(g.row.core.format.set(), c_tilde);
    let mut out = [0i64; 256];
    for i in 0..256 {
        out[i] = mldsa::ring::centre(c[i]) as i64;
    }
    out
}

/// Arithmetic modulo the prime of the responses, 2^20 - 3, in fixed time.
pub mod prime {
    use crate::rows::RESPONSE_PRIME;
    use core::hint::black_box;

    const P: u64 = RESPONSE_PRIME as u64;
    const LOW: u64 = (1 << 20) - 1;

    /// x modulo the prime: 2^20 is 3, three folds bring x below twice the prime, and one subtraction follows.
    pub fn reduce(x: u64) -> u32 {
        let a = 3 * (x >> 20) + (x & LOW);
        let b = 3 * (a >> 20) + (a & LOW);
        let c = 3 * (b >> 20) + (b & LOW);
        let (less, borrow) = c.overflowing_sub(P);
        less.wrapping_add(P & black_box(borrow as u64).wrapping_neg()) as u32
    }

    /// The same for a signed x of size below 2^61.
    pub fn reduce_signed(x: i64) -> u32 {
        reduce(x.wrapping_add((P << 42) as i64) as u64)
    }

    /// a b modulo the prime.
    pub fn mul(a: u32, b: u32) -> u32 {
        reduce(a as u64 * b as u64)
    }

    /// The inverse of a public x that the prime does not divide.
    pub fn inverse(x: i64) -> u32 {
        let (mut base, mut e, mut acc) = (reduce_signed(x), P - 2, 1u32);
        while e > 0 {
            if e & 1 == 1 {
                acc = mul(acc, base);
            }
            base = mul(base, base);
            e >>= 1;
        }
        acc
    }

    /// The residue of a public value in (-p/2, p/2).
    pub fn centre(x: u32) -> i64 {
        if 2 * x as u64 > P { x as i64 - P as i64 } else { x as i64 }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rows::RESPONSE_PRIME as P;
    use glaze::params::Format;

    #[test]
    fn the_prime_is_prime_and_holds_the_box() {
        assert!((2..1025).all(|d| P % d != 0));
        for format in [Format::MlDsa65, Format::MlDsa87] {
            let most = glaze::fips::GAMMA1 - format.beta() - 1;
            assert!([-most, most].iter().all(|&z| prime::centre(prime::reduce_signed(z)) == z));
        }
        // Control: a value past half the prime comes back as another one.
        assert_ne!(prime::centre(prime::reduce_signed(P / 2 + 1)), P / 2 + 1);
    }

    #[test]
    fn reduction_is_the_remainder() {
        let mut d = Draw::new("glaze-joined/test", &[b"prime"]);
        let mut edges = vec![0u64, 1, P as u64 - 1, P as u64, P as u64 + 1, 1 << 20, u64::MAX, u64::MAX - 1];
        edges.extend((0..100_000).map(|i| d.u64() >> (i % 64)));
        for x in edges {
            assert_eq!(prime::reduce(x) as u64, x % P as u64);
            let s = (x >> 3) as i64 - (1 << 60);
            assert_eq!(prime::reduce_signed(s) as i64, s.rem_euclid(P));
        }
        for scale in [1i64, 2, 60, 420, 2520] {
            assert_eq!(prime::mul(prime::inverse(scale), scale as u32), 1);
        }
        assert_eq!((prime::centre(524_286), prime::centre(524_287)), (524_286, -524_286));
    }

    #[test]
    fn packing_is_exact() {
        let vals: Vec<u32> = (0..256).map(|i| i * 7 % 2048).collect();
        let mut b = Vec::new();
        pack_bits(&vals, 11, &mut b);
        assert_eq!(unpack_bits(&b, 11, 256), Some(vals));
        assert_eq!(unpack_bits(&b[1..], 11, 256), None);
        let x = [Fp::new(5), Fp::new(glaze::params::P - 1), Fp::new(0)];
        let mut b = put_fps(&x);
        assert_eq!(get_fps(&b, 3), Some(x.to_vec()));
        b[16] |= 0x80;
        assert_eq!(get_fps(&b, 3), None);
    }

    #[test]
    fn a_sum_opens_at_its_own_place_only() {
        for n in [1usize, 3, 9] {
            let leaves: Vec<Digest> = (0..n).map(|i| [i as u8 + 1; 64]).collect();
            let levels = sum_tree(&leaves);
            let root = levels[levels.len() - 1][0];
            for k in 0..n {
                let path: Vec<Digest> = (0..levels.len() - 1).map(|l| levels[l][(k >> l) ^ 1]).collect();
                assert_eq!(sum_root(&leaves[k], k, &path), root);
                assert!(n == 1 || sum_root(&leaves[k], k ^ 1, &path) != root);
            }
        }
    }
}
