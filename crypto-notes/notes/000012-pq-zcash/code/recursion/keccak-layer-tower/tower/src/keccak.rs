//! Keccak-p[1600, rounds] (the last 'rounds' of the 24), and the hidden layers' keyed hash h of Section E.
use std::arch::x86_64::*;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

pub type State = [u64; 25];
type Z = __m512i;
pub const RATE: usize = 168;
#[rustfmt::skip]
pub const RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000, 0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a, 0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];
/// rotation of lane x + 5 y
pub const RHO: [u32; 25] = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];
/// lane x + 5 y moves to lane y + 5 (2 x + 3 y)
pub const fn pi(i: usize) -> usize {
    i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)
}

pub fn permute(s: &mut State, n: usize) {
    rounds(s, 24 - n, 24)
}
/// rounds from..to of the 24, forward
pub fn rounds(s: &mut State, from: usize, to: usize) {
    for rc in &RC[from..to] {
        let c: [u64; 5] = std::array::from_fn(|x| s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20]);
        let mut b = [0; 25];
        for i in 0..25 {
            b[pi(i)] = (s[i] ^ c[(i + 4) % 5] ^ c[(i + 1) % 5].rotate_left(1)).rotate_left(RHO[i]);
        }
        for i in 0..25 {
            s[i] = b[i] ^ !b[i / 5 * 5 + (i + 1) % 5] & b[i / 5 * 5 + (i + 2) % 5];
        }
        s[0] ^= rc;
    }
}
/// one output plane: the five lanes that pi sends there, with their rotations
macro_rules! plane {
    ($a:ident, $e:ident, $c:ident, $d:ident, $y:literal, $(($i:literal, $r:literal)),*) => {{
        let b = [$(_mm512_rol_epi64::<$r>(_mm512_ternarylogic_epi64::<0x96>($a[$i], $c[($i + 4) % 5], $d[($i + 1) % 5]))),*];
        for x in 0..5 { $e[5 * $y + x] = _mm512_ternarylogic_epi64::<0xd2>(b[x], b[(x + 1) % 5], b[(x + 2) % 5]); }
    }};
}
#[inline(always)]
unsafe fn round8(a: &[Z; 25], e: &mut [Z; 25], rc: u64) {
    let c: [Z; 5] = std::array::from_fn(|x| {
        _mm512_ternarylogic_epi64::<0x96>(_mm512_ternarylogic_epi64::<0x96>(a[x], a[x + 5], a[x + 10]), a[x + 15], a[x + 20])
    });
    let d = c.map(|x| _mm512_rol_epi64::<1>(x));
    plane!(a, e, c, d, 0, (0, 0), (6, 44), (12, 43), (18, 21), (24, 14));
    plane!(a, e, c, d, 1, (3, 28), (9, 20), (10, 3), (16, 45), (22, 61));
    plane!(a, e, c, d, 2, (1, 1), (7, 6), (13, 25), (19, 8), (20, 18));
    plane!(a, e, c, d, 3, (4, 27), (5, 36), (11, 10), (17, 15), (23, 56));
    plane!(a, e, c, d, 4, (2, 62), (8, 55), (14, 39), (15, 41), (21, 2));
    e[0] = _mm512_xor_si512(e[0], _mm512_set1_epi64(rc as i64));
}
/// eight permutations; the number of rounds is even
#[inline(always)]
pub unsafe fn permute8(s: &mut [Z; 25], n: usize) {
    let (mut a, mut e) = (*s, *s);
    for r in (24 - n..24).step_by(2) {
        round8(&a, &mut e, RC[r]);
        round8(&e, &mut a, RC[r + 1]);
    }
    *s = a;
}
/// The least nu below 2^44 such that the permutation of s, with nu added to the given lane, starts with 'zeros' zero bits. It uses all cores.
pub fn search(s: &State, lane: usize, zeros: u32, n: usize) -> u64 {
    const STEP: u64 = 1 << 10;
    let scan = |from: u64| unsafe {
        let (mut z, mask) = (s.map(|x| _mm512_set1_epi64(x as i64)), _mm512_set1_epi64(((1u64 << zeros) - 1) as i64));
        for base in (from..from + STEP).step_by(8) {
            z[lane] = _mm512_xor_si512(_mm512_set1_epi64((s[lane] ^ base) as i64), _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7));
            let (mut a, mut e) = (z, z);
            for r in (24 - n..22).step_by(2) {
                round8(&a, &mut e, RC[r]);
                round8(&e, &mut a, RC[r + 1]);
            }
            round8(&a, &mut e, RC[22]);
            round8(&e, &mut a, RC[23]);
            let m = _mm512_testn_epi64_mask(a[0], mask);
            if m != 0 {
                return Some(base + m.trailing_zeros() as u64);
            }
        }
        None
    };
    if let Some(x) = scan(0) {
        return x;
    }
    let (next, best) = (AtomicU64::new(STEP), AtomicU64::new(1 << 44));
    rayon::broadcast(|_| loop {
        let a = next.fetch_add(STEP, Relaxed);
        if a >= best.load(Relaxed) {
            break;
        }
        if let Some(x) = scan(a) {
            best.fetch_min(x, Relaxed);
        }
    });
    best.into_inner()
}
pub fn absorb(s: &mut State, block: &[u8]) {
    for (x, b) in s.iter_mut().zip(block.chunks(8)) {
        *x ^= u64::from_le_bytes(b.try_into().unwrap());
    }
}
/// the state after the key block k || 0^1088
pub fn key_state(key: &[u8; 32], rounds: usize) -> State {
    let mut s = [0; 25];
    absorb(&mut s, key);
    permute(&mut s, rounds);
    s
}
/// message, tag and SHAKE's padding (0x1F .. 0x80) as whole blocks
pub fn pad(msg: &[u8], tag: &[u8]) -> Vec<u8> {
    let mut m = [msg, tag, &[0x1f]].concat();
    m.resize(m.len().next_multiple_of(RATE), 0);
    *m.last_mut().unwrap() |= 0x80;
    m
}
pub fn digest(s: &State) -> [u8; 32] {
    let mut d = [0; 32];
    for i in 0..4 {
        d[8 * i..][..8].copy_from_slice(&s[i].to_le_bytes());
    }
    d
}
/// h(msg || tag): 32 bytes, starting from 'start'
pub fn hash(start: &State, msg: &[u8], tag: &[u8], rounds: usize) -> [u8; 32] {
    let mut s = *start;
    for b in pad(msg, tag).chunks(RATE) {
        absorb(&mut s, b);
        permute(&mut s, rounds);
    }
    digest(&s)
}
/// tags end the input and name its kind: one byte 16 * kind + layer, after a round number, or a 5-byte index and a height
pub fn tag_leaf(layer: u8) -> Vec<u8> {
    vec![0x10 | layer]
}
pub fn tag_cap(layer: u8) -> Vec<u8> {
    vec![0x20 | layer]
}
pub fn tag_msg(layer: u8, round: u8) -> Vec<u8> {
    vec![round, 0x30 | layer]
}
pub fn tag_node(layer: u8, height: u8, index: u64) -> Vec<u8> {
    let mut t = index.to_le_bytes()[..5].to_vec();
    t.extend([height, 0x40 | layer]);
    t
}

#[cfg(test)]
mod tests {
    use super::*;
    fn hex(d: &[u8]) -> String {
        d.iter().map(|b| format!("{b:02x}")).collect()
    }
    #[test]
    fn known_answers() {
        // SHAKE128 and TurboSHAKE128 (RFC 9861, domain 0x1F) of the empty string
        assert_eq!(hex(&hash(&[0; 25], &[], &[], 24)), "7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26");
        assert_eq!(hex(&hash(&[0; 25], &[], &[], 12)), "1e415f1c5983aff2169217277d17bb538cd945a397ddec541f1ce41af2c1b74c");
        // the keyed hash is SHAKE128 of the key block and the message
        let (k, m) = ([9u8; 32], [5u8; 400]);
        assert_eq!(hash(&key_state(&k, 24), &m, &[1], 24), hash(&[0; 25], &[&k[..], &[0; 136], &m].concat(), &[1], 24));
    }
    #[test]
    fn least_nonce() {
        let s = key_state(&[1; 32], 24);
        for n in [12, 24] {
            assert_eq!(
                Some(search(&s, 19, 13, n)),
                (0..).find(|nu| {
                    let mut t = s;
                    t[19] ^= nu;
                    permute(&mut t, n);
                    t[0] % 8192 == 0
                })
            );
        }
    }
    #[test]
    fn lanes_agree() {
        for n in [12, 24] {
            let t: [[u64; 8]; 25] =
                std::array::from_fn(|i| std::array::from_fn(|l| (i as u64 * 8 + l as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15)));
            let mut z: [Z; 25] = unsafe { std::mem::transmute(t) };
            unsafe { permute8(&mut z, n) };
            let u: [[u64; 8]; 25] = unsafe { std::mem::transmute(z) };
            for l in 0..8 {
                let mut s = t.map(|x| x[l]);
                permute(&mut s, n);
                assert_eq!(s, u.map(|x| x[l]));
            }
        }
    }
}
