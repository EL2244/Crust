//! The device's proof of Section H, in its smaller AES-128 variant: a VOLE-in-the-head proof, in the
//! style of FAEST, that the prover knows an AES-128 key for a public key ak that the proof does not show.
//! It uses tau=15 GGM trees of 256 leaves each, made fresh for every proof, with 32-byte nodes, and
//! its two challenges have 7 and 9 grinding bits.
use crate::{
    field::*,
    oracle::*,
    program::AC,
    relation::{off, Defense},
};
use std::sync::{
    atomic::{AtomicUsize, Ordering::Relaxed},
    OnceLock,
};

/// Number of trees (repetitions); each tree hides one leaf, which gives one byte of Delta.
const TAU: usize = 15;
/// Bytes of a leaf value that are used: 200 witness bytes and two masks in L.
const UL: usize = 232;
/// Length in bytes of a proof made by sign().
pub const CORE: usize = 32 + TAU * UL - 32 + 48 + TAU + 8 + TAU * (256 + 32);
/// Name of the parameter set, hashed into the randomness, the iv and wallet seeds.
pub const SET: &[u8] = b"device-proof aes128 tau15 N256 w7 w9 node32";
/// A leaf value or a sum of leaf values, of which the first UL bytes are used.
type U = [u64; 32];
/// Byte tables: [0] the linear part of the S-box, x -> sum AC[i] x^(2^i) for i < 8,
/// [1] its inverse, and [2] inversion in B with 0 sent to 0.
fn at() -> &'static [[u8; 256]; 3] {
    static T: OnceLock<[[u8; 256]; 3]> = OnceLock::new();
    T.get_or_init(|| {
        let mut t = [[0; 256]; 3];
        for x in 0..=255u8 {
            let (mut r, mut y) = (0, x);
            for i in 0..8 {
                r ^= bm(AC[i] as u8, y);
                y = bm(y, y)
            }
            t[0][x as usize] = r;
            t[1][r as usize] = x;
            t[2][x as usize] = tb().i(x as u16) as u8
        }
        t
    })
}

/// Runs AES-128 with key w[0..16] and plaintext ka[0..16], reading the inverse of each S-box input
/// from w[16..200] and, in the last round, from ka[16..32]. Returns the 200 S-box inputs (0..200:
/// 40 of the key schedule, 144 of rounds 1 to 9, 16 of the last) and their inverses (200..400).
/// c=255 adds the constant 0x63 and the round constants; c=0 omits them, leaving the part that is
/// linear in (w, ka). With gen set, it writes the inverses into w[16..200], and into ka[16..32] the
/// ciphertext passed through the inverse of the S-box's linear part.
fn lin(w: &mut [u8], ka: &mut [u8], c: u8, gen: bool) -> [u8; 400] {
    let (a, mut o, mut n, mut k, mut rc) = (at(), [0; 400], 0, [0u8; 176], 1);
    k[..16].copy_from_slice(&w[..16]);
    let mut sb = |s: u8, o: &mut [u8; 400]| {
        if gen {
            w[16 + n] = a[2][s as usize]
        }
        (o[n], o[200 + n]) = (s, w[16 + n]);
        n += 1;
        a[0][w[15 + n] as usize] ^ 0x63 & c
    };
    let x2 = |x: u8| x << 1 ^ (x >> 7) * 0x1b;
    // Key schedule, with 40 S-boxes.
    for i in 16..176 {
        k[i] = k[i - 16] ^ if i % 16 < 4 { sb(k[(i & !3) - 4 + (i + 1) % 4], &mut o) } else { k[i - 4] };
        if i % 16 == 0 {
            k[i] ^= rc & c;
            rc = x2(rc)
        }
    }
    // Round 0 adds the plaintext ka[0..16]; then rounds 1 to 9.
    let mut s: [u8; 16] = std::array::from_fn(|i| k[i] ^ ka[i]);
    for r in 1..10 {
        let t: [u8; 16] = std::array::from_fn(|i| sb(s[i + 4 * (i & 3) & 15], &mut o));
        for i in 0..16 {
            let q = |j| t[(i & 12) + (i + j & 3)];
            s[i] = x2(q(0) ^ q(1)) ^ q(1) ^ q(2) ^ q(3) ^ k[16 * r + i]
        }
    }
    // Last round, without MixColumns; its S-box inverses are tied to ka[16..32].
    for i in 0..16 {
        let (x, y) = (s[i + 4 * (i & 3) & 15], a[1][(k[160 + i] ^ 0x63 & c) as usize]);
        if gen {
            ka[16 + i] = a[2][x as usize] ^ y
        }
        (o[184 + i], o[384 + i]) = (x, ka[16 + i] ^ y)
    }
    o
}

/// A device's secret key and its public key ak.
#[derive(Clone)]
pub struct Key {
    /// The AES-128 key (bytes 0..16) and the inverses of the 184 S-box inputs that lin() reads from w.
    w: Vec<u8>,
    /// The public key ak: a plaintext block, then the ciphertext through the S-box's inverse linear part.
    pub ka: Vec<u8>,
    /// Secret seed from which sign() derives its randomness.
    seed: Dg,
}

/// Draws a key and a plaintext until no S-box input is zero, and returns the witness with its ka.
pub fn keygen(x: &mut Xof) -> Key {
    loop {
        let (mut w, mut ka) = (vec![0; 200], vec![0; 32]);
        for i in 0..16 {
            (w[i], ka[i]) = (x.u() as u8, x.u() as u8)
        }
        if !lin(&mut w, &mut ka, 255, true).contains(&0) {
            return Key { w, ka, seed: x.d() };
        }
    }
}

/// A Key that holds random bytes in place of a witness, with ka zero.
pub fn keyless(x: &mut Xof) -> Key {
    Key { w: (0..200).map(|_| x.u() as u8).collect(), ka: vec![0; 32], seed: x.d() }
}

/// For tests: a witness and ka that satisfy all S-box constraints but number i, unless a later
/// S-box input is zero.
pub fn faulty(k: &Key, i: usize) -> Key {
    let mut k = k.clone();
    for n in i..200 {
        let o = lin(&mut k.w, &mut k.ka, 255, false);
        let e = o[200 + n] ^ at()[2][o[n] as usize] ^ (n == i) as u8;
        if n < 184 {
            k.w[16 + n] ^= e
        } else {
            k.ka[n - 168] ^= e
        }
    }
    k
}

/// Test switch: if set to e up to 54, sign() alters word e-1 of the corrections before the first
/// challenge; at 55 it alters those of tree 1 after it, in the kernel of the linear hash gf().
pub static BEND: AtomicUsize = AtomicUsize::new(0);

/// Known-answer test of FIPS-197 C.1: key 00..0f and plaintext 00112233..ff must give
/// ciphertext bytes 0, 1 and 15 equal to 69, c4 and 5a.
pub fn kat() -> bool {
    let (mut w, mut ka): (Vec<u8>, Vec<u8>) = ((0..200).collect(), (0..32).map(|i| i % 16 * 17).collect());
    lin(&mut w, &mut ka, 255, true);
    [16, 17, 31].map(|i| at()[0][ka[i] as usize]) == [0x69, 0xc4, 0x5a]
}

/// Element p (0 to 15) of a basis of L over B: the basis bb(0..8) of K over B, then the same times y.
fn zb(p: usize) -> L {
    [ONE, L(0, 1)][p / 8] * bb(p % 8)
}

/// The first UL bytes of a leaf value, as a byte slice.
fn ub(u: &mut U) -> &mut [u8] {
    unsafe { std::slice::from_raw_parts_mut(u.as_mut_ptr() as _, UL) }
}

/// Expands GGM tree j from its root nd[1], nodes stored heap-style with leaves at nd[256..512].
/// Returns the 256 leaf commitments, and sums s[b] of leaf values over the leaves i whose bit b of
/// i xor dl is set, with s[8] the sum over all leaves. With v set (the verifier), the children of
/// the nodes on the path to leaf dl are not computed, and the siblings must be given in nd.
fn tree(iv: &Dg, j: usize, nd: &mut [Dg; 512], dl: usize, v: bool) -> (Vec<Dg>, [U; 9]) {
    // Expand the nodes level by level; each hash gives both children.
    for l in 0..8 {
        let c = *nd;
        hb(
            iv,
            T_NODE,
            1 << l,
            |i| (j << 9 | 1 << l | i) as u32,
            |i| cat(&c[1 << l | i], &[0; 4]),
            |i, o| {
                if !v || i != dl >> 8 - l {
                    nd[2 << l | 2 * i] = lo(&o);
                    nd[2 << l | 2 * i + 1] = [o[4], o[5], o[6], o[7]]
                }
            },
        )
    }
    // Hash each leaf to four 64-byte blocks (its value) and a commitment, and add the value into the sums.
    let (mut cm, mut s) = (vec![[0; 4]; 256], [[0; 32]; 9]);
    for b in 0..5 {
        hb(
            iv,
            T_LEAF << 12 | b as u32,
            256,
            |i| (j << 9 | i) as u32,
            |i| cat(&nd[256 + i], &[0; 4]),
            |i, o| {
                if b == 4 {
                    cm[i] = lo(&o)
                } else {
                    let mut m = i ^ dl | 256;
                    while m > 0 {
                        let t = &mut s[m.trailing_zeros() as usize][8 * b..];
                        for e in 0..8 {
                            t[e] ^= o[e]
                        }
                        m &= m - 1
                    }
                }
            },
        )
    }
    (cm, s)
}

/// Linear hash of words 0..27 of u (200 witness bytes and a mask in L) under the challenges g[0..14],
/// masked by the element in words 27 and 28.
fn gf(g: &[L], u: &U) -> L {
    (0..14).fold(L(u[27], u[28]), |a, r| a + g[r] * L(u[2 * r], if r < 13 { u[2 * r + 1] } else { 0 }))
}

/// Combines the bit-sums v[j][0..8] of all trees into elements of L, weighting bit i of tree j by
/// zb(j) times the byte 2^i. Returns lin() with c=0 on these sums (400 S-box inputs and inverses),
/// the combined mask of words 25 and 26, and for each tree j the weighted sum of gf().
fn br(g: &[L], v: &mut [[U; 9]]) -> (Vec<L>, L, Vec<L>) {
    let (mut b, mut m, mut p) = (vec![[0u8; 16]; 400], Z, vec![Z; TAU]);
    for j in 0..TAU {
        for i in (0..8).rev() {
            let (e, u) = (zb(j) * emb(1 << i), &mut v[j][i]);
            m += e * L(u[25], u[26]);
            p[j] += e * gf(g, u);
            for (b, x) in b.iter_mut().zip(lin(ub(u), &mut [0; 32], 0, false)) {
                b[j] = b[j] << 1 ^ (b[j] >> 7) * 0x1b ^ x
            }
        }
    }
    (b.iter().map(|b| wl(&unsafe { std::mem::transmute::<[u8; 16], [u16; 8]>(*b) })).collect(), m, p)
}

/// Finds the first counter n below 2^32, or checks a given one, for which the compression of the zero
/// block under key, with tag T_DELTA and tweak n, has g low zero bits. Returns n with that output.
fn grind(key: &Dg, g: u32, n: Option<u32>) -> Option<(u32, [u64; 8])> {
    let given = n.is_some();
    let n = n.or_else(|| short(key, T_DELTA, g)).or_else(|| scan(key, T_DELTA, g, 0, 1 << 32))?;
    let o = h1(key, T_DELTA, n);
    (!given || o[0] & (1 << g) - 1 == 0 || off(Defense::Grind)).then_some((n, o))
}

/// Expands the first challenge into 27 elements g of L, of which g[0..14] key gf(), and into the 200
/// weights cx of the S-box constraints, cx[i] = g[14 + i/16] zb(i mod 16).
fn ch(o: &[u64; 8]) -> (Vec<L>, Vec<L>) {
    let g = Xof::new("ch1", &lo(o)).ls(27);
    let c = (0..200).map(|i| g[14 + i / 16] * zb(i % 16)).collect();
    (g, c)
}

/// Proves knowledge of the AES-128 key for k.ka, bound to msg, and returns CORE bytes. The randomness is
/// hashed from k.seed, ka, msg and gam. gam, a random element of L that the slot's witness also holds,
/// enters the constant of the quadratic check, and check() returns it as a residue.
pub fn sign(k: &Key, msg: &Dg, gam: L) -> Vec<u8> {
    // Randomness and the iv, which binds SET and msg.
    let mut x = Xof::new("na", &hh("na", &[SET, bytes(&k.seed), &k.ka, bytes(msg), bytes(&[gam])]));
    let iv0 = x.d();
    let iv = hh("iv", &[SET, bytes(msg), bytes(&iv0)]);
    // Fifteen trees with random roots, their leaf commitments and bit-sums.
    let mut nd = vec![[[0; 4]; 512]; TAU];
    let (cm, mut v): (Vec<_>, Vec<_>) = (0..TAU)
        .map(|j| {
            nd[j][1] = x.d();
            tree(&iv, j, &mut nd[j], 0, false)
        })
        .unzip();
    // u is the witness with the masks of tree 0; each tree's total is corrected to u.
    let mut u = v[0][8];
    ub(&mut u)[..200].copy_from_slice(&k.w);
    let mut c: Vec<u64> = (0..TAU)
        .flat_map(|j| {
            let t = v[j][8];
            (0..if j == 0 { 25 } else { 29 }).map(move |e| u[e] ^ t[e])
        })
        .collect();
    let bend = BEND.load(Relaxed);
    if bend > 0 && bend < 55 {
        c[bend - 1] ^= 1
    }
    // First challenge, with 7 grinding bits, over the iv, the commitments and the corrections.
    let (n1, c1) = grind(&hh("h", &[bytes(&iv), bytes(&cm.concat()), bytes(&c)]), 7, None).unwrap();
    // The true S-box values, the hash of u, and the quadratic check of the 200 constraints s t = 1.
    let ((g, cx), st) = (ch(&c1), lin(&mut k.w.clone(), &mut k.ka.clone(), 255, false));
    let (b, m, p) = br(&g, &mut v);
    if bend == 55 {
        (c[25], c[52], c[53]) = (c[25] ^ 1, c[52] ^ g[0].0, c[53] ^ g[0].1)
    }
    let mut a = [gf(&g, &u), L(u[25], u[26]), m + gam];
    for i in 0..200 {
        a[1] += cx[i] * (b[200 + i] * emb(st[i] as u16) + b[i] * emb(st[200 + i] as u16));
        a[2] += cx[i] * b[i] * b[200 + i]
    }
    // Second challenge, with 9 grinding bits: one hidden leaf d[j] per tree.
    let (n2, d) = grind(&hh("Del", &[bytes(&c1), bytes(&a), bytes(&p)]), 9, None).unwrap();
    let d = &bytes(&d)[8..8 + TAU];
    // Output: iv0, corrections, check values, d, counters, then per tree the siblings on the path to
    // d[j] and the commitment of leaf d[j].
    let mut o = [bytes(&iv0), bytes(&c), bytes(&a), d, bytes(&[n1, n2])].concat();
    for j in 0..TAU {
        for l in 0..8 {
            o.extend(bytes(&nd[j][(256 | d[j] as usize) >> l ^ 1]))
        }
        o.extend(bytes(&cm[j][d[j] as usize]))
    }
    o
}

/// Checks a proof against msg. Returns 33 coefficients: o[0..32] on the bytes of the hidden ka and
/// o[32] a constant, such that sum o[i] ka_i + o[32] equals the prover's gam for an honest proof.
/// Returns None if the bytes do not parse, bytes trail, a counter fails its grinding, or the hidden
/// leaves d differ from those of the recomputed second challenge.
pub fn check(b: &[u8], msg: &Dg) -> Option<Vec<L>> {
    // Parse iv0, corrections, check values a, hidden leaves d and counters.
    let mut r = Reader { b, p: 0 };
    let iv = hh("iv", &[SET, bytes(msg), r.raw(32)?]);
    let (c, a, d, n1, n2) = (r.ks(29 * TAU - 4)?, r.ls(3)?, r.raw(TAU)?, r.u(4)?, r.u(4)?);
    let (mut cm, mut q, mut dd) = (vec![], vec![], Z);
    // Rebuild each tree from the siblings on the path to d[j], and correct the bit-sums set in d[j].
    for j in 0..TAU {
        let (mut nd, e) = ([[0; 4]; 512], d[j] as usize);
        for l in 0..8 {
            nd[(256 | e) >> l ^ 1] = r.w()?
        }
        let (mut m, mut s) = tree(&iv, j, &mut nd, e, true);
        m[e] = r.w()?;
        cm.extend(m);
        for i in 0..8 {
            if e >> i & 1 == 1 {
                for (x, y) in s[i].iter_mut().zip(&c[(29 * j).saturating_sub(4)..29 * j + 25]) {
                    *x ^= y
                }
            }
        }
        q.push(s)
    }
    // Recheck the first challenge, and compute the verifier's values of the S-box values and hashes P_j.
    let c1 = grind(&hh("h", &[bytes(&iv), bytes(&cm), bytes(&c)]), 7, Some(n1 as u32))?.1;
    let ((g, cx), st) = (ch(&c1), lin(&mut [0; 200], &mut [0; 32], 255, false));
    let (mut s, mut z, mut p) = br(&g, &mut q);
    // Delta = sum zb(j) d[j]; then recheck the second challenge and the length.
    for j in 0..TAU {
        let e = zb(j) * emb(d[j] as u16);
        dd += e;
        p[j] += e * a[0]
    }
    if r.p != b.len()
        || bytes(&grind(&hh("Del", &[bytes(&c1), bytes(&a), bytes(&p)]), 9, Some(n2 as u32))?.1)[8..8 + TAU]
            != *d
            && !off(Defense::Delta)
    {
        return None;
    }
    // Add the constants times Delta and finish the quadratic check; the terms in the hidden ka,
    // from the first and the last round, are returned as coefficients.
    for i in 0..400 {
        s[i] += dd * emb(st[i] as u16)
    }
    for i in 0..200 {
        z += cx[i] * (s[i] * s[200 + i] + dd.sq())
    }
    let mut o = vec![a[2] + z + a[1] * dd; 33];
    for i in 0..16 {
        o[i + 4 * (i & 3) & 15] = cx[40 + i] * dd * s[240 + i];
        o[16 + i] = cx[184 + i] * dd * s[184 + i]
    }
    Some(o)
}
