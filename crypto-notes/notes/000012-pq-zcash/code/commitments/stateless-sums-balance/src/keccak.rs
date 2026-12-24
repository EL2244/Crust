//! The Keccak permutation with 12 or 24 rounds, alone and eight at a time, and the hash H.
use std::arch::x86_64::*;
use std::cell::Cell;
thread_local! { pub static PERMS: Cell<u64> = Cell::new(0); }

/// Calls to the permutation so far.
pub fn perms() -> u64 {
    PERMS.with(|c| c.get())
}
#[inline(always)]
fn count_perms(n: u64) {
    PERMS.with(|c| c.set(c.get() + n))
}
pub const RC: [u64; 24] = [
    0x1,
    0x8082,
    0x800000000000808a,
    0x8000000080008000,
    0x808b,
    0x80000001,
    0x8000000080008081,
    0x8000000000008009,
    0x8a,
    0x88,
    0x80008009,
    0x8000000a,
    0x8000808b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x800a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000000008080,
    0x80000001,
    0x8000000080008008,
];
pub const RHO: [u32; 25] =
    [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];
pub const fn pi(l: usize) -> usize {
    let (x, y) = (l % 5, l / 5);
    y + 5 * ((2 * x + 3 * y) % 5)
}
macro_rules! un25 {
    ($m:ident) => {
        $m!(0);
        $m!(1);
        $m!(2);
        $m!(3);
        $m!(4);
        $m!(5);
        $m!(6);
        $m!(7);
        $m!(8);
        $m!(9);
        $m!(10);
        $m!(11);
        $m!(12);
        $m!(13);
        $m!(14);
        $m!(15);
        $m!(16);
        $m!(17);
        $m!(18);
        $m!(19);
        $m!(20);
        $m!(21);
        $m!(22);
        $m!(23);
        $m!(24);
    };
}

/// Round r of Keccak-f[1600].
#[inline(always)]
pub fn round(a: &mut [u64; 25], r: usize) {
    let c = [
        a[0] ^ a[5] ^ a[10] ^ a[15] ^ a[20],
        a[1] ^ a[6] ^ a[11] ^ a[16] ^ a[21],
        a[2] ^ a[7] ^ a[12] ^ a[17] ^ a[22],
        a[3] ^ a[8] ^ a[13] ^ a[18] ^ a[23],
        a[4] ^ a[9] ^ a[14] ^ a[19] ^ a[24],
    ];
    let d = [
        c[4] ^ c[1].rotate_left(1),
        c[0] ^ c[2].rotate_left(1),
        c[1] ^ c[3].rotate_left(1),
        c[2] ^ c[4].rotate_left(1),
        c[3] ^ c[0].rotate_left(1),
    ];
    let mut b = [0u64; 25];
    macro_rules! t {
        ($l:expr) => {
            b[pi($l)] = (a[$l] ^ d[$l % 5]).rotate_left(RHO[$l]);
        };
    }
    un25!(t);
    macro_rules! u {
        ($l:expr) => {
            a[$l] = b[$l] ^ (!b[5 * ($l / 5) + ($l + 1) % 5] & b[5 * ($l / 5) + ($l + 2) % 5]);
        };
    }
    un25!(u);
    a[0] ^= RC[r];
}

/// The last nr rounds.
fn perm(a: &mut [u64; 25], nr: usize) {
    count_perms(1);
    for r in 24 - nr..24 {
        round(a, r)
    }
}
pub type V8 = __m512i;

/// Eight permutations at once; live of them are counted.
pub fn perm8(s: &mut [V8; 25], nr: usize, live: u64) {
    count_perms(live);
    unsafe {
        let mut a = *s;
        for r in 24 - nr..24 {
            let mut c = [_mm512_setzero_si512(); 5];
            let mut e = c;
            for x in 0..5 {
                c[x] = _mm512_ternarylogic_epi64::<0x96>(
                    _mm512_ternarylogic_epi64::<0x96>(a[x], a[x + 5], a[x + 10]),
                    a[x + 15],
                    a[x + 20],
                );
                e[x] = _mm512_rol_epi64::<1>(c[x]);
            }
            let mut b = a;
            macro_rules! t {
                ($l:expr) => {
                    b[pi($l)] = _mm512_rol_epi64::<{ RHO[$l] as i32 }>(_mm512_ternarylogic_epi64::<0x96>(
                        a[$l],
                        c[($l + 4) % 5],
                        e[($l + 1) % 5],
                    ));
                };
            }
            un25!(t);
            macro_rules! u {
                ($l:expr) => {
                    a[$l] = _mm512_ternarylogic_epi64::<0xD2>(
                        b[$l],
                        b[5 * ($l / 5) + ($l + 1) % 5],
                        b[5 * ($l / 5) + ($l + 2) % 5],
                    );
                };
            }
            un25!(u);
            a[0] = _mm512_xor_si512(a[0], _mm512_set1_epi64(RC[r] as i64));
        }
        *s = a;
    }
}
pub fn v8(x: [u64; 8]) -> V8 {
    unsafe { std::mem::transmute(x) }
}
pub fn u8x(x: V8) -> [u64; 8] {
    unsafe { std::mem::transmute(x) }
}
#[inline(always)]
pub fn xr(a: V8, b: V8) -> V8 {
    unsafe { _mm512_xor_si512(a, b) }
}

/// Sponge of rate 168 bytes with domain byte ds: SHAKE128 for nr = 24 and TurboSHAKE128 for nr = 12.
pub fn xof(nr: usize, ds: u8, m: &[u8], n: usize) -> Vec<u8> {
    let mut a = [0u64; 25];
    let mut it = m.chunks_exact(168);
    for b in &mut it {
        for i in 0..21 {
            a[i] ^= u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap());
        }
        perm(&mut a, nr);
    }
    let r = it.remainder();
    let mut b = [0u8; 168];
    b[..r.len()].copy_from_slice(r);
    b[r.len()] ^= ds;
    b[167] ^= 0x80;
    for i in 0..21 {
        a[i] ^= u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap());
    }
    let mut o = Vec::with_capacity(n + 168);
    while o.len() < n {
        perm(&mut a, nr);
        for i in 0..21 {
            o.extend(a[i].to_le_bytes());
        }
    }
    o.truncate(n);
    o
}

/// The oracle H: a tag and length-prefixed parts in, n bytes out.
pub fn h(nr: usize, tag: &str, parts: &[&[u8]], n: usize) -> Vec<u8> {
    let mut m = vec![tag.len() as u8];
    m.extend(tag.as_bytes());
    for p in parts {
        m.extend((p.len() as u32).to_le_bytes());
        m.extend(*p);
    }
    xof(nr, 0x04, &m, n)
}
