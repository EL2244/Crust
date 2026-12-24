//! The relation under late binding: the leaf also holds a radius for each shell, (R3) has both ends of the shell, and
//! (R11) ties the radius to the one of its shell. The prover's side opens nothing.
use super::Claim;
use super::LEVELS;
use super::Statement;
use super::Witness;
use super::as_bytes;
use super::check;
use super::lift;
use super::opening;
use super::put;
use super::within;
use crate::field::Fe;
use crate::hash;
use crate::hash::Digest;
use crate::params;
use crate::params::Derived;
use crate::params::ENDS;
use crate::params::FOLD;
use crate::params::KAPPA;
use crate::params::LATER;
use crate::params::RANK_BITS;
use crate::params::SCORE_BITS;
use crate::params::SHELLS;
use crate::params::TAILS;
use crate::params::at;
use crate::squares;
use core::hint::black_box;
use zeroize::Zeroizing;

/// The place of the first radius.
pub const RADII: usize = params::LEAF;
/// Entries of a leaf: the direction, u and the radii.
pub const LEAF: usize = RADII + SHELLS;
/// All entries of a proof.
pub const ENTRIES: usize = LEAF + LATER;
/// Equations. The weight of (R11) comes last.
pub const EQUATIONS: usize = super::EQUATIONS + 1;
/// The place of the weight of (R11).
pub const PICK: usize = super::EQUATIONS;
/// The places of e_0 and of the rank in X and Y.
const SHELL_PLACE: usize = 405;
const RANK_PLACE: usize = 434;

const fn sizes() -> [u8; ENTRIES] {
    let (mut out, mut i) = ([10u8; ENTRIES], 0);
    while i < params::ENTRIES {
        out[if i < RADII { i } else { i + SHELLS }] = params::SIZES[i];
        i += 1;
    }
    out[RADII] = 14;
    out[LEAF - 1] = 13;
    out
}

/// The size m of each entry.
pub const SIZES: [u8; ENTRIES] = sizes();

/// The centre of entry i. That of a radius is the mean of the ends of its shell, rounded down.
pub const fn centre(i: usize) -> i128 {
    if i < RADII {
        params::centre(i)
    } else if i == RADII {
        ((1 << 15) + ENDS[0] as i128) / 2
    } else if i < LEAF {
        (ENDS[i - RADII - 1] - 1 + ENDS[i - RADII]) as i128 / 2
    } else {
        params::centre(i - SHELLS)
    }
}

/// The least rank of shell l.
const fn least(l: usize) -> u64 {
    if l + 1 < SHELLS { TAILS[l + 1] } else { 0 }
}

/// All entries in the order of SIZES, not centred, and whether they meet the equations. Neither is public. The plain
/// (R3), which the first call tests, follows from the new one.
pub fn entries(
    d: &Derived,
    st: Statement,
    w: Witness,
    radii: &[i64; SHELLS],
) -> (Zeroizing<Vec<i128>>, bool) {
    let (plain, holds) = super::entries(d, st, w);
    let (mut plain, holds) = (Zeroizing::new(plain), ct::secret(holds));
    let (mut ends, mut bad) = (Zeroizing::new([0i64; 3]), 0u128);
    for l in 0..SHELLS {
        let other = (w.shell ^ l) as i64;
        let here = black_box(!((other | other.wrapping_neg()) >> 63));
        ends[0] |= here & least(l) as i64;
        ends[1] |= here & (TAILS[l] as i64 - 1);
        ends[2] |= here & radii[l];
    }
    bad |= (ends[2] ^ w.radius) as u128;
    let rank = (w.u.wrapping_add(st.shift) & ((1 << RANK_BITS) - 1)) as i64;
    let (above, under) = (rank.wrapping_sub(ends[0]), ends[1].wrapping_sub(rank));
    let n = (within((above as i128).wrapping_mul(under as i128), 62, &mut bad) << 2) | 1;
    put(&mut plain, at::SQUARES + 3, &squares::four(n as u64), n, &mut bad);
    let mut out = Zeroizing::new(Vec::with_capacity(ENTRIES));
    out.extend_from_slice(&plain[..RADII]);
    for l in 0..SHELLS {
        out.push(radii[l] as i128);
    }
    out.extend_from_slice(&plain[RADII..]);
    (out, holds & (bad == 0))
}

/// The claim, for the weights b of the equations and entries in the order of SIZES.
pub fn claim(d: &Derived, st: Statement, b: &[Fe], x: &[Fe], kappa: &[Fe], sums: &[Fe], x0: Fe) -> Claim {
    let mut plain = Zeroizing::new(Vec::with_capacity(params::ENTRIES));
    plain.extend_from_slice(&x[..RADII]);
    plain.extend_from_slice(&x[LEAF..]);
    let mut c = super::claim(d, st, b, &plain, kappa, sums, x0);
    for l in 0..SHELLS {
        let e = c.x[SHELL_PLACE + l];
        c.x[RANK_PLACE] = c.x[RANK_PLACE] - Fe::small(least(l)) * e;
        c.y[SHELL_PLACE + l] = c.y[SHELL_PLACE + l] + b[PICK] * x[RADII + l];
    }
    c.z = c.z + b[PICK] * plain[at::RADIUS];
    c
}

/// The first call: h_0 and a weight for each equation.
fn first(st: Statement, masked: &[u8]) -> (Digest, Zeroizing<Vec<Fe>>) {
    let mut s = opening(st, masked);
    let mut h = [0u8; 64];
    s.squeeze(&mut h);
    let mut b = Zeroizing::new(Vec::with_capacity(EQUATIONS));
    for _ in 0..EQUATIONS {
        b.push(hash::field(&mut s));
    }
    (h, b)
}

/// The folding, which stays secret until its seal opens.
pub fn prove(
    d: &Derived,
    st: Statement,
    w: Witness,
    entries: &[i128],
    masked: &[i128],
    fold: &[Fe],
) -> Zeroizing<[Fe; FOLD]> {
    let (h, b) = first(st, &Zeroizing::new(as_bytes(masked)));
    let x = Zeroizing::new(lift(entries));
    let (mut k, mut s) = (Zeroizing::new([Fe::ZERO; KAPPA]), Zeroizing::new([Fe::ZERO; SCORE_BITS]));
    for t in 0..KAPPA {
        k[t] = Fe::signed(w.kappa[t] as i128);
    }
    for l in 0..SCORE_BITS {
        s[l] = Fe::small(w.sums[l] as u64);
    }
    super::sealed::fold(claim(d, st, &b, &x, &k[..], &s[..], fold[2 * LEVELS]), h, fold)
}

/// A checker's point of the check value.
pub fn point(
    d: &Derived,
    st: Statement,
    masked: &[i128],
    folding: &[Fe; FOLD],
    masks: &[Fe],
    fold: &[Fe],
    kappa: &[Fe],
    sums: &[Fe; SCORE_BITS],
) -> Fe {
    let (h, b) = first(st, &as_bytes(masked));
    let mut x = Zeroizing::new(Vec::with_capacity(ENTRIES));
    for i in 0..ENTRIES {
        x.push(Fe::signed(masked[i] + centre(i)) - masks[i]);
    }
    check(&claim(d, st, &b, &x, kappa, sums, fold[2 * LEVELS]), h, folding, fold)
}

/// Prover and checker with a new rule left out, for tests of soundness.
#[cfg(feature = "lab")]
pub mod lab {
    use super::*;

    /// The rules that are left out.
    #[derive(Clone, Copy, Debug, Default)]
    pub struct Dropped {
        /// The lower end of the shell in (R3).
        pub lower: bool,
        /// (R11).
        pub pick: bool,
    }

    fn without(
        d: &Derived,
        st: Statement,
        masked: &[i128],
        x: &[Fe],
        kappa: &[Fe],
        sums: &[Fe],
        x0: Fe,
        off: Dropped,
    ) -> (Claim, Digest) {
        let (h, mut b) = first(st, &as_bytes(masked));
        if off.pick {
            b[PICK] = Fe::ZERO;
        }
        let mut c = claim(d, st, &b, x, kappa, sums, x0);
        for l in (0..SHELLS).filter(|_| off.lower) {
            c.x[RANK_PLACE] = c.x[RANK_PLACE] + Fe::small(least(l)) * c.x[SHELL_PLACE + l];
        }
        (c, h)
    }

    /// The folding for any entries.
    pub fn prove(
        d: &Derived,
        st: Statement,
        entries: &[i128],
        kappa: &[Fe],
        sums: &[Fe],
        masked: &[i128],
        fold: &[Fe],
        off: Dropped,
    ) -> [Fe; FOLD] {
        let (c, h) = without(d, st, masked, &lift(entries), kappa, sums, fold[2 * LEVELS], off);
        super::super::fold_down(c, h, fold)
    }

    /// A checker's point of the check value.
    pub fn point(
        d: &Derived,
        st: Statement,
        masked: &[i128],
        folding: &[Fe; FOLD],
        masks: &[Fe],
        fold: &[Fe],
        kappa: &[Fe],
        sums: &[Fe],
        off: Dropped,
    ) -> Fe {
        let x: Vec<Fe> = (0..ENTRIES).map(|i| Fe::signed(masked[i] + centre(i)) - masks[i]).collect();
        let (c, h) = without(d, st, masked, &x, kappa, sums, fold[2 * LEVELS], off);
        check(&c, h, folding, fold)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// X, Y and Z on arbitrary inputs, against the function vectors of code/calc/variants/_adaptive_proof.py. The
    /// vectors are read at 3, as polynomials.
    #[test]
    fn vector_of_the_claim() {
        let d = params::derive(&params::row(7, 10, 4).unwrap());
        let entry = |i: i128| (1 - 2 * (i % 2)) * (i * i + 1) * 3i128.pow(i as u32 % 40);
        let x = lift(&(0..ENTRIES as i128).map(entry).collect::<Vec<_>>());
        let kappa = lift(&(0..128).map(|t| 7 * t * t - 900).collect::<Vec<_>>());
        let sums = lift(&(0..13).map(|l| 5 * l + 2).collect::<Vec<_>>());
        let mut c = [0; 256];
        (0..49).for_each(|e| c[5 * e + e % 3] = if e % 3 == 0 { -1 } else { 1 });
        let at = |i: i32, j: i32| (i * j * 31 + 7 * i + j) % (1 << 25) - (1 << 24);
        let rotation: Vec<i32> = (0..257 * 257).map(|p| at(p / 257, p % 257)).collect();
        let st = Statement { name: b"", c: &c, rotation: &rotation, shift: 123456789, sent: 4321 };
        let b: Vec<Fe> = (0..38).map(|i| (0..50).fold(Fe::ONE, |p, _| p * Fe::small(i + 2))).collect();
        let claim = claim(&d, st, &b, &x, &kappa, &sums, Fe::small(77));
        let read = |v: &[Fe]| v.iter().rev().fold(Fe::ZERO, |s, &a| s * Fe::small(3) + a);
        let hex = |v: Fe| v.encode().iter().map(|b| format!("{b:02x}")).collect::<String>();
        assert_eq!(
            [hex(read(&claim.x)), hex(read(&claim.y)), hex(claim.z)],
            [
                "c7b3a03c7b82de9ba80e4ea445024306cfa9a4aafb55e30957ea5fb1aeb4d43c",
                "3ec4f6a89fbf89ca0f7383872e0adc3dbaaee8bfc609c33528be4d7fde156243",
                "8baa0ad0a0664de66782282f1336735a22d2eaed58af65a76397f0874d4aa944"
            ]
        );
    }

    /// Sizes and centres, against code/calc/variants/adaptive_costs.out.
    #[test]
    fn vector_of_sizes_and_centres() {
        let centres: Vec<i128> = (RADII - 1..LEAF + 1).map(centre).collect();
        let want = [
            48202, 64607, 66041, 67022, 68033, 68978, 69961, 70953, 71934, 72940, 74084, 75608, 77475, 79772,
            82722, 91376,
        ];
        assert_eq!(centres, [&[1 << 31][..], &want, &[0]].concat());
        assert_eq!(SIZES[RADII - 2..LEAF + 1], [&[9, 31, 14][..], &[10; 14], &[13, 0]].concat());
        assert_eq!((SIZES.iter().map(|&m| m as usize).sum::<usize>(), ENTRIES), (3010, 327));
        assert!(
            (LEAF..ENTRIES).all(|i| (SIZES[i], centre(i)) == (params::SIZES[i - 16], params::centre(i - 16)))
        );
    }
}
