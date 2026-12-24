//! The further calls, after tests/public_test.c, on points whose logarithms are known.
use fastp::*;

fn random(state: &mut u64) -> u64 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    (*state ^ *state >> 29).wrapping_mul(0x9e3779b97f4a7c15).rotate_left(32)
}

/// Returns a number of so many random low bytes.
fn number<const L: usize>(state: &mut u64, bytes: usize) -> [u8; L] {
    std::array::from_fn(|i| if i >= L - bytes { random(state) as u8 | (i == L - 1) as u8 } else { 0 })
}

/// A signature under a with the nonce k on the digest e is s = (e + x·a)/k. So with k = 1 it gives the claim for R = [e]G
/// and h = x(G), and two of them give s for other h: claim takes h = x(G), 0 or 1, the last for short a and r.
fn claim<const L: usize>(c: &Curve<L>, w: &mut Work, a: [u8; L], r: [u8; L], kind: u64) -> Claim<L> {
    let (mut one, [key, point]) = ([0; L], [a, r].map(|k| c.public_key(w, &Secret(k)).unwrap()));
    one[L - 1] = 1;
    let shift = if L == 66 { 7 } else { 0 };
    let digest: Vec<u8> =
        (0..L).map(|i| ((r[i] as u16) << 8 | *r.get(i + 1).unwrap_or(&0) as u16) << shift >> 8).map(|x| x as u8).collect();
    let (h, s) = match kind {
        0 => c.sign(w, &Secret(a), &Secret(one), &digest).map(|rs| (rs.0[0], rs.0[1])).unwrap(),
        1 => ([0; L], r),
        _ => {
            let (mut s, mut carry) = (a, 0);
            for i in (0..L).rev() {
                carry = carry / 256 + a[i] as u32 + r[i] as u32;
                s[i] = carry as u8;
            }
            (one, s)
        }
    };
    Claim { key, r: point, s, h }
}

fn spoil<const L: usize>(mut x: Claim<L>, state: &mut u64) -> Claim<L> {
    let [a, b] = &mut x.key.0;
    let [c, d] = &mut x.r.0;
    let (part, how) = ([a, b, c, d, &mut x.s, &mut x.h], random(state) as usize);
    let part = part.into_iter().nth(how % 6).unwrap();
    if how / 6 % 4 == 0 {
        part.fill(255);
    } else {
        part[1 + how / 24 % (L - 1)] ^= 1 << ((how >> 32) % 8);
    }
    x
}

fn further<const L: usize>() {
    let (w, all, s) = (&mut Work::new(), Cpu::detect(), &mut 1);
    let mut room = vec![0; ROOM_WORDS];
    for cpu in [
        all.only(0),
        all.only(!(Cpu::IFMA | Cpu::AVX2 | Cpu::SVE2)),
        all.only(!Cpu::IFMA).prefer(Cpu::AVX2),
        all,
        all.prefer(Cpu::SHORT),
    ] {
        let c = Curve::<L>::new(vec![0; CURVE_WORDS].leak(), w, cpu).unwrap();
        assert!(c.extend(&mut [0; 9], w).is_err());
        let e = c.extend(vec![0; EXTRA_WORDS].leak(), w).unwrap();
        // Each byte of the seed changes the tables that multiply leaves.
        let q = c.public_key(w, &Secret([1; L])).unwrap();
        let mut left = |i: usize| {
            let seed = Secret(std::array::from_fn(|j| 7 + (i == j) as u8));
            e.multiply(w, &mut Secrets([[0; L]; 2]), &Secret([1; L]), &q, &seed).unwrap();
            unsafe { std::slice::from_raw_parts(&raw const *w as *const u64, size_of::<Work>() / 8) }.to_vec()
        };
        let first = left(32);
        assert!(left(32) == first && (0..32).all(|i| left(i).iter().zip(&first).filter(|(x, y)| x != y).count() > 150));
        for i in 0..60 {
            let (a, r) = (number(s, L - 1), number(s, L - 1));
            let x = claim(&c, w, a, if i % 5 == 0 { a } else { r }, i % 3);
            assert!(e.check_claim(w, &x).is_ok() && e.check_claim(w, &spoil(x, s)).is_err());
            assert!(e.check_claim(w, &Claim { s: [0; L], h: [0; L], r: x.key, ..x }).is_err());
            assert!(e.check_claim(w, &Claim { s: [0; L], r: x.key, ..x }).is_err());
        }
        if L == 48 {
            // A quotient is one too large, and the pair has a number of 193 bits. The key is G, so s = r + h.
            let hex = "30a59e8af4ca194299bbe16715d94a00d45b77083e0ea25722541f55ca0bc9f29ed0853ed30f70323084e57fb0b6293c";
            let h: [u8; L] = std::array::from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap());
            let (one, r) = (std::array::from_fn(|i| (i == L - 1) as u8), h.map(|x| (x < 200) as u8 * 50));
            let x = Claim { s: std::array::from_fn(|i| h[i] + r[i]), h, ..claim(&c, w, one, r, 1) };
            assert!(e.check_claim(w, &x).is_ok() && e.check_claim(w, &Claim { s: r, ..x }).is_err());
        }
        for (count, keys) in [(0, 1), (1, 1), (2, 1), (7, 7), (13, 3), (30, 21), (48, 48), (49, 49), (97, 60)] {
            let a: Vec<[u8; L]> = (0..keys).map(|_| number(s, L - 1)).collect();
            let mut x: Vec<_> = (0..count).map(|i| claim(&c, w, a[i % keys], number(s, L - 1), i as u64 % 4 / 3)).collect();
            let mut weights: Vec<[u8; 16]> = (0..count).map(|_| number(s, 16)).collect();
            assert!(e.check_claims(w, &mut room, &x, &weights).is_ok());
            assert!(e.check_claims(w, &mut room[1..], &x, &weights).is_err());
            assert!(e.check_claims(w, &mut room, &x, &[[0; 16]; 98]).is_err());
            for _ in 0..12 * (count > 0) as usize {
                let i = random(s) as usize % count;
                let was = x[i];
                x[i] = spoil(was, s);
                assert!(e.check_claims(w, &mut room, &x, &weights).is_err());
                x[i] = was;
            }
            if count != 7 {
                continue;
            }
            // Errors that cancel under equal weights pass under these alone.
            let (mut y, last) = (x.clone(), L - 1);
            (y[0], y[1]) = (claim(&c, w, a[0], number(s, 9), 1), claim(&c, w, a[1], number(s, 9), 1));
            (y[0].s[last], y[1].s[last], weights[1]) = (y[0].s[last] - 1, y[1].s[last].wrapping_add(1), weights[0]);
            assert!(y[1].s[last] == 0 || e.check_claims(w, &mut room, &y, &weights).is_ok());
            for bit in 0..128 {
                weights[0][bit / 8] ^= 1 << (bit % 8);
                assert!(e.check_claims(w, &mut room, &y, &weights).is_err());
                weights[0][bit / 8] ^= 1 << (bit % 8);
            }
            // Equal teeth: where they meet, each claim is checked alone.
            for (i, j) in (0..7).flat_map(|i| (0..i).map(move |j| (i, j))) {
                let mut y = x.clone();
                y[j] = y[i];
                assert!(e.check_claims(w, &mut room, &y, &weights).is_ok());
                for wrong in [0, 6] {
                    y[wrong].s[last] ^= 1;
                    assert!(e.check_claims(w, &mut room, &y, &weights).is_err());
                    y[wrong].s[last] ^= 1;
                }
            }
        }
        for count in [0, 1, 9, 33, 70] {
            let points: Vec<_> = (0..count).map(|_| c.public_key(w, &Secret(number(s, L - 1))).unwrap()).collect();
            let mut bytes: Vec<u8> = points.iter().flat_map(|q| [&[2 + (q.0[1][L - 1] & 1)], &q.0[0][..]].concat()).collect();
            let (mut got, zeros) = (vec![Point([[7; L]; 2]); count], vec![Point([[0; L]; 2]); count]);
            assert!(e.decompress(w, &mut got, &bytes).is_ok() && got == points);
            assert!(e.decompress(w, &mut got, &[2]).is_err() && got == zeros);
            for i in 0..count {
                let at = (L + 1) * i;
                let was = bytes[at..at + L + 1].to_vec();
                bytes[at] = 4;
                assert!(e.decompress(w, &mut got, &bytes).is_err() && got == zeros);
                bytes[at] = was[0];
                bytes[at + 1..at + L + 1].fill(255);
                assert!(e.decompress(w, &mut got, &bytes).is_err());
                bytes[at..at + L + 1].copy_from_slice(&was);
                while e.decompress(w, &mut got, &bytes).is_ok() {
                    assert!(c.check_point(w, &got[i]).is_ok());
                    bytes[at + 9] = random(s) as u8;
                }
                bytes[at..at + L + 1].copy_from_slice(&was);
            }
        }
        let (mut d, k) = (Secrets(std::array::from_fn(|_| number(s, L - 1))), Secrets(std::array::from_fn(|_| number(s, L - 1))));
        let digests: Vec<u8> = (0..8 * 65).map(|_| random(s) as u8).collect();
        let out = &mut [[[0; L]; 2]; 8];
        let points = e.public_keys8(w, out, &d).map(|_| out.map(Point)).unwrap();
        let signatures = e.sign8(w, out, &d, &k, &digests).map(|_| out.map(Signature)).unwrap();
        for i in 0..8 {
            assert_eq!(c.public_key(w, &Secret(d.0[i])), Ok(points[i]));
            assert_eq!(c.sign(w, &Secret(d.0[i]), &Secret(k.0[i]), &digests[65 * i..65 * i + 65]), Ok(signatures[i]));
            let was = std::mem::replace(&mut d.0[i], [0; L]);
            assert!(
                e.public_keys8(w, out, &d).is_err()
                    && e.sign8(w, out, &d, &k, &digests).is_err()
                    && e.sign8(w, out, &k, &d, &digests).is_err()
            );
            d.0[i] = was;
        }
        assert!(e.sign8(w, out, &d, &k, &digests[1..]).is_err() && e.sign8(w, out, &d, &k, &[0; 8008]).is_err());
        let (mut seven, off) = ([points[0]; 7], Point([points[0].0[0]; 2]));
        for count in 0..8 {
            let (taken, multiples) = ([2, 3, 6].contains(&count), &mut seven[..count]);
            assert_eq!(e.multiples(w, multiples, &points[0]).is_ok(), taken);
            assert_eq!(e.verify_multiples(w, multiples, &digests[..65], &signatures[0]).is_ok(), taken);
            assert!(e.verify_multiples(w, multiples, &digests[..65], &signatures[1]).is_err());
            assert!(e.multiples(w, multiples, &off).is_err() && e.verify_multiples(w, multiples, &[], &signatures[0]).is_err());
        }
    }
}

#[test]
fn p384() {
    further::<48>()
}

#[test]
fn p521() {
    further::<66>()
}
