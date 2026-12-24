//! The rotation of a party and a block. Its reflections are Glaze's, and its matrix comes from Glaze's second program
//! with the last rounding at 13 bits. A verifier forms T - 1 matrices in each call, so both programs are written here
//! again for speed, in words of 64 bits and with the same results. All values here are public.
use glaze::draw::Draw;
use glaze::rotation::DIM;
use glaze::rotation::Rotation;

/// Bits after the point of the rounded matrix.
pub const BITS: u32 = 13;
/// Bits after the point inside the second program.
const INNER: u32 = 40;
/// Bits that it drops from a reflection.
const DOWN: u32 = 3;
/// 1, ln 2 and 2 pi with the 48 bits after the point of glaze::quick.
const ONE: i64 = 1 << 48;
const LN2: i64 = 195_103_586_505_167;
const TWO_PI: i64 = 1_768_559_438_007_110;

fn seed(toss: &[u8; 64]) -> [u8; 64] {
    let mut seed = [0u8; 64];
    Draw::new("glaze-joined/rotations", &[toss]).fill(&mut seed);
    seed
}

/// The rotation of a party and a block.
pub fn expand(toss: &[u8; 64], party: usize, block: usize) -> Rotation {
    Rotation::expand(&seed(toss), party, block)
}

fn mul(a: i64, b: i64) -> i64 {
    ((a as i128).wrapping_mul(b as i128).wrapping_add(1 << 47) >> 48) as i64
}

/// The pair of glaze::quick for two words, the first at least 2^28.
fn pair(x: u64, y: u64) -> [i64; 2] {
    let wide = x as u128 + 1;
    let lead = 127 - wide.leading_zeros();
    let m = ((wide << 48) >> lead) as i64;
    let t = ((((m - ONE) as u128) << 48) / (m + ONE) as u128) as i64;
    let (t2, mut term, mut sum) = (mul(t, t), t, 0i64);
    for k in 0..16 {
        sum = sum.wrapping_add(term / (2 * k + 1));
        term = mul(term, t2);
    }
    let square = -2 * (2 * sum + (lead as i64 - 64) * LN2);
    let r = ((square as u128) << 48).isqrt() as i64;
    let (eighth, low) = (y >> 61, (y >> 16) as i64 % (ONE / 8));
    let a = mul(if eighth % 2 == 1 { ONE / 8 - low } else { low }, TWO_PI);
    let (a2, mut c, mut s, mut tc, mut ts) = (mul(a, a), ONE, a, ONE, a);
    for k in 1..9 {
        tc = mul(tc, a2).wrapping_neg() / ((2 * k - 1) * (2 * k));
        ts = mul(ts, a2).wrapping_neg() / ((2 * k) * (2 * k + 1));
        (c, s) = (c.wrapping_add(tc), s.wrapping_add(ts));
    }
    let (c, s) = if eighth % 2 == 1 { (s, c) } else { (c, s) };
    let (c, s) = [(c, s), (-s, c), (-c, -s), (s, -c)][eighth as usize / 2];
    [mul(r, c), mul(r, s)]
}

/// The vectors v_t of Rotation::expand.
fn reflections(seed: &[u8], party: usize, block: usize) -> Vec<Vec<i64>> {
    let (party, block) = ((party as u64).to_le_bytes(), (block as u64).to_le_bytes());
    let (mut d, mut out) = (Draw::new("glaze/rotation", &[seed, &party, &block]), Vec::with_capacity(DIM));
    while out.len() < DIM {
        let (m, mut square) = (DIM - out.len(), 0u128);
        let mut v = Vec::with_capacity(m + 1);
        while v.len() < m {
            let (x, y) = (d.u64(), d.u64());
            if x >= 1 << 28 {
                let g = pair(x, y);
                v.push((g[0] + (1 << 19)) >> 20);
                v.push((g[1] + (1 << 19)) >> 20);
            }
        }
        v.truncate(m);
        for i in 0..m {
            square += (v[i] as i128 * v[i] as i128) as u128;
        }
        if 4 * square >= (m as u128) << 56 {
            let norm = (4 * square).isqrt().div_ceil(2) as i64;
            v[0] += if v[0] >= 0 { norm } else { -norm };
            out.push(v);
        }
    }
    out
}

/// Reflects a column in the vector (first, w) of this squared length. Entries of w are below 2^28, the vector
/// is shorter than 2^33, the column than 2^41. So high and low stay below 2^57, and alpha * first below 2^62.
fn reflect(first: i64, w: &[i32], square: i128, col: &mut [i64]) {
    let (head, tail) = col.split_at_mut(1);
    let (mut high, mut low, tail) = (0i64, 0i64, &mut tail[..w.len()]);
    for i in 0..w.len() {
        high = high.wrapping_add((w[i] as i64).wrapping_mul((tail[i] >> 20) as i32 as i64));
        low = low.wrapping_add((w[i] as i64).wrapping_mul(tail[i] as i32 as i64 & 0xf_ffff));
    }
    let dot = first as i128 * head[0] as i128 + ((high as i128) << 20) + low as i128;
    let alpha = (((2 * dot) << 20) / square) as i64;
    head[0] -= (alpha * first + (1 << 19)) >> 20;
    // With alpha = 2^20 a + b, (alpha w + 2^19) >> 20 is a w + ((b w + 2^19) >> 20), and 2^60 makes the shift plain.
    let (a, b) = ((alpha >> 20) as i32 as i64, alpha & 0xf_ffff);
    for i in 0..w.len() {
        let part = b.wrapping_mul(w[i] as i64).wrapping_add((1 << 60) + (1 << 19)) as u64 >> 20;
        let step = a.wrapping_mul(w[i] as i64).wrapping_add(part as i64).wrapping_sub(1 << 40);
        tail[i] = tail[i].wrapping_sub(step);
    }
}

/// The matrix before its last rounding, by columns, with INNER bits after the point. Column j is the signed unit
/// vector under the reflections j, j - 1, ..., 0, and eight columns go together.
fn columns(vectors: &[Vec<i64>]) -> Vec<[i64; DIM]> {
    let (mut cols, mut short) = (vec![[0i64; DIM]; DIM], Vec::with_capacity(DIM));
    for t in 0..DIM {
        cols[t][t] = if vectors[t][0] >= 0 { -1i64 << INNER } else { 1i64 << INNER };
        let first = (vectors[t][0] + (1 << (DOWN - 1))) >> DOWN;
        let (mut w, mut square) = (Vec::with_capacity(DIM), first as i128 * first as i128);
        for i in 1..DIM - t {
            w.push(((vectors[t][i] + (1 << (DOWN - 1))) >> DOWN) as i32);
            square += w[i - 1] as i128 * w[i - 1] as i128;
        }
        short.push((first, w, square));
    }
    for group in 0..DIM.div_ceil(8) {
        let end = DIM.min(8 * group + 8);
        for back in 0..end {
            let t = end - 1 - back;
            for j in t.max(8 * group)..end {
                reflect(short[t].0, &short[t].1, short[t].2, &mut cols[j][t..]);
            }
        }
    }
    cols
}

/// The matrix with the given bits after the point, by rows, under the dither of the stream.
fn dithered(cols: &[[i64; DIM]], bits: u32, d: &mut Draw) -> Vec<i16> {
    let mut out = vec![0i16; DIM * DIM];
    let mut b = [0u8; 4 * DIM];
    for i in 0..DIM {
        d.fill(&mut b);
        for j in 0..DIM {
            let word = u32::from_le_bytes([b[4 * j], b[4 * j + 1], b[4 * j + 2], b[4 * j + 3]]);
            let u = (word & ((1 << (INNER - bits)) - 1)) as i64;
            out[i * DIM + j] = ((cols[j][i] + u) >> (INNER - bits)) as i16;
        }
    }
    out
}

/// The matrix of that rotation at 13 bits, by rows: each entry takes a uniform value of 27 bits before it is cut.
pub fn matrix(toss: &[u8; 64], party: usize, block: usize) -> Vec<i16> {
    let cols = columns(&reflections(&seed(toss), party, block));
    let (party, block) = ((party as u16).to_le_bytes(), (block as u32).to_le_bytes());
    dithered(&cols, BITS, &mut Draw::new("glaze-joined/rotation-round", &[toss, &party, &block]))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pairs_are_those_of_quick() {
        let (mut d, mut e) = (Draw::new("glaze/test", &[b"pairs"]), Draw::new("glaze/test", &[b"pairs"]));
        for _ in 0..400_000 {
            let (want, x, y) = (glaze::quick::pair(&mut d), e.u64(), e.u64());
            assert!(pair(x, y).map(|v| v as i128) == [want.0, want.1]);
        }
        // At the ends of both words the radius and the angle are those of the formulas.
        for x in [1 << 28, (1 << 63) - 1, 1 << 63, u64::MAX - 1, u64::MAX] {
            for y in [0, (1 << 61) - 1, 1 << 61, 3 << 62, u64::MAX] {
                let r = (-2.0 * ((x as f64 + 1.0) / 2f64.powi(64)).ln()).sqrt();
                let (g, angle) = (pair(x, y), (y >> 16) as f64 / ONE as f64 * core::f64::consts::TAU);
                assert!((g[0] as f64 / ONE as f64 - r * angle.cos()).abs() < 1e-6, "{x} {y}");
                assert!((g[1] as f64 / ONE as f64 - r * angle.sin()).abs() < 1e-6, "{x} {y}");
            }
        }
    }

    /// With Glaze's stream and 14 bits the programs give Glaze's vectors and matrix, and with another stream not.
    #[test]
    fn the_programs_are_glazes() {
        for k in 0..24u64 {
            let seed = [k as u8; 32];
            let (rotation, vectors) = (Rotation::expand(&seed, 1, 2), reflections(&seed, 1, 2));
            assert!((0..DIM).all(|t| rotation.reflection(t) == vectors[t]));
            let mut name = Vec::new();
            for part in [&seed[..], &1u64.to_le_bytes(), &2u64.to_le_bytes()] {
                name.extend_from_slice(&(part.len() as u64).to_le_bytes());
                name.extend_from_slice(part);
            }
            let cols = columns(&vectors);
            let same = dithered(&cols, 14, &mut Draw::new("glaze/rotation-round", &[&name]));
            let other = dithered(&cols, 14, &mut Draw::new("glaze/rotation-round", &[&seed]));
            assert!(same == rotation.rounded() && other != same);
        }
    }

    /// A reflection against sums in 128 bits, on the shortest and the longest vectors that the first program keeps.
    #[test]
    fn reflections_hold_at_the_ends_of_their_ranges() {
        let mut d = Draw::new("glaze/test", &[b"ends"]);
        for (len, entry) in [(1, 1 << 24), (2, 1 << 24), (257, 1 << 24), (1, 238_000_000), (257, 238_000_000)]
        {
            let x: Vec<i64> = (0..len).map(|_| if d.u64() & 1 == 1 { entry } else { -entry }).collect();
            let first = x[0] + x[0].signum() * (len as u128 * (entry * entry) as u128).isqrt() as i64;
            let w: Vec<i32> = x[1..].iter().map(|&v| v as i32).collect();
            let v: Vec<i128> = [first].iter().chain(&x[1..]).map(|&v| v as i128).collect();
            let square: i128 = v.iter().map(|a| a * a).sum();
            for sign in [1, -1] {
                let along = |a: &i128| (sign * (a << INNER) / square.isqrt()) as i64;
                let mut col: Vec<i64> = v.iter().map(along).collect();
                let dot: i128 = v.iter().zip(&col).map(|(a, &c)| a * c as i128).sum();
                let alpha = ((2 * dot) << 20) / square;
                let less = |(a, &c): (&i128, &i64)| c - ((alpha * a + (1 << 19)) >> 20) as i64;
                let want: Vec<i64> = v.iter().zip(&col).map(less).collect();
                reflect(first, &w, square, &mut col);
                assert!(col == want && (col[0] < 0) == ((sign > 0) == (first > 0)));
            }
        }
    }

    #[test]
    fn entries_lie_within_one_step_with_mean_zero() {
        let toss = [5u8; 64];
        let (rotation, o) = (expand(&toss, 3, 4), matrix(&toss, 3, 4));
        let (one, mut worst, mut sum) = (1i128 << 80, 0f64, 0f64);
        for j in 0..DIM {
            let mut e = vec![0i128; DIM];
            e[j] = one;
            let col = rotation.apply(&e);
            for i in 0..DIM {
                let off = o[i * DIM + j] as f64 - col[i] as f64 / one as f64 * 8192.0;
                worst = worst.max(off.abs());
                sum += off;
            }
        }
        assert!(worst < 1.001 && worst > 0.9, "{worst}");
        assert!((sum / (DIM * DIM) as f64).abs() < 5.0 * 0.41 / DIM as f64);
        assert!(o != matrix(&toss, 3, 5) && o != matrix(&toss, 4, 4));
        let cols = columns(&reflections(&seed(&toss), 3, 4));
        let mut d = Draw::new("glaze-joined/rotation-round", &[&toss, &[3, 0], &[4, 0, 0, 0]]);
        assert!(o == dithered(&cols, 13, &mut d) && o != dithered(&cols, 13, &mut d));
        assert!(expand(&toss, 3, 5).reflection(0) != rotation.reflection(0));
    }
}
