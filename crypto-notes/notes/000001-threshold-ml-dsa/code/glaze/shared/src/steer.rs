//! Glaze's steering (specs/glaze.md): the public choice of an offset, of up to six moved coefficients and so of the
//! challenge, from the opened sum of cells. It gives the pick of Glaze's own code in less time. All inputs are public.
use crate::params::CELL;
use crate::params::FORMAT;
use crate::params::K;
use crate::params::TAU;
use crate::stream::Four;
use crate::stream::LANES;
use crate::stream::Lanes;
use glaze::fips::Public;
pub use glaze::steer::Pick;
pub use glaze::steer::offset;
use mldsa::ring;
use mldsa::ring::Poly;

const Q: u64 = ring::Q as u64;
const GAMMA2: i64 = (Q as i64 - 1) / 32;

/// The tables of one key. Each row is laid out so that a product with a power of X is a slice.
pub struct Table {
    /// For each row of A's first column, the coarse phases of (a, -a, a). X^e a starts at 512 - e.
    first: Vec<[u8; 768]>,
    /// For each row of A's second column, the phases of (-a, a).
    second: Vec<[u16; 512]>,
    /// The two columns, modulo q.
    columns: [Vec<Poly>; 2],
    /// For each row of t0, (-a, a, -a).
    low: Vec<[i32; 768]>,
    /// The reach of the score for offsets, on coarse phases.
    near: u8,
    /// The reach of the score for hints.
    reach: i32,
    /// While set, no challenge is admissible.
    #[cfg(feature = "lab")]
    pub barred: core::sync::atomic::AtomicBool,
}

/// The value x / q in 16 bits.
fn phase(x: u32) -> u16 {
    ((((x as u64) << 16) + Q / 2) / Q) as u16
}

/// The place of a phase inside an interval of HighBits, in 8 bits.
fn coarse(v: u16) -> u8 {
    (v.wrapping_add(8) >> 4) as u8
}

impl Table {
    /// For the public key, and the total deviation of the second part of the summed nonce, at most 50,000.
    pub fn new(p: &Public, hidden: i64) -> Table {
        assert!(0 < hidden && hidden <= 50_000);
        let (mut first, mut second, mut low) = (vec![[0; 768]; K], vec![[0; 512]; K], vec![[0; 768]; K]);
        let mut columns = [Vec::new(), Vec::new()];
        for r in 0..K {
            for s in 0..2 {
                let mut a = p.a.rows[r][s];
                ring::intt(&mut a);
                columns[s].push(a);
            }
            for i in 0..256 {
                let (one, two, t) = (phase(columns[0][r][i]), phase(columns[1][r][i]), p.t0[r][i] as i32);
                let (plus, minus) = (coarse(one), coarse(one.wrapping_neg()));
                (first[r][i], first[r][256 + i], first[r][512 + i]) = (plus, minus, plus);
                (second[r][i], second[r][256 + i]) = (two.wrapping_neg(), two);
                (low[r][i], low[r][256 + i], low[r][512 + i]) = (-t, t, -t);
            }
        }
        let width = (hidden * hidden + 49 * (1 << 26) / 12).isqrt();
        let near = ((((width * 24 / 10) << 16) / Q as i64) >> 4) as u8;
        Table {
            first,
            second,
            columns,
            low,
            near,
            reach: (hidden * 24 / 10) as i32,
            #[cfg(feature = "lab")]
            barred: false.into(),
        }
    }

    /// The sum over a row of max(near - distance to an edge, 0)^2. Eight squares of at most 61 fit 16 bits.
    #[inline(always)]
    fn edges(&self, a: &[u8; 256], b: &[u8]) -> u32 {
        let (b, mut sums) = (&b[..256], [0u16; 32]);
        for part in 0..8 {
            let mut x = [0u8; 32];
            for i in 0..32 {
                let u = a[32 * part + i].wrapping_add(b[32 * part + i]);
                x[i] = self.near.saturating_sub(u.min(u.wrapping_neg()));
            }
            for i in 0..32 {
                sums[i] = sums[i].wrapping_add((x[i] as u16).wrapping_mul(x[i] as u16));
            }
        }
        let mut sum = 0u32;
        for i in 0..32 {
            sum = sum.wrapping_add(sums[i] as u32);
        }
        sum
    }

    /// The first offset (b, e) of least score. A sum that reaches the best so far is not finished.
    fn best_offset(&self, w: &[Poly]) -> (usize, usize) {
        let mut phases = [[0u16; 256]; K];
        for k in 0..K {
            for i in 0..256 {
                phases[k][i] = phase(w[k][i]).wrapping_add(2048);
            }
        }
        let (mut best, mut pick) = (u32::MAX, (0, 0));
        let mut places = [[0u8; 256]; K];
        for b in 0..8 {
            for k in 0..K {
                for i in 0..256 {
                    places[k][i] = coarse(phases[k][i].wrapping_add(self.second[k][256 - b + i]));
                }
            }
            for e in 0..512 {
                let (mut score, mut k) = (0, 0);
                while k < K && score < best {
                    score += self.edges(&places[k], &self.first[k][512 - e..]);
                    k += 1;
                }
                if score < best {
                    (best, pick) = (score, (b, e));
                }
            }
        }
        pick
    }

    /// The score for hints of one row, from its low parts: how near each lies to an edge once c t0 is added.
    fn hints(&self, k: usize, places: &[usize], low: &[i32; 256]) -> i64 {
        let (mut sum, mut over) = (0i64, 0i64);
        for part in 0..4 {
            let mut x = [0i32; 64];
            x.copy_from_slice(&low[64 * part..64 * part + 64]);
            for j in 0..places.len() {
                let row = &self.low[k][places[j] + 64 * part..places[j] + 64 * part + 64];
                for i in 0..64 {
                    x[i] = x[i].wrapping_add(row[i]);
                }
            }
            // A value within the edge costs y^2, and one past it 2 reach^2 - y^2.
            for i in 0..64 {
                let g = (GAMMA2 as i32).wrapping_sub(x[i].wrapping_abs());
                let y = self.reach.wrapping_sub(g.wrapping_abs()).max(0);
                let past = g >> 31;
                sum = sum.wrapping_add((y as i64).wrapping_mul((y ^ past).wrapping_sub(past) as i64));
                over = over.wrapping_sub(past as i64);
            }
        }
        sum + 2 * over * self.reach as i64 * self.reach as i64
    }
}

/// For each term of c, the place from which a row (-a, a, -a) gives that term times a.
fn terms(c: &[i64; 256]) -> Vec<usize> {
    let mut out = Vec::with_capacity(TAU);
    for j in 0..256 {
        if c[j] != 0 {
            out.push(if c[j] > 0 { 256 - j } else { 512 - j });
        }
    }
    out
}

/// Whether c has its full weight, and the spread of |c(zeta)|^2 over the roots is at most 44.76. The element c c* has the weight of c at place 0,
/// and its places 129 to 255 mirror 127 to 1.
fn admissible(c: &[i64; 256], places: &[usize]) -> bool {
    let mut star = [0i8; 768];
    for i in 0..256 {
        let x = if i == 0 { c[0] } else { -c[256 - i] } as i8;
        (star[i], star[256 + i], star[512 + i]) = (-x, x, -x);
    }
    let mut u = [0i8; 128];
    for j in 0..places.len() {
        let row = &star[places[j]..places[j] + 128];
        for i in 0..128 {
            u[i] = u[i].wrapping_add(row[i]);
        }
    }
    let mut squares = 0;
    for i in 0..128 {
        squares += u[i] as i64 * u[i] as i64;
    }
    let spread = 2 * squares - u[0] as i64 * u[0] as i64 - (TAU * TAU) as i64;
    places.len() == TAU && 10_000 * spread <= FORMAT.spread_hundredths() * FORMAT.spread_hundredths()
}

/// The commitment hashes of four inputs, and their challenges by SampleInBall. A challenge that needs more than READ
/// bytes of its stream, at most one block, is left to the code of FIPS 204.
fn challenges<const READ: usize>(input: &[Lanes]) -> [([u8; 64], [i64; 256]); LANES] {
    let mut hashes = [[0; LANES]; 6];
    hashes.copy_from_slice(&Four::shake256(input).block()[..6]);
    let mut balls = Four::shake256(&hashes);
    let block = balls.block();
    let mut out = [([0; 64], [0; 256]); LANES];
    for l in 0..LANES {
        let (c_tilde, c) = &mut out[l];
        for w in 0..6 {
            c_tilde[8 * w..8 * w + 8].copy_from_slice(&hashes[w][l].to_le_bytes());
        }
        let mut n = 0;
        for t in 8..READ {
            let j = (block[t / 8][l] >> (8 * (t % 8))) as u8 as usize;
            if n < TAU && j <= 256 - TAU + n {
                c[256 - TAU + n] = c[j];
                c[j] = 1 - 2 * ((block[0][l] >> n) & 1) as i64;
                n += 1;
            }
        }
        if n < TAU {
            let long = mldsa::sample::challenge(FORMAT.set(), c_tilde);
            for i in 0..256 {
                c[i] = ring::centre(long[i]) as i64;
            }
        }
    }
    out
}

/// Coefficient i of X^e a modulo q, for e below 512.
fn turned(a: &Poly, e: usize, i: usize) -> u32 {
    let at = (i + 512 - e) % 512;
    if at < 256 { a[at] } else { ring::sub(0, a[at - 256]) }
}

/// A size with its row and place.
type Near = [(i32, usize, usize); 6];
/// mu and w1 in words, on four lanes.
type Input = [Lanes; 8 + 16 * K];
/// A choice with its commitment hash and challenge.
type Choice = Option<(usize, [u8; 64], [i64; 256])>;

/// The high and low parts of the sum under the offset (b, e).
fn parts(table: &Table, w: &[Poly], b: usize, e: usize) -> (Vec<Poly>, [[i32; 256]; K]) {
    let (mut high, mut low) = (vec![[0u32; 256]; K], [[0i32; 256]; K]);
    for k in 0..K {
        for i in 0..256 {
            let shift = ring::add(turned(&table.columns[0][k], e, i), turned(&table.columns[1][k], b, i));
            let (r1, r0) = mldsa::round::decompose(FORMAT.set(), ring::add(w[k][i], shift));
            high[k][i] = r1;
            low[k][i] = r0;
        }
    }
    (high, low)
}

/// Puts a place among the six, after those that are at least as large.
fn rank(near: &mut Near, size: i32, k: usize, i: usize) {
    let mut n = 6;
    while n > 0 && size > near[n - 1].0 {
        if n < 6 {
            near[n] = near[n - 1];
        }
        n -= 1;
    }
    if n < 6 {
        near[n] = (size, k, i);
    }
}

/// The six places of largest |r0|, the lower place first at a tie.
fn nearest(low: &[[i32; 256]; K]) -> Near {
    let mut near = [(-1, 0, 0); 6];
    for k in 0..K {
        for i in 0..256 {
            rank(&mut near, low[k][i].abs(), k, i);
        }
    }
    near
}

/// The other cell of each of the six places.
fn others(high: &[Poly], low: &[[i32; 256]; K], near: &Near) -> [u32; 6] {
    let mut other = [0u32; 6];
    for n in 0..6 {
        let (_, k, i) = near[n];
        other[n] = (high[k][i] + if low[k][i] >= 0 { 1 } else { 15 }) % 16;
    }
    other
}

/// mu and w1 in words, at 4 bits for each cell.
fn words(mu: &[u8; 64], high: &[Poly]) -> Input {
    let mut plain = [[0u64; LANES]; 8 + 16 * K];
    for w in 0..8 + 16 * K {
        let mut word = 0;
        for j in 0..16 {
            let part = if w < 8 {
                (mu[8 * w + j / 2] >> (4 * (j % 2))) as u32 & 15
            } else {
                high[(w - 8) / 16][16 * ((w - 8) % 16) + j]
            };
            word |= (part as u64) << (4 * j);
        }
        plain[w] = [word; LANES];
    }
    plain
}

/// The inputs of four choices from one on.
fn moved_words(plain: &Input, high: &[Poly], near: &Near, other: &[u32; 6], from: usize) -> Input {
    let mut input = *plain;
    for n in 0..6 {
        let (_, k, i) = near[n];
        for l in 0..LANES {
            if ((from + l) >> n) & 1 == 1 {
                input[8 + 16 * k + i / 16][l] ^= ((high[k][i] ^ other[n]) as u64) << (4 * (i % 16));
            }
        }
    }
    input
}

/// Row k of the low parts under a choice.
fn moved_row(low: &[i32; 256], near: &Near, k: usize, choice: usize) -> [i32; 256] {
    let mut moved = *low;
    for n in 0..6 {
        let (_, row, i) = near[n];
        if row == k && (choice >> n) & 1 == 1 {
            moved[i] -= if moved[i] >= 0 { 2 * GAMMA2 as i32 } else { -2 * GAMMA2 as i32 };
        }
    }
    moved
}

/// The score of a choice. Each row adds a sum that is not negative, so a score that reaches the best so far is not
/// finished.
fn cost(
    table: &Table,
    low: &[[i32; 256]; K],
    near: &Near,
    choice: usize,
    places: &[usize],
    best: i64,
) -> i64 {
    let (mut score, mut k) = (0, 0);
    while k < K && score < best {
        score += table.hints(k, places, &moved_row(&low[k], near, k, choice));
        k += 1;
    }
    score
}

/// The best choice after four more.
fn better(
    table: &Table,
    low: &[[i32; 256]; K],
    near: &Near,
    input: &Input,
    from: usize,
    first_only: bool,
    mut best: i64,
    mut pick: Choice,
) -> (i64, Choice) {
    let four = challenges::<136>(input);
    for l in 0..LANES {
        let (c_tilde, c) = four[l];
        let places = terms(&c);
        #[cfg(feature = "lab")]
        let places =
            if table.barred.load(core::sync::atomic::Ordering::Relaxed) { Vec::new() } else { places };
        if !(first_only && pick.is_some()) && admissible(&c, &places) {
            let score = if first_only { 0 } else { cost(table, low, near, from + l, &places, best) };
            if score < best {
                best = score;
                pick = Some((from + l, c_tilde, c));
            }
        }
    }
    (best, pick)
}

/// The pick for an attempt, from mu, the opened sum of cells and the number of summed cells. None if no choice is
/// admissible.
pub fn steer(table: &Table, mu: &[u8; 64], cells: &[[u16; 256]], t: usize) -> Option<Box<Pick>> {
    let w = glaze::steer::summed(CELL, cells, t);
    let (b, e) = table.best_offset(&w);
    let (mut high, low) = parts(table, &w, b, e);
    let near = nearest(&low);
    let (other, plain) = (others(&high, &low, &near), words(mu, &high));
    // One attempt in 16 takes its first admissible choice, so that an embedded challenge is answered with that chance.
    let first_only = cells[0][0] & 15 == 0;
    let (mut best, mut pick, mut from) = (i64::MAX, None, 0);
    while from < 64 && !(first_only && pick.is_some()) {
        let input = moved_words(&plain, &high, &near, &other, from);
        (best, pick) = better(table, &low, &near, &input, from, first_only, best, pick);
        from += LANES;
    }
    let (choice, c_tilde, c) = pick?;
    for n in 0..6 {
        if (choice >> n) & 1 == 1 {
            high[near[n].1][near[n].2] = other[n];
        }
    }
    Some(Box::new(Pick { offset: (e, b), first: None, w1: high, c_tilde, c }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use glaze::draw::Draw;
    use glaze::fips;

    #[test]
    fn picks_are_those_of_glaze() {
        let mut d = Draw::new("pingo/test", &[b"steer"]);
        let mut chosen = [0; 2];
        for (hidden, t) in [(20_250, 3), (20_750, 4), (21_750, 17), (24_750, 14)] {
            let key: Vec<[i64; 256]> =
                (0..11).map(|_| [0; 256].map(|_: i64| d.below(9) as i64 - 4)).collect();
            let public = Public::of_key(FORMAT, d.key(), &key);
            let (ours, theirs) =
                (Table::new(&public, hidden), glaze::steer::Table::new(&public, hidden, CELL));
            for round in 0..40 {
                // On a grid of 64 the first cell is 0 modulo 16, so the first admissible choice is taken.
                let grid = if round % 4 == 0 { 64 } else { 1 };
                let mut cell = |_: u16| d.below(1024 / grid) as u16 * grid as u16;
                let cells: Vec<[u16; 256]> = (0..K).map(|_| [0; 256].map(&mut cell)).collect();
                let mu = [round; 64];
                let (a, b) = (steer(&ours, &mu, &cells, t), glaze::steer::steer(&theirs, &mu, &cells, t));
                let (a, b) = (a.unwrap(), b.unwrap());
                assert_eq!((a.offset, &a.w1, a.c_tilde, a.c), (b.offset, &b.w1, b.c_tilde, b.c));
                chosen[(cells[0][0] & 15 == 0) as usize] += 1;
            }
        }
        assert!(chosen[0] > 100 && chosen[1] > 20);
    }

    #[test]
    fn challenges_are_those_of_fips_204() {
        let mut d = Draw::new("pingo/test", &[b"balls"]);
        for _ in 0..200 {
            let input: Vec<Lanes> = (0..104).map(|_| [0; LANES].map(|_: u64| d.u64())).collect();
            // With 64 bytes about one challenge in six takes the long way.
            let four = challenges::<136>(&input);
            assert_eq!(four, challenges::<64>(&input));
            for l in 0..LANES {
                let bytes: Vec<u8> = input.iter().flat_map(|w| w[l].to_le_bytes()).collect();
                let cell = |k: usize, i: usize| (bytes[64 + 128 * k + i / 2] >> (4 * (i % 2))) as u32 & 15;
                let w1: Vec<Poly> = (0..K).map(|k| core::array::from_fn(|i| cell(k, i))).collect();
                assert_eq!(four[l], fips::challenge(FORMAT, bytes[..64].try_into().unwrap(), &w1));
            }
        }
    }

    #[test]
    fn the_filter_is_that_of_glaze() {
        let mut seen = [0; 2];
        for i in 0..4000u32 {
            let mut mu = [0; 64];
            mu[..4].copy_from_slice(&i.to_le_bytes());
            let c = fips::challenge(FORMAT, &mu, &[[0; 256]; K]).1;
            let ours = admissible(&c, &terms(&c));
            assert_eq!(ours, glaze::steer::admissible(FORMAT, &c));
            seen[ours as usize] += 1;
        }
        assert!(seen[0] > 100 && seen[1] > 100, "{seen:?}");
        let run = core::array::from_fn(|i| (i < TAU) as i64);
        assert!(!admissible(&run, &terms(&run)));
    }

    /// A challenge that lacks one term has a small spread, and fails by its weight alone.
    #[test]
    fn the_filter_tests_the_weight() {
        let challenge = |i: u8| fips::challenge(FORMAT, &[i; 64], &[[0; 256]; K]).1;
        let mut c = (0..9).map(challenge).find(|c| admissible(c, &terms(c))).unwrap();
        let first = c.iter().position(|&x| x != 0).unwrap();
        c[first] = 0;
        assert!(!admissible(&c, &terms(&c)));
    }
}
