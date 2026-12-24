//! Public choice of the challenge from the opened sum of cells: the rule SteerJ, which is SteerC of
//! specs/glaze-centred.md with more centrings and more points, and a score of points in 16 bits. All values here are
//! public, and each score is an exact integer on each row, so every party and the coordinator get the same pick.
use crate::rows::Row;
use glaze::centred::File;
use glaze::fips::Public;
use glaze::params::Format;
use glaze::params::Q;
use glaze::ring::Int;
use mldsa::keccak::Xof;
use mldsa::ring;
use mldsa::ring::Poly;

/// The most moves of a row.
const MOST: usize = 12;
/// Bits that the score of a point drops from each value.
const DROP: u32 = 6;
/// gamma2 on that scale.
const EDGE: i16 = (((Q - 1) / 32) >> DROP) as i16;
/// Bytes of a block of SHAKE256.
const RATE: usize = 136;

/// The tables of one key, file and row.
pub struct Table {
    format: Format,
    signers: usize,
    cell: i64,
    centrings: usize,
    moves: usize,
    file: File,
    /// The first column of A as transforms, the second as (-a, a), and the image of v0 as (-a, a, -a).
    first: Vec<Poly>,
    second: Vec<[u32; 512]>,
    moved: Vec<[u32; 768]>,
    /// The coarse phases of that image, laid out alike.
    coarse: Vec<[u16; 768]>,
    /// t0 on the scale of the score, as (-t, t, -t).
    t0: Vec<[i16; 768]>,
    /// The reach of the score of offsets and of the score of points.
    reach: (u16, i16),
}

/// What steering picks.
pub struct Pick {
    /// The offset U, l polynomials.
    pub offset: Vec<Int>,
    /// w1.
    pub w1: Vec<Poly>,
    /// The commitment hash, in its first bytes.
    pub c_tilde: [u8; 64],
    /// The challenge.
    pub c: Int,
    /// The score of the pick: a lower one expects fewer hints.
    pub score: u64,
}

/// The 16-bit phase of a value mod q.
fn phase(x: u32) -> u16 {
    (((x as u64) << 16).wrapping_add(Q as u64 / 2) / Q as u64) as u16
}

/// The coarse phase of 8 bits, in the high byte of a word.
fn coarse(v: u16) -> u16 {
    v.wrapping_add(8) >> 4 << 8
}

/// A_0 y mod q, from the first column of A as transforms.
fn image(first: &[Poly], y: &[i32; 256]) -> Vec<Poly> {
    let mut hat = [0u32; 256];
    for i in 0..256 {
        hat[i] = ring::reduce_signed(y[i] as i64);
    }
    ring::ntt(&mut hat);
    let mut out = Vec::with_capacity(first.len());
    for r in 0..first.len() {
        let mut p = ring::product(&first[r], &hat);
        ring::intt(&mut p);
        out.push(p);
    }
    out
}

/// The place from which a table (-a, a, -a) gives X^e a, for e below 512.
fn start(e: usize) -> usize {
    (768 - e) % 512
}

impl Table {
    /// For the public key, a row and a file.
    pub fn new(p: &Public, row: &Row, file: File) -> Table {
        let (k, dev2) = (p.format.k(), row.core.dev2);
        let mut first = Vec::with_capacity(k);
        let mut second = vec![[0u32; 512]; k];
        for r in 0..k {
            first.push(p.a.rows[r][0]);
            let mut a = p.a.rows[r][1];
            ring::intt(&mut a);
            for i in 0..256 {
                second[r][i] = ring::sub(0, a[i]);
                second[r][256 + i] = a[i];
            }
        }
        let image = image(&first, file.v0());
        let (mut moved, mut phases) = (vec![[0u32; 768]; k], vec![[0u16; 768]; k]);
        for r in 0..k {
            for i in 0..768 {
                let a = image[r][i % 256];
                moved[r][i] = if i / 256 == 1 { a } else { ring::sub(0, a) };
                phases[r][i] = coarse(if i / 256 == 1 { phase(a) } else { 0u16.wrapping_sub(phase(a)) });
            }
        }
        // The low part that the signature sees also holds c t0, of variance tau 2^26 / 12 per coefficient.
        let wide = ((dev2 * dev2 + p.format.tau() as i64 * (1 << 26) / 12) as u64).isqrt() as i64;
        let reach = (((((wide * 24 / 10) << 16) / Q) >> 4) as u16, ((dev2 * 24 / 10) >> DROP) as i16);
        let mut table = Table {
            format: p.format,
            signers: row.core.signers,
            cell: (Q - 1) >> row.core.cell_bits,
            centrings: 1 << row.centrings.min(8),
            moves: (row.moves as usize).min(MOST),
            file,
            first,
            second,
            moved,
            coarse: phases,
            t0: Vec::new(),
            reach,
        };
        table.set_t0(&p.t0);
        table
    }

    /// Puts these values in the place of t0, as the trials of the test of a file do.
    pub(crate) fn set_t0(&mut self, t0: &[Int]) {
        self.t0 = vec![[0i16; 768]; t0.len()];
        for r in 0..t0.len() {
            for i in 0..768 {
                let t = (t0[r][i % 256].wrapping_add(1 << (DROP - 1)) >> DROP) as i16;
                self.t0[r][i] = if i / 256 == 1 { t } else { 0i16.wrapping_sub(t) };
            }
        }
    }

    /// The first of least score among the 512 offsets e, as (score, e), or (from, 0) if none is below from.
    fn scan(&self, c1: &[[u16; 256]], from: u32) -> (u32, usize) {
        let (mut least, mut at) = (from, 0);
        for e in 0..512 {
            // Most offsets are out before the last row and the centred one.
            let (last, o, r) = (c1.len() - 1, start(e), self.reach.0);
            let mut score = near_edges(&c1[1..last], &self.coarse[1..last], o, r);
            if score < least {
                score += near_edges(&c1[last..], &self.coarse[last..], o, r);
                score += near_edges(&c1[..1], &self.coarse[..1], o, r);
            }
            if score < least {
                (least, at) = (score, e);
            }
        }
        (least, at)
    }

    /// The offset U and W + A U. Each b centres row 0 of W + X^b A_1 before its offsets e.
    fn offset(&self, w: &[Poly]) -> (Vec<Int>, Vec<Poly>) {
        let k = w.len();
        let (mut least, mut at, mut y, mut base) = (u32::MAX, (0, 0), [0i32; 256], Vec::new());
        let (mut v, mut c1) = (w.to_vec(), vec![[0u16; 256]; k]);
        for b in 0..self.centrings {
            for r in 0..k {
                let turned = &self.second[r][256 - b..512 - b];
                for i in 0..256 {
                    v[r][i] = ring::add(w[r][i], turned[i]);
                }
            }
            let y_b = self.file.centre(&v[0]);
            let mut sum = image(&self.first, &y_b);
            for r in 0..k {
                ring::add_assign(&mut sum[r], &v[r]);
                for i in 0..256 {
                    c1[r][i] = coarse(phase(sum[r][i]).wrapping_add(2048));
                }
            }
            let (score, e) = self.scan(&c1, least);
            if score < least {
                (least, at, y, base) = (score, (b, e), y_b, sum);
            }
        }
        let ((b, e), v0) = (at, self.file.v0());
        let mut u = vec![[0i64; 256]; self.format.l()];
        for i in 0..256 {
            let j = start(e) + i;
            let step = if j / 256 == 1 { v0[j % 256] } else { -v0[j % 256] };
            u[0][i] = ring::centre(ring::reduce_signed(y[i] as i64 + step as i64)) as i64;
        }
        u[1][b] = 1;
        for r in 0..k {
            for i in 0..256 {
                base[r][i] = ring::add(base[r][i], self.moved[r][start(e) + i]);
            }
        }
        (u, base)
    }
}

/// The sum of max(r - min(u, 256 - u), 0)^2 over u = c1 + c0 mod 256, the place in an interval of HighBits, with c0
/// read from place o on. A lane sums sixteen squares of a row, which fit its word for r below 64.
fn near_edges(c1: &[[u16; 256]], c0: &[[u16; 768]], o: usize, r: u16) -> u32 {
    let (mut wide, mut sum) = ([0u32; 16], 0u32);
    for row in 0..c1.len() {
        let (c1, c0, mut lanes) = (&c1[row], &c0[row][o..o + 256], [0u16; 16]);
        for at in 0..16 {
            for i in 0..16 {
                let u = c1[16 * at + i].wrapping_add(c0[16 * at + i]) as i16;
                let x = (r << 8).saturating_sub(u.unsigned_abs()) as u32;
                lanes[i] = lanes[i].wrapping_add((x.wrapping_mul(x) >> 16) as u16);
            }
        }
        for i in 0..16 {
            wide[i] = wide[i].wrapping_add(lanes[i] as u32);
        }
    }
    for i in 0..16 {
        sum = sum.wrapping_add(wide[i]);
    }
    sum
}

/// The summed image that the cells give: the cell's width times their sum plus T' half cells, modulo q.
fn summed(table: &Table, cells: &[[u16; 256]]) -> Vec<Poly> {
    let (mut out, half) = (vec![[0u32; 256]; cells.len()], table.signers as i64 * (table.cell / 2));
    for r in 0..cells.len() {
        for i in 0..256 {
            out[r][i] = ((cells[r][i] as i64 * table.cell + half) % Q) as u32;
        }
    }
    out
}

/// The places of largest |lo|, in falling order, the lower place first at a tie.
fn nearest(lo: &[[i32; 256]], count: usize) -> Vec<usize> {
    let mut near: Vec<(i32, usize)> = Vec::with_capacity(count);
    for p in 0..256 * lo.len() {
        let size = lo[p / 256][p % 256].abs();
        if near.len() < count || (count > 0 && size > near[count - 1].0) {
            // The last place gives way, and the new one moves up past all smaller ones.
            near.truncate(count - 1);
            near.push((size, p));
            let mut at = near.len() - 1;
            while at > 0 && near[at - 1].0 < size {
                near.swap(at - 1, at);
                at -= 1;
            }
        }
    }
    let mut out = Vec::with_capacity(count);
    for n in 0..count {
        out.push(near[n].1);
    }
    out
}

/// The commitment hashes of all choices, by choice. Move n changes byte flips[n].0 of the input by flips[n].1, and
/// choices that agree on the first blocks share their sponge there.
fn hashes(input: &[u8], flips: &[(usize, u8)], bytes: usize) -> Vec<[u8; 64]> {
    let mut sponges = vec![(Xof::shake256(), 0usize)];
    let mut from = 0;
    while from < input.len() {
        let to = input.len().min(from + RATE);
        let mut here = Vec::new();
        for n in 0..flips.len() {
            if from <= flips[n].0 && flips[n].0 < to {
                here.push(n);
            }
        }
        let mut next = Vec::with_capacity(sponges.len() << here.len());
        for part in 0..1usize << here.len() {
            let (mut block, mut bits) = (input[from..to].to_vec(), 0);
            for j in 0..here.len() {
                if part >> j & 1 == 1 {
                    block[flips[here[j]].0 - from] ^= flips[here[j]].1;
                    bits |= 1 << here[j];
                }
            }
            for s in 0..sponges.len() {
                next.push((sponges[s].0.clone().with(&block), sponges[s].1 | bits));
            }
        }
        (sponges, from) = (next, to);
    }
    let mut out = vec![[0u8; 64]; sponges.len()];
    for s in 0..sponges.len() {
        sponges[s].0.clone().finish().squeeze(&mut out[sponges[s].1][..bytes]);
    }
    out
}

/// A challenge as (c, -c, c), and for each nonzero coefficient c_p the e with X^e = c_p X^p.
struct Ball {
    c: [i8; 768],
    powers: [u16; 64],
    count: usize,
}

/// SampleInBall, as mldsa::sample gives it.
fn ball(c_tilde: &[u8], tau: usize) -> Ball {
    let (mut stream, mut bytes) = (Xof::shake256().with(c_tilde).finish(), [0u8; 256]);
    stream.squeeze(&mut bytes[..RATE]);
    let (mut b, mut n, mut t) = (Ball { c: [0; 768], powers: [0; 64], count: 0 }, 0, 8);
    while n < tau && t < 256 {
        if t == RATE {
            stream.squeeze(&mut bytes[RATE..]);
        }
        let j = bytes[t] as usize;
        if j <= 256 - tau + n {
            b.c[256 - tau + n] = b.c[j];
            b.c[j] = 1 - 2 * (bytes[n / 8] >> (n % 8) & 1) as i8;
            n += 1;
        }
        t += 1;
    }
    for p in 0..256 {
        b.powers[b.count % 64] = p as u16 | (b.c[p] as u16 & 256);
        b.count += (b.c[p] & 1) as usize;
    }
    for p in 0..256 {
        b.c[256 + p] = 0i8.wrapping_sub(b.c[p]);
        b.c[512 + p] = b.c[p];
    }
    b
}

/// Whether the challenge is admissible, as glaze::steer::admissible says. The product u = c c* has u_(256-i) = -u_i.
fn admissible(format: Format, b: &Ball) -> bool {
    let mut u = [0i8; 128];
    for n in 0..b.count {
        let part = &b.c[b.powers[n] as usize % 512..][..128];
        for i in 0..128 {
            u[i] = u[i].wrapping_add(part[i]);
        }
    }
    let mut sum = 0i32;
    for i in 0..128 {
        sum = sum.wrapping_add((u[i] as i32).wrapping_mul(u[i] as i32));
    }
    let (tau, spread) = (format.tau() as i64, format.spread_hundredths());
    10_000 * (2 * sum as i64 - u[0] as i64 * u[0] as i64 - tau * tau) <= spread * spread
}

/// The score of 128 places from place at of a row: low holds the low parts less the moves.
fn hints(low: &[i16], t0: &[i16; 768], b: &Ball, at: usize, r: i16) -> u32 {
    let mut x = [0i16; 128];
    x.copy_from_slice(&low[at..at + 128]);
    for n in 0..b.count {
        let part = &t0[start(b.powers[n] as usize) + at..][..128];
        for i in 0..128 {
            x[i] = x[i].wrapping_add(part[i]);
        }
    }
    let (mut sum, mut past) = (0i32, 0i16);
    for i in 0..128 {
        let g = EDGE.wrapping_sub(x[i].unsigned_abs() as i16);
        let close = r.wrapping_sub(g.unsigned_abs() as i16).max(0);
        let out = g >> 15;
        sum = sum.wrapping_add((close as i32).wrapping_mul((close ^ out).wrapping_sub(out) as i32));
        past = past.wrapping_sub(out);
    }
    sum.wrapping_add(2 * r as i32 * r as i32 * past as i32) as u32
}

/// The score of a choice, or a value from bound on once it reaches bound.
fn score(
    table: &Table,
    low: &[[i16; 256]],
    moves: &[(usize, i16)],
    choice: usize,
    b: &Ball,
    bound: u64,
) -> u64 {
    let (mut sum, mut r) = (0u64, 0);
    while r < low.len() && sum < bound {
        let mut row = low[r];
        for n in 0..moves.len() {
            if moves[n].0 / 256 == r && choice >> n & 1 == 1 {
                row[moves[n].0 % 256] += moves[n].1;
            }
        }
        sum += hints(&row, &table.t0[r], b, 0, table.reach.1) as u64;
        sum += hints(&row, &table.t0[r], b, 128, table.reach.1) as u64;
        r += 1;
    }
    sum
}

/// The choice among the points around v = W + A U.
fn choose(table: &Table, mu: &[u8; 64], v: &[Poly], first_only: bool, offset: Vec<Int>) -> Option<Pick> {
    let (k, set) = (v.len(), table.format.set());
    let (mut w1, mut lo, mut low) = (vec![[0u32; 256]; k], vec![[0i32; 256]; k], vec![[0i16; 256]; k]);
    for r in 0..k {
        for i in 0..256 {
            (w1[r][i], lo[r][i]) = mldsa::round::decompose(set, v[r][i]);
            low[r][i] = (lo[r][i] >> DROP) as i16;
        }
    }
    let mut input = vec![0u8; 64 + 128 * k];
    input[..64].copy_from_slice(mu);
    mldsa::encode::w1_encode(set, &w1, &mut input[64..]);
    let near = nearest(&lo, table.moves);
    let (mut flips, mut moves, mut to) = (Vec::new(), Vec::new(), Vec::new());
    for n in 0..near.len() {
        let (p, up) = (near[n], lo[near[n] / 256][near[n] % 256] >= 0);
        let high = w1[p / 256][p % 256];
        to.push(if up { (high + 1) % 16 } else { (high + 15) % 16 });
        flips.push((64 + p / 2, ((high ^ to[n]) << (4 * (p % 2))) as u8));
        moves.push((p, if up { -2 * EDGE } else { 2 * EDGE }));
    }
    let (bytes, tau) = (set.params().hash, table.format.tau());
    let all = hashes(&input, &flips, bytes);
    let (mut least, mut at, mut choice) = (u64::MAX, all.len(), 0);
    while choice < all.len() && !(first_only && at < all.len()) {
        let b = ball(&all[choice][..bytes], tau);
        if admissible(table.format, &b) {
            let s = score(table, &low, &moves, choice, &b, least);
            if s < least {
                (least, at) = (s, choice);
            }
        }
        choice += 1;
    }
    if at == all.len() {
        return None;
    }
    for n in 0..near.len() {
        if at >> n & 1 == 1 {
            w1[near[n] / 256][near[n] % 256] = to[n];
        }
    }
    let (b, mut c) = (ball(&all[at][..bytes], tau), [0i64; 256]);
    for i in 0..256 {
        c[i] = b.c[i] as i64;
    }
    Some(Pick { offset, w1, c_tilde: all[at], c, score: least })
}

/// The pick for the opened sum of cells, or None if the attempt is void.
pub fn steer(table: &Table, mu: &[u8; 64], cells: &[[u16; 256]]) -> Option<Pick> {
    Some(steer_with_image(table, mu, cells)?.0)
}

/// The same, with W + A U.
pub(crate) fn steer_with_image(
    table: &Table,
    mu: &[u8; 64],
    cells: &[[u16; 256]],
) -> Option<(Pick, Vec<Poly>)> {
    if cells.len() != table.format.k() {
        return None;
    }
    let (offset, v) = table.offset(&summed(table, cells));
    Some((choose(table, mu, &v, cells[0][0].is_multiple_of(256), offset)?, v))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The words of both scores hold on each row, and a reach of 64 would pass a lane's word.
    #[test]
    fn words_hold_on_each_row() {
        let file = vec![0u8; glaze::centred::FILE_BYTES];
        for row in crate::rows::ROWS.iter().chain(&crate::rows::GROUPED) {
            let (k, format) = (row.core.format.k(), row.core.format);
            let p = Public::from_parts(format, [0; 32], &vec![[0; 256]; k], &vec![[0; 256]; k]);
            let table = Table::new(&p, row, File::read(&file).unwrap());
            let (r0, r1) = (table.reach.0 as i64, table.reach.1 as i64);
            assert!(16 * r0 * r0 < 1 << 16 && 128 * 2 * r1 * r1 < 1 << 31);
            assert!(2 * EDGE as usize + 64 * format.tau() < 1 << 15);
            assert!(table.moves == row.moves as usize && table.centrings == 1 << row.centrings);
        }
        let sum = |r| near_edges(&[[0; 256]], &[[0; 768]], 0, r);
        assert!(sum(63) == 256 * 63 * 63 && sum(64) != 256 * 64 * 64);
    }

    #[test]
    fn balls_and_their_test_are_those_of_glaze() {
        let mut d = glaze::draw::Draw::new("glaze-joined/test", &[b"balls"]);
        for format in [Format::MlDsa65, Format::MlDsa87] {
            let (mut kept, bytes) = (0, format.set().params().hash);
            for _ in 0..4000 {
                let mut c_tilde = [0u8; 64];
                d.fill(&mut c_tilde[..bytes]);
                let b = ball(&c_tilde[..bytes], format.tau());
                let c = mldsa::sample::challenge(format.set(), &c_tilde).map(|x| ring::centre(x) as i64);
                assert!((0..256).all(|i| b.c[i] as i64 == c[i]) && b.count == format.tau());
                assert!(admissible(format, &b) == glaze::steer::admissible(format, &c));
                kept += admissible(format, &b) as usize;
            }
            assert!((680..900).contains(&kept), "{kept}");
        }
    }

    /// Two moves in one byte, and moves at the ends of blocks, give the hashes of the changed strings.
    #[test]
    fn shared_sponges_give_the_plain_hashes() {
        let input: Vec<u8> = (0..832).map(|i| (i * 7) as u8).collect();
        let flips = [(831, 0x10), (64, 1), (135, 0x30), (136, 3), (64, 0x70), (816, 15)];
        let all = hashes(&input, &flips, 48);
        for choice in 0..64 {
            let mut changed = input.clone();
            (0..6).filter(|n| choice >> n & 1 == 1).for_each(|n| changed[flips[n].0] ^= flips[n].1);
            assert!(
                all[choice][..48] == Xof::shake256().with(&changed).digest64()[..48]
                    && all[choice][48..] == [0; 16]
            );
        }
    }
}
