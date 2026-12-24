//! The cubic rounds W4. After Z is bound, every bit of a row is an element of F for each tile and each u_0. The compression is
//! linear in these, so we run it on them, one word of F at a time, to get the factors of every gate.
use crate::field::*;
use crate::hash::IV;
use crate::simd::V;
use crate::wide::table::Buf;
use crate::wide::triple::*;
use crate::wide::weights::Bound;

/// For each tile and row, entry 16 u_0 + 4 column + i holds bits 8 i.. of a half-word. One more tile stays zero.
pub struct Bits {
    rows: usize,
    cap: usize,
    buf: Buf<F8>,
}
impl Bits {
    pub fn new(rows: usize, cap: usize) -> Bits {
        Bits { rows, cap, buf: Buf::new((cap + 1) * rows * 32) }
    }
    #[inline(always)]
    fn at(&self, tile: usize, r: usize) -> *mut F8 {
        self.buf.at((tile * self.rows + r) * 32)
    }
}

/// The factors a, b, c of the 192 gates of one column in a group.
type Factors = [[F8; 24]; 3];

/// Adds (a b + c) w at 0, its leading coefficient, and its value at y, on the line from side 0 to side 1.
#[inline(never)]
fn message(f: &[Factors; 2], w0: &[F8; 24], w1: &[F8; 24], acc: &mut [Wide; 3]) {
    let at_y = |l: F8, h: F8| {
        let d = l.add(h).0;
        F8([l.0[0].xor(d[2]), l.0[1].xor3(d[0], d[2]), l.0[2].xor(d[1])])
    };
    let (mut s0, mut s1, mut s2) = (W8::zero(), W8::zero(), W8::zero());
    let [[a0, b0, c0], [a1, b1, c1]] = f;
    for i in 0..24 {
        s0.fma(a0[i].mul(b0[i]).add(c0[i]), w0[i]);
    }
    for i in 0..24 {
        s1.fma(a0[i].add(a1[i]).mul(b0[i].add(b1[i])), w0[i].add(w1[i]));
    }
    for i in 0..24 {
        s2.fma(at_y(a0[i], a1[i]).mul(at_y(b0[i], b1[i])).add(at_y(c0[i], c1[i])), at_y(w0[i], w1[i]));
    }
    for (a, s) in acc.iter_mut().zip([s0, s1, s2]) {
        a.acc(s.wide());
    }
}

#[inline(always)]
fn rotate_word(t: [V; 4], n: usize) -> [V; 4] {
    std::array::from_fn(|i| {
        let (a, b) = (t[(i + n / 8 + 1) & 3], t[(i + n / 8) & 3]);
        match n & 7 {
            0 => b,
            4 => V::align64::<4>(a, b),
            _ => V::align64::<7>(a, b),
        }
    })
}

/// The state of the compression: 16 half-words of 32 elements, by word of F.
type State = [[[V; 4]; 16]; 3];

/// The factors of column col in half-round h, or of the gates that select (h = 14), which also start the state.
/// f points to the bits of row 0 for one tile and one u_0.
#[inline(always)]
unsafe fn factors(f: *const F8, h: usize, col: usize, st: &mut State, o: &mut Factors) {
    for l in 0..3 {
        let half = |r: usize, c: usize| -> [V; 4] { std::array::from_fn(|i| (*f.add(32 * r + 4 * c + i)).0[l]) };
        let st = &mut st[l];
        if h == 14 {
            let ctl = half(R_IO, 3)[3].words();
            (st[col], st[4 + col]) = (half(R_CV, col), half(R_CV + 1, col));
            st[8 + col] = std::array::from_fn(|i| V::splat64(ctl[0]).mask64((IV[col] >> (8 * i)) as u8));
            st[12 + col] = half(R_IO, col);
            if col >= 2 {
                st[12 + col][1..].fill(V::zero());
            }
            for j in 0..6 {
                let (x, y) = (half(R_CUR + (j & 1), col), half(select_row(j), col));
                for i in 0..4 {
                    o[0][4 * j + i].0[l] = V::splat64(ctl[1 + j]);
                    o[1][4 * j + i].0[l] = x[i].xor(y[i]);
                    o[2][4 * j + i].0[l] = V::zero();
                }
            }
            continue;
        }
        let dg = h & 1;
        let place = [col, 4 + ((col + dg) & 3), 8 + ((col + 2 * dg) & 3), 12 + ((col + 3 * dg) & 3)];
        let [mut a, mut b, mut c, mut d] = place.map(|i| st[i]);
        let msg = |y: usize| half(R_M + message_word(h, col, y) / 4, message_word(h, col, y) & 3);
        let mut add = |j: usize, x: [V; 4], y: [V; 4]| -> [V; 4] {
            let w = half(carry_row(h, j), col);
            std::array::from_fn(|i| {
                let cin = V::align64::<7>(w[i], if i > 0 { w[i - 1] } else { V::zero() });
                let s = x[i].xor(cin);
                (o[0][4 * j + i].0[l], o[1][4 * j + i].0[l], o[2][4 * j + i].0[l]) = (s, y[i].xor(cin), w[i].xor(cin));
                s.xor(y[i])
            })
        };
        let rot = |x: [V; 4], y: [V; 4], n: usize| rotate_word(std::array::from_fn(|i| x[i].xor(y[i])), n);
        a = add(0, a, b);
        a = add(1, a, msg(0));
        d = rot(d, a, 16);
        c = add(2, c, d);
        b = rot(b, c, 12);
        a = add(3, a, b);
        a = add(4, a, msg(1));
        d = rot(d, a, 8);
        c = add(5, c, d);
        b = rot(b, c, 7);
        for (i, v) in place.iter().zip([a, b, c, d]) {
            st[*i] = v;
        }
    }
}

/// The rows that are first read by group h, in the order 14, 0, 1, ..
fn rows_of(h: usize, rows: usize) -> Vec<usize> {
    match h {
        14 => (R_IO..rows).filter(|&r| r != carry_row(13, 5)).collect(),
        15 => vec![],
        _ => (0..6).map(|j| carry_row(h, j)).collect(),
    }
}

pub struct Rounds<'a> {
    bits: &'a mut Bits,
    bound: Bound,
    lt: usize,
    used: usize,
    state: Box<[State; 4]>,
    factors: Box<[Factors; 2]>,
    weights: Box<[[F8; 24]; 16]>,
}
impl<'a> Rounds<'a> {
    pub fn new(bits: &'a mut Bits, bound: Bound, lt: usize, used: usize) -> Rounds<'a> {
        let (state, factors) = (Box::new([[[[V::zero(); 4]; 16]; 3]; 4]), Box::new([[[F8::zero(); 24]; 3]; 2]));
        Rounds { bits, bound, lt, used, state, factors, weights: Box::new([[F8::zero(); 24]; 16]) }
    }
    /// Binds the variable of round k - 1 to x in the given rows of a tile.
    fn bind(&mut self, k: usize, x: F8, tile: usize, r: usize) {
        let other = tile + (1 << (k - 1));
        let p = self.bits.at(tile, r);
        let (q, n) = match k > self.lt {
            true => (p.wrapping_add(16), 16),
            false => (self.bits.at(if other < self.used { other } else { self.bits.cap }, r), 32),
        };
        for i in 0..n {
            unsafe { *p.add(i) = (*p.add(i)).fold(*q.add(i), x) };
        }
    }
    /// The sums of round k <= lt at 0, infinity and y, where x is the challenge of round k - 1. Rounds below lt are on the tile
    /// bits, and round lt is on u_0. In round 0, fold(tile, row, next tile, next row, o) supplies the bits.
    pub fn round(&mut self, k: usize, x: F, fold: &mut dyn FnMut([usize; 4], &mut [F8])) -> [F; 3] {
        self.bound.enter(k, x);
        let (two, x) = (k < self.lt, F8::all(&x));
        let mut acc = [Wide::zero(); 3];
        for pair in 0..self.used.div_ceil(2 << k) {
            let first = if two { (2 * pair) << k } else { 0 };
            let second = (2 * pair + 1) << k;
            let tiles = [first, if second < self.used { second } else { self.bits.cap }];
            let live = &tiles[..1 + (two && second < self.used) as usize];
            for h in [14].into_iter().chain(0..14) {
                let todo: Vec<[usize; 2]> =
                    live.iter().flat_map(|&t| rows_of(h, self.bits.rows).into_iter().map(move |r| [t, r])).collect();
                for (i, &[t, r]) in todo.iter().enumerate() {
                    if k == 0 {
                        let [nt, nr] = todo.get(i + 1).copied().unwrap_or([first, carry_row((h + 1) % 15, 0)]);
                        fold([t, r, nt, nr], unsafe { std::slice::from_raw_parts_mut(self.bits.at(t, r), 32) });
                    } else {
                        self.bind(k, x, t, r);
                    }
                }
                self.bound.group(h, if two { 2 * pair } else { 0 }, if two { 4 } else { 2 }, &mut self.weights[..]);
                for n in 0..1 + two as usize {
                    for col in 0..4 {
                        for side in 0..2 {
                            let u = if two { 2 * side + n } else { side };
                            let f = self.bits.at(tiles[u / 2], 0).wrapping_add(16 * (u & 1));
                            unsafe { factors(f, h, col, &mut self.state[u], &mut self.factors[side]) };
                        }
                        let w = &self.weights;
                        message(&self.factors, &w[4 * n + col], &w[4 * (n + 1 + two as usize) + col], &mut acc);
                    }
                }
            }
        }
        acc.map(Wide::red)
    }
    /// After the round on u_0: a, b, c and the weight over the gates, and the bits of the block that is left, at 256 bit + word.
    pub fn finish(&mut self, x: F) -> ([Vec<F>; 4], Vec<F>) {
        let k = self.lt + 1;
        self.bound.enter(k, x);
        let mut o: [Vec<F>; 4] = std::array::from_fn(|_| vec![F::ZERO; 1 << 14]);
        let mut z = vec![F::ZERO; 1 << 14];
        for r in 0..self.bits.rows {
            self.bind(k, F8::all(&x), 0, r);
            for i in 0..16 {
                for (b, e) in unsafe { *self.bits.at(0, r).add(i) }.un().into_iter().enumerate() {
                    z[(8 * (i & 7) + b) * 256 + 2 * r + i / 8] = e;
                }
            }
        }
        for h in [14].into_iter().chain(0..14).chain([15]) {
            self.bound.group(h, 0, 1, &mut self.weights[..]);
            for col in 0..4 {
                let mut put = |t: usize, v: &[F8; 24]| {
                    for (i, e) in v.iter().enumerate() {
                        o[t][h << 10 | i >> 2 << 7 | col << 5 | (i & 3) << 3..][..8].copy_from_slice(&e.un());
                    }
                };
                put(3, &self.weights[col]);
                if h < 15 {
                    unsafe { factors(self.bits.at(0, 0), h, col, &mut self.state[0], &mut self.factors[0]) };
                    (0..3).for_each(|t| put(t, &self.factors[0][t]));
                }
            }
        }
        (o, z)
    }
}

/// The sums at 0, infinity and y of a round on the top bit of tables a, b, c, w of length 2 m.
pub fn gate_round(t: &[Vec<F>; 4], m: usize) -> [F; 3] {
    let mut s = [Wide::zero(); 3];
    for i in 0..m {
        let l: [F; 4] = std::array::from_fn(|k| t[k][i]);
        let d: [F; 4] = std::array::from_fn(|k| l[k] + t[k][i + m]);
        if l[3].is_zero() && d[3].is_zero() {
            continue;
        }
        let y: [F; 4] = std::array::from_fn(|k| l[k] + d[k].muly());
        s[0].acc((l[0] * l[1] + l[2]).wide(&l[3]));
        s[1].acc((d[0] * d[1]).wide(&d[3]));
        s[2].acc((y[0] * y[1] + y[2]).wide(&y[3]));
    }
    s.map(Wide::red)
}
