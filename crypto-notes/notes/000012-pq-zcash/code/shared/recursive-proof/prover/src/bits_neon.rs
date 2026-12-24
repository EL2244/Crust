//! The kernels of bits.rs that apply maps from words to F, for AArch64. A map is a table for each four input bits and each
//! output byte, looked up in registers, so that no address depends on the witness. Two sets of eight words go together.
use crate::bits::{round_sums, Group, T8};
use crate::field::*;
use crate::par;
use crate::simd::*;
use std::arch::aarch64::*;

/// For each word of F and each four input bits, the tables of its eight bytes.
struct Nibbles(Vec<[[X; 8]; 16]>);
/// Byte p of the sums for the first eight words, then for the second.
type Planes = [[X; 8]; 3];
const ZERO: Planes = [[X(unsafe { std::mem::transmute([0u64; 2]) }); 8]; 3];

/// Transposes the 8 by 16 bytes: entry j gets bytes 2 j and 2 j + 1 of all entries, and three more such steps undo it.
#[inline(always)]
fn shuffle(mut z: [X; 8], steps: usize) -> [X; 8] {
    for _ in 0..steps {
        z = std::array::from_fn(|i| unsafe {
            let (a, b) = (vreinterpretq_u8_u64(z[i / 2].0), vreinterpretq_u8_u64(z[i / 2 + 4].0));
            X(vreinterpretq_u64_u8(if i % 2 == 0 { vzip1q_u8(a, b) } else { vzip2q_u8(a, b) }))
        });
    }
    z
}
impl Nibbles {
    /// Bit i goes to img[i].
    fn new(img: &[F]) -> Nibbles {
        let table = |l: usize, n: usize| {
            let mut t = [0u64; 16];
            (1..16usize).for_each(|e| t[e] = t[e & (e - 1)] ^ img[4 * n + e.trailing_zeros() as usize].0[l]);
            shuffle(std::array::from_fn(|i| X::new(t[2 * i], t[2 * i + 1])), 4)
        };
        Nibbles((0..3).map(|l| std::array::from_fn(|n| table(l, n))).collect())
    }
    /// Adds the images of x and y, whose bytes are transposed.
    #[inline(never)]
    fn add(&self, o: &mut Planes, x: V, y: V) {
        unsafe {
            let plane = |k: usize| if k % 2 == 0 { x.0[k / 2].unpacklo64(y.0[k / 2]) } else { x.0[k / 2].unpackhi64(y.0[k / 2]) };
            let ix: [uint8x16_t; 16] = std::array::from_fn(|n| {
                let p = vreinterpretq_u8_u64(plane(n / 2).0);
                if n % 2 == 0 {
                    vandq_u8(p, vdupq_n_u8(15))
                } else {
                    vshrq_n_u8::<4>(p)
                }
            });
            for (o, t) in o.iter_mut().zip(&self.0) {
                let mut z = *o;
                for n in 0..16 {
                    for j in 0..8 {
                        z[j] = z[j].xor(X(vreinterpretq_u64_u8(vqtbl1q_u8(vreinterpretq_u8_u64(t[n][j].0), ix[n]))));
                    }
                }
                *o = z;
            }
        }
    }
    #[inline(always)]
    fn pair(&self, x: V, y: V) -> [F8; 2] {
        let mut o = ZERO;
        self.add(&mut o, x, y);
        finish(&o)
    }
}
#[inline(always)]
fn finish(o: &Planes) -> [F8; 2] {
    let w = o.map(|z| shuffle(z, 3));
    [0, 4].map(|h| F8(w.map(|z| V([z[h], z[h + 1], z[h + 2], z[h + 3]]))))
}
/// Transposes the bytes of two vectors.
#[inline(always)]
fn turn(x: V, y: V) -> [V; 2] {
    let z = shuffle([x.0[0], x.0[1], x.0[2], x.0[3], y.0[0], y.0[1], y.0[2], y.0[3]], 4);
    [V::by_quarter(|q| z[2 * q].unpacklo64(z[2 * q + 1])), V::by_quarter(|q| z[2 * q].unpackhi64(z[2 * q + 1]))]
}

pub fn first_two(ab: &mut [Group], lz: &[F], e: &[F8]) -> [F; 8] {
    let m: Vec<Nibbles> = (0..16).map(|i| Nibbles::new(&lz.iter().map(|y| y.mulk(1 << (4 * i))).collect::<Vec<_>>())).collect();
    sum_lists(par::map_pieces(ab, 8, |k, ab| {
        let mut s = [W8::zero(); 8];
        for (g, e) in ab.iter_mut().zip(e[24 * k..].chunks(3)) {
            for w in g.as_flattened_mut().chunks_exact_mut(2) {
                [w[0], w[1]] = turn(V::from_words(w[0]), V::from_words(w[1])).map(V::words);
            }
            for q in 0..3 {
                let (mut t, mut c) = ([W8::zero(); 8], [ZERO; 2]);
                for (i, map) in m.iter().enumerate() {
                    let [x, y]: [[V; 4]; 2] = [0, 1].map(|l| std::array::from_fn(|k| V::from_words(g[l][64 * q + 4 * i + k])));
                    map.add(&mut c[0], x[0].and(y[0]), x[1].and(y[1]));
                    map.add(&mut c[1], x[2].and(y[2]), V::zero());
                    let (a, b) = ([map.pair(x[0], x[1]), map.pair(x[2], x[3])], [m[0].pair(y[0], y[1]), m[0].pair(y[2], y[3])]);
                    let (a, b) = (a.as_flattened(), b.as_flattened());
                    let d = |x: usize, y: usize| [a[x].add(a[y]), b[x].add(b[y])];
                    for k in 0..3 {
                        t[k].fma(a[k], b[k]);
                    }
                    let (x, y) = (d(0, 1), d(2, 3));
                    t[3].fma(x[0], x[1]);
                    t[4].fma(y[0], y[1]);
                    t[7].fma(x[0].add(y[0]), x[1].add(y[1]));
                    let (x, y) = (d(0, 2), d(1, 3));
                    t[5].fma(x[0], x[1]);
                    t[6].fma(y[0], y[1]);
                }
                let c = [finish(&c[0]), finish(&c[1])];
                for i in 0..8 {
                    s[i].fma(if i < 3 { t[i].red().add(c[i / 2][i % 2]) } else { t[i].red() }, e[q]);
                }
            }
        }
        s.map(|w| w.sum())
    }))
}
pub fn after_two(ab: &[Group], lz: &[F], y: &[F], e: &[F8]) -> (Vec<[T8; 16]>, [F; 2]) {
    let m: Vec<Nibbles> =
        eq_table(y, F::ONE).iter().map(|e| Nibbles::new(&lz.iter().map(|y| *y * *e).collect::<Vec<_>>())).collect();
    let mut v: Vec<[T8; 16]> = vec![[[F8::zero(); 3]; 16]; e.len()];
    let s = par::map_pieces(&mut v, 24, |k, v| {
        let mut s = [W8::zero(); 2];
        for (v, part) in v.iter_mut().zip(24 * k..) {
            let word = |l: usize, j: usize| V::from_words(ab[part / 3][l][64 * (part % 3) + j]);
            for j in (0..16).step_by(2) {
                let mut u = [ZERO; 3];
                for (i, m) in m.iter().enumerate() {
                    let (x, y) = ([word(0, 4 * j + i), word(0, 4 * j + 4 + i)], [word(1, 4 * j + i), word(1, 4 * j + 4 + i)]);
                    m.add(&mut u[0], x[0], x[1]);
                    m.add(&mut u[1], y[0], y[1]);
                    m.add(&mut u[2], x[0].and(y[0]), x[1].and(y[1]));
                }
                let u = [finish(&u[0]), finish(&u[1]), finish(&u[2])];
                (v[j], v[j + 1]) = (u.map(|p| p[0]), u.map(|p| p[1]));
            }
            round_sums(v, 2, e[part], &mut s);
        }
        s.map(|w| w.sum())
    });
    (v, sum_lists(s))
}
pub fn bit_sums(w: &[u64], st: usize, wt: &[F]) -> Vec<F> {
    let part = |k: usize| {
        let mut s = vec![ZERO; 4 * st];
        for (w, wt) in w.chunks_exact(64 * st).zip(wt.chunks(64)).skip(8 * k).take(8) {
            let m = Nibbles::new(wt);
            for j in (0..st).step_by(8) {
                let mut t: [V; 64] = std::array::from_fn(|u| unsafe { V::load(w[u * st + j..][..8].as_ptr()) });
                transpose64(&mut t);
                for (o, x) in s[4 * j..][..32].iter_mut().zip(t.chunks_exact(2)) {
                    let [x, y] = turn(x[0], x[1]);
                    m.add(o, x, y);
                }
            }
        }
        s.iter().flat_map(finish).collect()
    };
    let add = |mut a: Vec<F8>, b: Vec<F8>| {
        a.iter_mut().zip(b).for_each(|(x, y)| *x = x.add(y));
        a
    };
    let s = par::map((w.len() / (64 * st)).div_ceil(8).max(1), part).into_iter().reduce(add).unwrap();
    let mut o = vec![F::ZERO; 1 << 14];
    for (k, x) in s.iter().enumerate() {
        x.store(&mut o[k % 64 * 256 + k / 64 * 8..]);
    }
    o
}
