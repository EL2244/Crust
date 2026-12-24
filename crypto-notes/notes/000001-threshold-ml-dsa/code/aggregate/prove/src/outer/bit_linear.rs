//! Maps on E that are linear over GF(2), applied eight elements at a time by the processor's affine byte maps.
use crate::outer::field::*;
use crate::outer::simd::*;
use aggregate_simd::isa::*;

/// Transposes each block of 8 by 8 bytes: byte j of word i goes to byte i of word j.
#[inline(always)]
pub fn byte_t(x: __m512i) -> __m512i {
    const IDX: [u8; 64] = {
        let mut a = [0u8; 64];
        let mut i = 0;
        while i < 64 {
            a[i] = ((i % 8) * 8 + i / 8) as u8;
            i += 1
        }
        a
    };
    // SAFETY: the transmute turns 64 bytes into a register of 64 bytes; every bit pattern is a value of both.
    unsafe { _mm512_permutexvar_epi8(core::mem::transmute::<[u8; 64], __m512i>(IDX), x) }
}
/// In each word: bit i of byte j becomes bit 7 - j of byte i.
#[inline(always)]
pub fn bit_t(x: __m512i) -> __m512i {
    _mm512_gf2p8affine_epi64_epi8::<0>(_mm512_set1_epi64(0x8040201008040201u64 as i64), x)
}
/// In each word: bit i of byte j becomes bit 7 - j of byte 7 - i.
#[inline(always)]
pub fn bit_t_rev(x: __m512i) -> __m512i {
    _mm512_gf2p8affine_epi64_epi8::<0>(_mm512_set1_epi64(0x0102040810204080u64 as i64), x)
}

/// Bytes of an element of E.
const NB: usize = 8 * ED;
/// A map on E that is linear over GF(2).
#[derive(Clone)]
pub struct LinMap {
    // m[k][l] holds, word by word, the 8 by 8 bit blocks from input byte k to output bytes 8 l to 8 l + 7.
    m: [[__m512i; ED]; NB],
}
impl LinMap {
    /// Block k of the basis of E over GF(2): element 7 - b has bit 8 k + b set alone.
    pub fn basis(k: usize) -> E8 {
        let mut x = E8::zero();
        x.0[k / 8] = K8::from_array(crate::outer::arr::from_fn(|i| 1u64 << (8 * (k % 8) + 7 - i)));
        x
    }
    /// The map that sends basis(k) to `img[k]`.
    pub fn from_images(img: &[E8]) -> LinMap {
        LinMap { m: crate::outer::arr::from_fn(|k| img[k].0.map(|x| bit_t_rev(byte_t(x.0)))) }
    }
    /// The map f, which must be linear over GF(2).
    pub fn new(f: impl Fn(E8) -> E8) -> LinMap {
        Self::from_images(&(0..NB).map(|k| f(Self::basis(k))).collect::<Vec<_>>())
    }
    /// The map on eight elements.
    #[inline(always)]
    pub fn apply(&self, x: E8) -> E8 {
        self.apply_n([x])[0]
    }
    /// The map on N groups of eight elements.
    #[inline(always)]
    pub fn apply_n<const N: usize>(&self, x: [E8; N]) -> [E8; N] {
        // SAFETY: the transmutes turn arrays of registers into words of the same size; every bit pattern is a value of
        // both.
        unsafe {
            let t: [[u64; NB]; N] = crate::outer::arr::map(x, |e| {
                core::mem::transmute::<[__m512i; ED], [u64; NB]>(crate::outer::arr::map(e.0, |k| byte_t(k.0)))
            });
            let mut acc = [[_mm512_setzero_si512(); ED]; N];
            for k in (0..NB).step_by(2) {
                let (m0, m1) = (self.m[k], self.m[k + 1]);
                for n in 0..N {
                    let (a, b) = (_mm512_set1_epi64(t[n][k] as i64), _mm512_set1_epi64(t[n][k + 1] as i64));
                    for l in 0..ED {
                        acc[n][l] = _mm512_ternarylogic_epi64::<0x96>(
                            acc[n][l],
                            _mm512_gf2p8affine_epi64_epi8::<0>(a, m0[l]),
                            _mm512_gf2p8affine_epi64_epi8::<0>(b, m1[l]),
                        );
                    }
                }
            }
            crate::outer::arr::map(acc, |a| E8(crate::outer::arr::map(a, |v| K8(byte_t(v)))))
        }
    }
}

/// The sums sum_u `e[u]` bit_z(`w[u]`) for the 64 values of z, for a fixed vector e.
pub struct BitSum {
    a: Vec<[u64; NB]>,
}
impl BitSum {
    /// The sums for e, which is packed and has an even number of blocks.
    pub fn new(e: &[E8]) -> BitSum {
        assert!(e.len().is_multiple_of(2));
        BitSum {
            a: e.iter()
                // SAFETY: as in LinMap::apply_n.
                .map(|x| unsafe {
                    core::mem::transmute::<[__m512i; ED], [u64; NB]>(crate::outer::arr::map(x.0, |k| {
                        bit_t_rev(byte_t(k.0))
                    }))
                })
                .collect(),
        }
    }
    /// The 64 sums for the words w, as eight packed elements.
    #[inline]
    pub fn apply(&self, w: &[u64], out: &mut [E8]) {
        let mut acc = Self::zero();
        self.add(w, &mut acc);
        Self::finish(&acc, out)
    }
    /// An empty running sum.
    pub fn zero() -> [__m512i; NB] {
        [_mm512_setzero_si512(); NB]
    }
    /// Adds the words w to a running sum that finish reads out.
    #[inline]
    pub fn add(&self, w: &[u64], sum: &mut [__m512i; NB]) {
        assert!(w.len() == 8 * self.a.len());
        {
            let mut acc = *sum;
            for c in 0..self.a.len() / 2 {
                let (g, a0, a1) = (&w[16 * c..16 * c + 16], &self.a[2 * c], &self.a[2 * c + 1]);
                let t0 = bit_t(byte_t(K8::load(g).0));
                let t1 = bit_t(byte_t(K8::load(&g[8..]).0));
                for v in 0..NB {
                    acc[v] = _mm512_ternarylogic_epi64::<0x96>(
                        acc[v],
                        _mm512_gf2p8affine_epi64_epi8::<0>(t0, _mm512_set1_epi64(a0[v] as i64)),
                        _mm512_gf2p8affine_epi64_epi8::<0>(t1, _mm512_set1_epi64(a1[v] as i64)),
                    );
                }
            }
            *sum = acc;
        }
    }
    /// The 64 sums of a running sum, as eight packed elements.
    #[inline]
    pub fn finish(acc: &[__m512i; NB], out: &mut [E8]) {
        assert!(out.len() == 8);
        // SAFETY: as in LinMap::apply_n.
        unsafe {
            let s: [[u64; 8]; NB] = core::mem::transmute(*acc);
            for zb in 0..8 {
                out[zb] = E8(crate::outer::arr::from_fn(|l| {
                    K8(byte_t(K8::from_array(crate::outer::arr::from_fn(|q| s[8 * l + q][zb])).0))
                }));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outer::field::CheckRng;

    #[test]
    fn maps_and_bit_sums() {
        let mut rng = CheckRng::new(5);
        let sq = LinMap::new(|x| x.sq());
        let x = E8::from_slice(&rng.es(8));
        assert_eq!(sq.apply(x).to_array(), x.sq().to_array());
        let e = pack(&rng.es(16));
        let w: Vec<u64> = (0..16).map(|_| rng.e().0[0]).collect();
        let mut out = [E8::zero(); 8];
        BitSum::new(&e).apply(&w, &mut out);
        let (e, out) = (unpack(&e), unpack(&out));
        for z in 0..64 {
            let plain = (0..16).filter(|&u| w[u] >> z & 1 == 1).map(|u| e[u]).sum::<E>();
            assert_eq!(out[z], plain);
        }
    }
}
