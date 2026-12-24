//! The wide kernel: the calls of the portable kernel in vectors of 8 or 16 words, with equal results.
//!
//! Inside a call, words are signed and reduced late. A product of two words is summed in 64 bits, the even
//! lanes apart from the odd ones, and a Montgomery step brings a sum S back to one word of size at most |S| /
//! 2^32 + p / 2. Constants are centred, so at most p / 2 in size. Each call states why its sums fit.
use super::lanes::{Lanes, Pair, prefetch};
use super::{Extension, Keyed, Line, Map, ROW, Scaled, Tables, Term, centred, inverse_word, mulm};

mod products;
mod transform;

/// One prime, with the tables of its transform.
pub struct Wide<V: Lanes> {
    p: u32,
    inverse: u32,
    forward: transform::Direction<V>,
    backward: transform::Direction<V>,
    inverse_row: u64,
    words: usize,
}

type Row = [u32; ROW];

/// How far a centred word may pass p/2.
pub(super) const CENTRED: f64 = 262_144.0;

/// The sums of 64 bits for the even lanes and for the odd lanes.
type Sum<V> = (V, V);

/// A factor for each lane, in the form that Prime::times takes: w and w / p modulo 2^32, each for the even
/// lanes and for the odd lanes.
type Factor<V> = [V; 4];

/// The constants of the prime in vectors.
#[derive(Clone, Copy)]
struct Prime<V> {
    p: V,
    inverse: V,
    reciprocal: [V; 3],
}

impl<V: Lanes> Prime<V> {
    /// The signed sum over 2^32 modulo p. A multiple of p clears the low half of each sum, and the high half
    /// remains.
    #[inline(always)]
    fn reduce(self, (even, odd): Sum<V>) -> V {
        let (e, o) = (even.mul(self.inverse).mul_signed(self.p), odd.mul(self.inverse).mul_signed(self.p));
        V::high(even.sub(e), odd.sub(o))
    }

    /// The same for a sum without sign whose high half is h. The result lies in (h - p, h].
    #[inline(always)]
    fn reduce_unsigned(self, (even, odd): Sum<V>) -> V {
        let (e, o) = (even.mul(self.inverse).mul(self.p), odd.mul(self.inverse).mul(self.p));
        V::high(even.sub(e), odd.sub(o))
    }

    /// x w over 2^32 modulo p, for a signed word x. The result is below 3p/4 in size.
    #[inline(always)]
    fn times(self, x: V, w: &Factor<V>) -> V {
        let odd = x.odd();
        let (e, o) = (x.mul(w[2]).mul_signed(self.p), odd.mul(w[3]).mul_signed(self.p));
        V::high(x.mul_signed(w[0]).sub(e), odd.mul_signed(w[1]).sub(o))
    }

    /// Any signed word to one of size below p/2 + 2^18, which is less than p.
    #[inline(always)]
    fn centre(self, x: V) -> V {
        x.centre(self.p, self.reciprocal)
    }

    /// From [-p, p) to [0, p).
    #[inline(always)]
    fn lift(self, x: V) -> V {
        x.min(x.add(self.p))
    }

    /// From [0, 2p) to [0, p).
    #[inline(always)]
    fn lower(self, x: V) -> V {
        x.min(x.sub(self.p))
    }

    /// From [-2p, 2p) to [0, p).
    #[inline(always)]
    fn residue(self, x: V) -> V {
        self.lower(x.min(x.add(self.p.add(self.p))))
    }

    /// From [0, p) to [-p/2, p/2].
    #[inline(always)]
    fn centre_residue(self, x: V, half: V) -> V {
        self.lower(x.add(half)).sub(half)
    }
}

/// The signed products of a vector, given with its odd lanes, and one constant.
#[inline(always)]
fn by_constant<V: Lanes>((x, odd): Pair<V>, k: u32) -> Sum<V> {
    let k = V::each(k);
    (x.mul_signed(k), odd.mul_signed(k))
}

/// The products of two vectors, each given with its odd lanes.
#[inline(always)]
fn product<V: Lanes>(x: Pair<V>, y: Pair<V>) -> Sum<V> {
    (x.0.mul_signed(y.0), x.1.mul_signed(y.1))
}

#[inline(always)]
fn plus<V: Lanes>(a: Sum<V>, b: Sum<V>) -> Sum<V> {
    (a.0.add64(b.0), a.1.add64(b.1))
}

#[inline(always)]
fn with_odd<V: Lanes>(x: V) -> Pair<V> {
    (x, x.odd())
}

#[inline(always)]
fn read<V: Lanes>(words: &V::Words) -> Pair<V> {
    (V::load(words), V::load_odd(words))
}

#[inline(always)]
fn zero<V: Lanes>() -> Sum<V> {
    (V::each(0), V::each(0))
}

/// Vector j of a row.
#[inline(always)]
fn in_row<V: Lanes>(row: &mut Row, j: usize) -> &mut V::Words {
    &mut V::view_mut(row)[j % (ROW / V::LANES)]
}

/// The vectors of each slice of a list in groups of N, cut to one count of groups.
fn groups<'a, V: Lanes, const N: usize>(list: &[&'a [u32]], count: usize) -> Vec<&'a [[V::Words; N]]> {
    list.iter().map(|words| &V::view(words).as_chunks().0[..count]).collect()
}

/// The vectors of each slice of a list, cut to one count.
fn views<'a, V: Lanes>(list: &[&'a [u32]], count: usize) -> Vec<&'a [V::Words]> {
    list.iter().map(|words| &V::view(words)[..count]).collect()
}

/// Defines calls whose bodies run with the vector instructions. The name after with stands for the prime's
/// constants.
macro_rules! calls {
    ($($(#[$doc:meta])* fn $name:ident(&$self:ident, $($arg:ident: $t:ty),*)
        with $prime:ident $body:block)*) => {$(
        $(#[$doc])*
        #[allow(unsafe_code)]
        pub fn $name(&$self, $($arg: $t),*) {
            // SAFETY: new makes a kernel only where the processor has the instructions.
            unsafe {
                V::run(
                    #[inline(always)]
                    || {
                        let $prime = $self.prime();
                        $body
                    },
                )
            }
        }
    )*};
}
use calls;

impl<V: Lanes> Wide<V> {
    /// The kernel of one prime, if the processor has the instructions.
    #[allow(unsafe_code)]
    pub fn new(odd: &[usize], p: u64) -> Option<Self> {
        assert!(1 << 22 < p && p < 1 << 30 && odd.iter().all(|r| [5, 7, 11].contains(r)));
        let (tables, words) = (Tables::new(odd, p), odd.iter().fold(ROW, |words, r| words * (r - 1)));
        let form = || Self {
            p: p as u32,
            inverse: inverse_word(p as u32),
            forward: transform::Direction::new(&tables, p, false),
            backward: transform::Direction::new(&tables, p, true),
            inverse_row: tables.inverse_row,
            words,
        };
        // SAFETY: the processor has the instructions.
        V::detected().then(|| unsafe { V::run(form) })
    }

    pub fn p(&self) -> u64 {
        self.p as u64
    }

    #[inline(always)]
    fn prime(&self) -> Prime<V> {
        Prime { p: V::each(self.p), inverse: V::each(self.inverse), reciprocal: V::reciprocal(self.p) }
    }

    /// k times 2^32 modulo p, centred.
    fn constant(&self, k: u64) -> u32 {
        let p = self.p as u64;
        centred(mulm(k % p, 1 << 32, p), p)
    }

    /// One factor for all lanes.
    #[inline(always)]
    fn factor(&self, k: u64) -> Factor<V> {
        let w = self.constant(k);
        let (w, over) = (V::each(w), V::each(w.wrapping_mul(self.inverse)));
        [w, w, over, over]
    }

    calls! {
        fn mul(&self, out: &mut [u32], a: &[u32], b: &[u32]) with prime {
            for ((out, a), b) in V::view_mut(out).iter_mut().zip(V::view(a)).zip(V::view(b)) {
                prime.lift(prime.reduce(product(read(a), read(b)))).store(out);
            }
        }

        fn mac(&self, out: &mut [u32], a: &[u32], b: &[u32]) with prime {
            for ((out, a), b) in V::view_mut(out).iter_mut().zip(V::view(a)).zip(V::view(b)) {
                prime.residue(prime.reduce(product(read(a), read(b))).add(V::load(out))).store(out);
            }
        }

        fn smul(&self, a: &mut [u32], k: u64) with prime {
            let k = self.factor(k);
            for a in V::view_mut(a) {
                prime.lift(prime.times(V::load(a), &k)).store(a);
            }
        }

        fn add(&self, a: &mut [u32], b: &[u32]) with prime {
            for (a, b) in V::view_mut(a).iter_mut().zip(V::view(b)) {
                prime.lower(V::load(a).add(V::load(b))).store(a);
            }
        }

        fn sub(&self, a: &mut [u32], b: &[u32]) with prime {
            for (a, b) in V::view_mut(a).iter_mut().zip(V::view(b)) {
                prime.lift(V::load(a).sub(V::load(b))).store(a);
            }
        }

        /// The words of each vector of an image come from one vector of the source.
        fn permute(&self, out: &mut [u32], a: &[u32], map: Map) with _prime {
            for (out, &r) in out.as_chunks_mut::<ROW>().0.iter_mut().zip(map.rows) {
                let source = V::view(&a[r as usize * ROW..][..ROW]);
                for (out, index) in V::view_mut(out).iter_mut().zip(map.in_row.chunks_exact(V::LANES)) {
                    V::load(&source[index[0] as usize / V::LANES]).permute(V::bytes(index)).store(out);
                }
            }
        }
    }
}
