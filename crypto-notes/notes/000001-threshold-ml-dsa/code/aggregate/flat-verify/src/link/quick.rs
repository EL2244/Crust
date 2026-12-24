//! The link's roots and leaves on eight lanes, with joined windows of exponents.
use super::HIGH_BITS;
use super::ROW_WORDS;
use super::Share;
use super::Side;
use super::bases;
use super::bases::Ints;
use super::bases::Powers;
use super::bases::Prime;
use super::bases::Times;
use super::bases::eq_lanes;
use crate::Res;
use crate::e::E;
use crate::e::dot;
use crate::e::eq_table;
use crate::fp;
use crate::fp::Fp;
use crate::fq;
use crate::fq::F;
use crate::lanes::Best;
use crate::lanes::Lanes;
use crate::planes::Part;
use crate::run::Runner;
use crate::words::Words;
use alloc::vec::Vec;
use core::array::from_fn;

const _: () = assert!(HIGH_BITS == Powers::<Fp, { fp::DEGREE }>::HIGH_BITS);
/// The generators eta of both fields, with their powers ready for use.
#[derive(Clone, Debug)]
pub struct Generators {
    /// One generator for each word of a row.
    pub eta: [E; ROW_WORDS],
    /// The powers of the generators over F.
    pub ring: Powers<F, { fq::DEGREE }>,
    /// The powers of the generators over F'.
    pub digest: Powers<Fp, { fp::DEGREE }>,
}
impl Generators {
    /// The generators with their powers. With no digest, only those over F are read.
    pub fn of(eta: &[E; ROW_WORDS], digested: bool, run: &impl Runner) -> Self {
        if digested { Self::new::<Best>(eta, run) } else { Self::over_f::<Best>(&from_fn(|t| eta[t]), run) }
    }
    /// The root of each row, on the lanes of this build.
    pub fn roots(&self, rows: &[[u64; ROW_WORDS]], above: &[[u64; fp::DEGREE]], run: &impl Runner) -> Vec<E> {
        self.roots_in::<Best>(rows, above, run)
    }
    /// Prepares the powers of the generators over F and over F'.
    pub fn new<L: Lanes>(eta: &[E; ROW_WORDS], run: &impl Runner) -> Self {
        Self {
            eta: *eta,
            ring: Powers::new::<L>(&from_fn(|t| eta[t]), run),
            digest: Powers::new::<L>(&from_fn(|t| eta[fq::DEGREE + t]), run),
        }
    }
    /// The generators of a form with no digest. Nothing reads eta's places for F', and 1 stands in them.
    pub fn over_f<L: Lanes>(eta: &[E; fq::DEGREE], run: &impl Runner) -> Self {
        Self {
            eta: from_fn(|t| eta.get(t).copied().unwrap_or(E::ONE)),
            ring: Powers::new::<L>(eta, run),
            digest: Powers::none(),
        }
    }
    /// The root of each row: the product of the generators to the powers of its words.
    /// Row y's sums over F' take the bits `above[y]` from bit 64 on, and rows past the end of `above` take none.
    /// A value of `above` has at most `Powers::HIGH_BITS` bits, which the registered form checks on its parameters.
    pub fn roots_in<L: Lanes>(
        &self,
        rows: &[[u64; ROW_WORDS]],
        above: &[[u64; fp::DEGREE]],
        run: &impl Runner,
    ) -> Vec<E> {
        // There are 2^r rows with r >= 4, so they split into whole eights.
        let rows = rows.as_chunks::<8>().0;
        let eight = |i: usize| {
            let (rows, mut out) = (&rows[i], [E::ZERO; 8]);
            let ring = self.ring.of_words::<L>(&from_fn(|t| rows.map(|r| r[t])));
            if self.digest.is_none() {
                ring.store(&mut out);
                return out;
            }
            let above = from_fn(|t| from_fn(|k| above.get(8 * i + k).map_or(0, |a| a[t])));
            let digest = self.digest.of_long(&from_fn(|t| rows.map(|r| r[fq::DEGREE + t])), &above);
            ring.mul(digest).store(&mut out);
            out
        };
        run.map(rows.len(), eight).into_flattened()
    }
}
impl<T> Share<T> {
    /// The table of eq at the entry point, eight entries at a time. A share with no part needs none.
    pub fn entries<W: Words, const D: usize>(&self, vectors: usize) -> Vec<Ints<D>>
    where
        T: Prime<D>,
    {
        if self.parts.is_empty() {
            return Vec::new();
        }
        eq_lanes::<W, T, D>(&self.entry, vectors)
    }
}
/// The eq weights at a leaf point. Write a plane's weight as o 2^e with o odd, so that its leaf is a base to that power.
/// Squaring e times passes through sums, which gives two ways to sum a plane's leaves over the entries: by_root and
/// by_bits. A side with few entries needs neither, and by_squares forms each leaf.
struct Weights<L> {
    plane: Vec<E>,
    /// For each e that by_root meets, the weights at the 2^e-th root of the point: of an entry's three low bits and of
    /// its other bits.
    lanes: Vec<L>,
    vectors: Vec<Vec<E>>,
    /// The weight of all entries in use.
    used: E,
    /// Each entry's weight at the point itself.
    entries: Vec<L>,
    /// For each e: X^i and Y^l to the power 2^e, for i below 64 and l below E::WORDS.
    basis: Vec<([[u64; 8]; 8], [E; E::WORDS])>,
}
impl<L: Lanes> Weights<L> {
    /// `rooted` has bit e set for each exponent e at which by_root will be called.
    fn new(run: &impl Runner, side: &Side, exponents: usize, rooted: u32) -> Self {
        let deepest = (rooted | 1).ilog2() as usize;
        let root: Vec<E> = side.entry.iter().map(|x| x.frob(E::BITS - deepest)).collect();
        let square = |x: &Vec<E>| Some(x.iter().map(|x| x.sq()).collect());
        let mut roots: Vec<_> = core::iter::successors(Some(root), square).take(deepest + 1).collect();
        roots.reverse();
        let tables = |e: usize| {
            let low = eq_table(&roots[e][..3]);
            let mut high = if e == 0 || rooted >> e & 1 == 1 { eq_table(&roots[e][3..]) } else { Vec::new() };
            high.truncate(side.vectors);
            (L::load(&from_fn(|k| low[k])), high)
        };
        let (lanes, vectors): (Vec<_>, Vec<_>) = run.map(roots.len(), tables).into_iter().unzip();
        let first =
            (from_fn(|i| from_fn(|k| 1 << (8 * i + k))), from_fn(|l| E(from_fn(|m| (l == m).into()))));
        let squares =
            |(x, y): &([[u64; 8]; 8], [E; E::WORDS])| Some((x.each_ref().map(L::sq_k), y.map(E::sq)));
        Self {
            entries: vectors[0].iter().map(|w| lanes[0].mul(L::splat(*w))).collect(),
            basis: core::iter::successors(Some(first), squares).take(exponents).collect(),
            plane: eq_table(&side.plane),
            lanes,
            used: vectors[0].iter().copied().sum(),
            vectors,
        }
    }
    /// The sum over entries of their weights times f(base)^(2^e), as the 2^e-th power of a dot product.
    fn by_root(&self, bases: &[L], e: usize, f: impl Fn(L) -> L) -> E {
        assert_eq!(bases.len(), self.vectors[e].len(), "'rooted' names this exponent");
        let mut s = L::empty();
        for (b, w) in bases.iter().zip(&self.vectors[e]) {
            L::add_prod(&mut s, f(*b), L::splat(*w))
        }
        L::reduce(s).mul(self.lanes[e]).total().frob(e)
    }
    /// The same sum for f the identity, from the weights' sums at each bit of the bases.
    /// A base is the sum of X^i Y^l over its set bits, and the power 2^e passes to each term.
    fn by_bits(&self, sums: &[L; crate::lanes::BYTES], e: usize) -> E {
        let (x, y) = &self.basis[e];
        let word = |sums: &[L; 8]| {
            let mut s = L::empty_k();
            sums.iter().zip(x).for_each(|(a, k)| L::add_prod_k(&mut s, *a, k));
            L::reduce_k(s).total()
        };
        dot(y, &sums.as_chunks().0.iter().map(word).collect::<Vec<_>>())
    }
    /// The sum over one segment's leaves of their weights times the leaf. Each leaf is a few squarings from the one before.
    fn by_squares(&self, bases: &[L], parts: &[&Part]) -> E {
        let split = |p: &&Part| {
            let e = p.weight.trailing_zeros();
            (p.weight >> e, e, p.plane)
        };
        // Sorted by odd factor, then by e, so that a leaf changes base only when the odd factor changes.
        let mut steps: Vec<_> = parts.iter().map(split).collect();
        steps.sort_unstable();
        let mut total = L::empty();
        for (base, weight) in bases.iter().zip(&self.entries) {
            let (mut sum, mut leaf, mut at) = (L::empty(), *base, (1, 0));
            for &(odd, e, plane) in &steps {
                if odd != at.0 {
                    (leaf, at) = (bases::raise(*base, odd), (odd, 0))
                }
                (leaf, at.1) = (leaf.frob(e - at.1), e);
                L::add_prod(&mut sum, leaf, L::splat(self.plane[plane]))
            }
            L::add_prod(&mut total, L::reduce(sum), *weight)
        }
        L::reduce(total).total()
    }
    /// The sum over one segment's leaves of their weights times 1 + leaf.
    fn segment(&self, bases: &[L], parts: &[&Part]) -> E {
        if bases.len() <= L::SQUARES_UP_TO {
            let planes: E = parts.iter().map(|p| self.plane[p.plane]).sum();
            return self.by_squares(bases, parts) + planes * self.used;
        }
        let sums = by_bits::<L>(parts.iter().copied()).then(|| L::bit_sums(bases, &self.entries));
        let term = |part: &&Part| {
            let e = part.weight.trailing_zeros() as usize;
            let inner = match (part.weight >> e, &sums) {
                (1, Some(sums)) => self.by_bits(sums, e),
                (1, None) => self.by_root(bases, e, |b| b),
                (odd, _) => self.by_root(bases, e, |b| bases::raise(b, odd)),
            };
            self.plane[part.plane] * (inner + self.used)
        };
        parts.iter().map(term).sum()
    }
}
/// Whether a segment's planes of weight 2^e are many enough to be summed by bits.
fn by_bits<'a, L: Lanes>(parts: impl Iterator<Item = &'a Part>) -> bool {
    parts.filter(|p| p.weight.is_power_of_two()).count() >= L::BIT_SUMS_FROM
}
/// The bases of one segment: the generators to the powers of the segment's weight times each entry's weight.
fn segment_bases<L: Lanes, T: Prime<D>, const D: usize>(
    powers: &Powers<T, D>,
    weight: T,
    entries: &[Ints<D>],
) -> Vec<L> {
    let times = Times::new(weight);
    powers.of_each(entries.iter().map(|x| times.apply(x)))
}
/// For each field, the sum over its leaves of their weights times 1 + leaf. Each part's segment has a weight.
pub fn sums(side: &Side, run: &impl Runner, generators: &Generators) -> Res<[E; 2]> {
    side.sums_in::<Best>(run, generators)
}
impl Side {
    /// The same sums on the lanes L.
    pub fn sums_in<L: Lanes>(&self, run: &impl Runner, generators: &Generators) -> Res<[E; 2]> {
        let (ring, digest) = (&self.ring, &self.digest);
        let parts = [&ring.parts, &digest.parts];
        let exponents = parts.into_iter().flatten().map(|p| p.weight.trailing_zeros() + 1);
        // A segment can split into runs, as y_k does. That can only name more exponents than by_root meets.
        let rooted = |side: &[Part]| {
            let segments = side.chunk_by(|a, b| a.segment == b.segment);
            let rooted = segments.flat_map(|s| {
                let summed = by_bits::<L>(s.iter());
                s.iter().filter(move |p| !summed || !p.weight.is_power_of_two())
            });
            rooted.fold(0, |m, p| m | 1 << p.weight.trailing_zeros())
        };
        let (exponents, rooted) = if self.vectors <= L::SQUARES_UP_TO {
            (0, 0)
        } else {
            let most = exponents.max().unwrap_or(1) as usize;
            (most, rooted(parts[0]) | rooted(parts[1]))
        };
        let (weights, entries) = run.both(
            || Ok(Weights::<L>::new(run, self, exponents, rooted)),
            || {
                run.both(
                    || Ok(ring.entries::<L::Words, _>(self.vectors)),
                    || Ok(digest.entries::<L::Words, _>(self.vectors)),
                )
            },
        )?;
        // Jobs below first_digit are segments over F, and the rest are digits over F'.
        let first_digit = ring.weights.len();
        let sums = run.map(first_digit + digest.weights.len(), |job| {
            let (field, m) = if job < first_digit { (0, job) } else { (1, job - first_digit) };
            let parts: Vec<_> = parts[field].iter().filter(|p| p.segment == m).collect();
            if parts.is_empty() {
                return E::ZERO;
            }
            let bases = match field {
                0 => segment_bases(&generators.ring, ring.weights[m], &entries.0),
                _ => segment_bases(&generators.digest, digest.weights[m], &entries.1),
            };
            weights.segment(&bases, &parts)
        });
        let (ring, digest) = sums.split_at(first_digit);
        Ok([ring, digest].map(|s| s.iter().copied().sum()))
    }
}
