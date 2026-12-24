//! The prover's steps 2 to 8 of the registered form: the digest, the rounds over F and F', the values of step 4,
//! C2's entries with their records, and the folds. All rows and matrices come from the columns of tree 0.
//! It follows moraine-flat.md, section 5, steps 2 and 3, and moraine-flat-registered.md, sections 1 to 3.
use crate::SlotOracle;
use crate::primes;
use crate::primes::Digested;
use crate::primes::Ends;
use crate::primes::Pairs;
use crate::primes::ring;
use crate::writer::Primes;
use crate::writer::Writer;
use core::array::from_fn;
use engine::boolean::simd::Buf;
use engine::boolean::transcript::Challenger;
use flat_verify::fields8::F8;
use flat_verify::fields8::Fp8;
use flat_verify::fields8::SumFp8;
use flat_verify::fields8::times_f;
use flat_verify::fields8::times_fp;
use flat_verify::fp;
use flat_verify::fp::Fp;
use flat_verify::fq;
use flat_verify::fq::F;
use flat_verify::link::ROW_WORDS;
use flat_verify::matrix::DEGREE;
use flat_verify::mldsa::L;
use flat_verify::mldsa::N;
use flat_verify::pins::Pin;
use flat_verify::primes::ring_index;
use flat_verify::registered;
use flat_verify::registered::Columns;
use flat_verify::registered::Entry;
use flat_verify::registered::LOG_ENTRY_WORDS;
use flat_verify::registered::LOG_PLACES;
use flat_verify::registered::RING_COLUMNS;
use flat_verify::registered::Statement;
use flat_verify::registered::columns::QUARTERS;
use flat_verify::registered::records;
use flat_verify::registered::rounds::DIGEST_COLUMN_BITS;
use flat_verify::registered::rounds::KEY_VALUES;
use flat_verify::registered::rounds::LOG_RECORD_WORDS;
use flat_verify::registered::rounds::RING_COLUMN_BITS;
use flat_verify::registered::rounds::Weights;
use flat_verify::registered::rounds::after_queries;
use flat_verify::registered::rounds::column_weights;
use flat_verify::registered::rounds::ring_weights;
use flat_verify::registered::rounds::row_point;
use flat_verify::registered::rounds::shifts_at;
use flat_verify::weights::transform_weights;
use flat_verify::words::Best;
use flat_verify::words::Words;
use rayon::prelude::*;

/// Coefficients of one index in a column, the places l of x^(l + 64 i).
const PLACES: usize = 1 << LOG_PLACES;
/// Columns that hold one half, a or b, of a matrix.
const HALF: usize = 1 << DIGEST_COLUMN_BITS;
/// Indices that one job reads side by side, since their pieces of a column are neighbours.
/// The folds read as many columns modulo q at a time.
const GROUP: usize = 8;

/// Computes the digest on the matrices of the set indices, and updates the slot oracle C1 with it.
pub fn digest(pin: &Pin, columns: &Columns, indices: &[usize], c1: &mut SlotOracle) -> Digested {
    let matrix = |j: usize, half: usize| {
        let (reader, first) = (Best::reader(), RING_COLUMNS + HALF * half);
        let piece = |i: usize| {
            let two = columns.digest::<Best>(reader, first + i / QUARTERS, i % QUARTERS, indices[j]);
            two.map(Best::words)
        };
        let pieces: Vec<_> = (0..HALF * QUARTERS).map(piece).collect();
        pieces.into_flattened().into_flattened()
    };
    primes::digest_with(pin, indices.len(), matrix, c1)
}
/// The ring rows of the set indices, read from the columns.
fn rows(columns: &Columns, indices: &[usize]) -> Buf<ring::Rows> {
    let mut out = Buf::<ring::Rows>::pooled(indices.len());
    let groups = out.par_chunks_mut(GROUP).zip(indices.par_chunks(GROUP));
    groups.for_each(|(out, indices)| {
        #[allow(clippy::let_unit_value, reason = "the portable reader holds nothing")]
        let reader = Best::reader();
        for piece in 0..RING_COLUMNS * QUARTERS {
            for (rows, index) in out.iter_mut().zip(indices) {
                let two = columns.ring::<Best>(reader, piece / QUARTERS, piece % QUARTERS, *index);
                let out = &mut rows.as_flattened_mut().as_chunks_mut::<8>().0[2 * piece..];
                for (out, x) in out.iter_mut().zip(two) {
                    *out = x.words().map(|x| x as u32)
                }
            }
        }
    });
    out
}
/// Entry t is the sum over signers of their weights times a`[t]` + X b`[t]`.
fn matrices(columns: &Columns, indices: &[usize], weights: &[Fp]) -> Vec<Fp> {
    let weights: Vec<_> = weights.iter().map(|w| times_fp(*w)).collect();
    let piece = |i: usize| {
        let (reader, mut sums) = (Best::reader(), [SumFp8::<Best>::zero(); 2]);
        // A signer adds two terms below 2^82, so a sum holds 1,024 signers before it must be reduced.
        for (indices, weights) in indices.chunks(1024).zip(weights.chunks(1024)) {
            for (index, w) in indices.iter().zip(weights) {
                for half in 0..2 {
                    let column = RING_COLUMNS + HALF * half + i / QUARTERS;
                    let two = columns.digest(reader, column, i % QUARTERS, *index);
                    for (sum, x) in sums.iter_mut().zip(two) {
                        sum.add_term(half, x, w)
                    }
                }
            }
            sums = sums.map(|x| x.loose().sum())
        }
        sums.map(|x| x.loose().reduced().elements())
    };
    let pieces: Vec<_> = (0..HALF * QUARTERS).into_par_iter().map(piece).collect();
    pieces.into_flattened().into_flattened()
}
/// The table of Om' from moraine-flat.md, section 5, step 5.
/// Each run of places starts from the closed form and goes on by the recurrence of that step.
fn shifts(y: &[Fp], rho: Fp) -> Vec<Fp> {
    let wrap = y.iter().fold(rho, |x, _| x * x) + Fp::ONE;
    let (low, high) = y.split_at(LOG_PLACES);
    let (low, high) = (fp::eq_table(low), fp::eq_table_scaled(high, wrap));
    let run = |h: usize| {
        let bits: Vec<Fp> = (0..y.len()).map(|b| Fp::base(((PLACES * h) >> b & 1) as u64)).collect();
        let (mut next, top) = (shifts_at(y, rho, &bits), high[HALF - 1 - h]);
        from_fn::<_, PLACES, _>(|l| {
            let this = next;
            next = rho * this - top * low[PLACES - 1 - l];
            this
        })
    };
    let runs: Vec<_> = (0..HALF).into_par_iter().map(run).collect();
    runs.into_flattened()
}

/// What steps 2 and 3 leave for the later steps.
pub struct Values {
    /// The points and weights of side 0, with a ring weight for each segment of planes over F.
    pub ends: Ends,
    /// A_6, the value for the nibbles of tr. The first six ring weights are A_0 to A_5.
    pub nibbles: F,
    /// SK, the sum of Om' times the signers' weighted matrices.
    pub matrix_sum: Fp,
    /// S of step 4.
    pub matrix: Fp,
    /// The table of Om.
    transform: Vec<F>,
    /// The signers' rows at xs, one table for each of the seven values over F.
    keys: Vec<Vec<F>>,
    /// The table of Om'.
    shifts: Vec<Fp>,
    /// The signers' matrices, summed with the weights eq(ys, .).
    matrices: Vec<Fp>,
}
impl Values {
    /// Writes the eight values of step 4: A_0 to A_6, then SK.
    pub fn write(&self, tr: &mut Writer) {
        let keys = self.ends.ring_weights[..=L].iter().chain([&self.nibbles]);
        keys.for_each(|x| tr.write_f(*x));
        tr.write_fp(self.matrix_sum)
    }
}
/// Writes steps 2 and 3, and computes the values of step 4.
pub fn values(
    tr: &mut Writer,
    st: &Statement,
    columns: &Columns,
    c1: &SlotOracle,
    digested: &Digested,
) -> Values {
    let pin = &st.pin.base;
    let inputs = || ring::Inputs::registered(pin, rows(columns, st.indices), c1);
    let b = primes::bind(tr, pin, st.indices.len(), inputs, digested);
    let in_ring = ring_index(&b.digit, &b.digest.coefficient);
    let (shifts, matrices) = rayon::join(
        || shifts(&in_ring, b.ring_point),
        || matrices(columns, st.indices, &fp::eq_table(&b.digest.slot)),
    );
    let points = [&b.transform, &b.ring.coefficient].map(|p| from_fn(|i| p[i]));
    let lanes = transform_weights::<Best>(&points[0], &points[1]);
    let lanes: Vec<_> = lanes.iter().map(|x| x.reduced().elements()).collect();
    // The weights run A_0 to A_5, -Om* and A_6. The keys skip -Om*.
    let keys = from_fn(|m| b.weights[m + (m > L) as usize]);
    let terms = shifts.par_iter().zip(&matrices).with_min_len(PLACES);
    Values {
        nibbles: keys[L + 1],
        matrix_sum: terms.map(|(a, b)| *a * *b).sum(),
        matrix: b.matrix,
        ends: Ends {
            ring: b.ring,
            ring_weights: ring_weights(&keys, b.weights[L + 1]),
            digest: b.digest,
            digit_weights: fp::eq_table(&b.digit),
            digit_bits: pin.digits().bits,
        },
        transform: (0..N).map(|i| lanes[i % 32][i / 32]).collect(),
        keys: b.keys,
        shifts,
        matrices,
    }
}

/// The C2 entry that holds these elements, with its fields where a record's remainders lie.
pub fn pack(f: F, g: Fp) -> Entry {
    let mut entry = Entry::default();
    for (t, x) in f.0.map(u64::from).into_iter().chain(g.0).enumerate() {
        let at = records::remainder(t).at;
        let wide = (x as u128) << (at % 64);
        entry[at / 64] |= wide as u64;
        entry[at / 64 + 1] |= (wide >> 64) as u64
    }
    entry
}
/// The elements that an entry or the first words of a record hold, each field read modulo its prime.
pub fn unpack(words: &[u64; 8]) -> (F, Fp) {
    let value = |t: usize| {
        let field = records::remainder(t);
        let wide = words[field.at / 64] as u128 | (words[field.at / 64 + 1] as u128) << 64;
        (wide >> (field.at % 64)) as u64 & ((1 << field.bits) - 1)
    };
    (F(from_fn(|t| value(t) as u32 % fq::Q)), Fp(from_fn(|t| value(fq::DEGREE + t) % fp::P)))
}
/// The record of a true row of the plane block: each value as its remainder and quotient by its modulus.
pub fn record(row: &[u64; ROW_WORDS]) -> records::Record {
    let mut record = [0; records::WORDS];
    let mut put = |field: records::Field, x: u64| {
        let wide = (x as u128) << (field.at % 64);
        record[field.at / 64] |= wide as u64;
        if let Some(next) = record.get_mut(field.at / 64 + 1) {
            *next |= (wide >> 64) as u64
        }
    };
    for (t, v) in row.iter().enumerate() {
        // The weights of a row's planes sum to 63,904,024 over F and to at most 1,912 over F', over at most 64
        // entries. So for any bits of the plane block a true row's quotient lies under 2^32 or 2^17 and fits.
        let (m, quotient) = (records::modulus(t), records::quotient(t));
        debug_assert!((v / m) >> quotient.bits == 0);
        put(records::remainder(t), v % m);
        put(quotient, v / m)
    }
    record
}
/// Writes the record of each true row y0 into the last word of C2's entries 16 y0 to 16 y0 + 15.
pub fn put_records(rows: &[[u64; ROW_WORDS]], entries: &mut [Entry]) {
    assert_eq!(rows.len() * records::WORDS, entries.len());
    let each = entries.par_chunks_mut(records::WORDS).zip(rows);
    each.for_each(|(entries, row)| {
        for (entry, word) in entries.iter_mut().zip(record(row)) {
            entry[LAST] = word
        }
    })
}
/// The last word of an entry, which carries a word of a record.
const LAST: usize = (1 << LOG_ENTRY_WORDS) - 1;
/// The coordinates as words, which the kernels load into all lanes.
fn wide(x: F) -> [u64; fq::DEGREE] {
    x.0.map(u64::from)
}
/// Adds x w to sum without reducing, for values x modulo q.
#[inline(always)]
fn add_term(sum: &mut F8<Best>, x: Best, w: &[u64; fq::DEGREE]) {
    for (sum, w) in sum.0.iter_mut().zip(w) {
        *sum = sum.mac(x, Best::splat(*w))
    }
}
/// C2's entries of step 6: the folds of the columns under fw, and under the table of eq(ph', .).
fn entries(columns: &Columns, ring: &[F], digest: &[Fp]) -> Vec<Entry> {
    // A job sums one quarter of INDICES indices. Its sums stay in registers over GROUP columns, so it reads few
    // columns at once.
    const INDICES: usize = 16;
    let ring: Vec<_> = ring.iter().map(|w| wide(*w)).collect();
    let digest: Vec<_> = digest.iter().map(|w| times_fp(*w)).collect();
    let job = |i: usize| {
        let (reader, quarter, first) = (Best::reader(), i % QUARTERS, i / QUARTERS * INDICES);
        let mut f = [[F8::zero(); 2]; INDICES];
        for (w, c) in ring.chunks(GROUP).zip((0..).step_by(GROUP)) {
            for (sums, index) in f.iter_mut().zip(first..) {
                let [mut low, mut high] = *sums;
                for (w, c) in w.iter().zip(c..) {
                    let [a, b] = columns.ring(reader, c, quarter, index);
                    add_term(&mut low, a, w);
                    add_term(&mut high, b, w)
                }
                *sums = [low, high]
            }
        }
        let mut g = [[SumFp8::<Best>::zero(); 2]; INDICES];
        for (w, c) in digest.chunks(GROUP / 2).zip((RING_COLUMNS..).step_by(GROUP / 2)) {
            for (sums, index) in g.iter_mut().zip(first..) {
                let [mut low, mut high] = *sums;
                for (w, c) in w.iter().zip(c..) {
                    let [a, b] = columns.digest(reader, c, quarter, index);
                    low.add_term(0, a, w);
                    high.add_term(0, b, w);
                    let [a, b] = columns.digest(reader, HALF + c, quarter, index);
                    low.add_term(1, a, w);
                    high.add_term(1, b, w)
                }
                *sums = [low, high]
            }
        }
        let eight = |(f, g): (&F8<Best>, &SumFp8<Best>)| {
            let (f, g) = (f.loose().reduced(), g.loose().reduced());
            let (f, g) = (f.elements(), g.elements());
            from_fn::<_, 8, _>(|k| pack(f[k], g[k]))
        };
        let sums = f.as_flattened().iter().zip(g.as_flattened());
        sums.map(eight).collect::<Vec<_>>().into_flattened()
    };
    let count = QUARTERS << columns.log_indices();
    let jobs: Vec<_> = (0..count / INDICES).into_par_iter().map(job).collect();
    let piece = |i: usize| {
        let (index, quarter) = (i / QUARTERS, i % QUARTERS);
        jobs[index / INDICES * QUARTERS + quarter].as_chunks::<16>().0[index % INDICES]
    };
    let pieces: Vec<_> = (0..count).into_par_iter().map(piece).collect();
    pieces.into_flattened()
}

/// What step 5 leaves: the extensions of Om and Om' at (l, ph) and (l, ph'), for the low place bits l.
pub struct Places {
    /// Om's table over the low place bits, at ph.
    pub ring: Vec<F>,
    /// Om''s table over the low place bits, at ph'.
    pub digest: Vec<Fp>,
}
/// Draws phi and writes step 5. Returns C2's entries too.
pub fn places(tr: &mut Writer, columns: &Columns, values: &Values) -> (Places, Vec<Entry>) {
    let batch: [F; KEY_VALUES] = from_fn(|_| tr.draw_f());
    let batched = |i: usize| batch.iter().zip(&values.keys).map(|(b, k)| *b * k[i]).sum();
    let keys = (0..N).into_par_iter().map(batched).collect();
    let mut ring = Pairs(vec![[values.transform.clone(), keys]]);
    let mut digest = Pairs(vec![[values.shifts.clone(), values.matrices.clone()]]);
    let both = DIGEST_COLUMN_BITS - RING_COLUMN_BITS..DIGEST_COLUMN_BITS;
    let (x, y) = primes::rounds(tr, &mut ring, &mut digest, DIGEST_COLUMN_BITS, both);
    let entries = entries(columns, &column_weights(&batch, &x), &fp::eq_table(&y));
    let ([ring, _], [digest, _]) = (ring.0.remove(0), digest.0.remove(0));
    (Places { ring, digest }, entries)
}

/// The weight of each index: that of its slot if it is set, and zero if not.
fn by_index<T: Copy + Default>(indices: &[usize], slots: Vec<T>) -> Vec<T> {
    let mut out = vec![T::default(); slots.len()];
    for (index, weight) in indices.iter().zip(slots) {
        out[*index] = weight
    }
    out
}
/// The powers x^0, x^1, ... under a product.
fn powers<T: Copy>(one: T, x: T, mul: impl Fn(T, T) -> T) -> impl Iterator<Item = T> {
    core::iter::successors(Some(one), move |a| Some(mul(*a, x)))
}
/// The weights of step 8 over F. Entry l + 64 i is places`[l]` indices`[i]`, plus step^(q + 1) x^(l + 64 i)
/// for the point x of each query q.
fn ring_entry_weights(places: &[F], indices: &[F], step: F, points: &[u32]) -> Vec<F> {
    let places: Vec<F8<Best>> = places.chunks(8).map(|p| F8::new(|k| p[k])).collect();
    let query = |(x, weight): (&u32, F)| {
        let low: Vec<u32> = powers(1, *x, fq::mulq).take(PLACES + 1).collect();
        let lanes: [Best; PLACES / 8] = from_fn(|v| Best::load(&from_fn(|k| low[8 * v + k].into())));
        let high: Vec<u32> = powers(1, low[PLACES], fq::mulq).take(indices.len()).collect();
        (lanes, high, weight)
    };
    let steps: Vec<F> = powers(step, step, |a, b| a * b).take(points.len()).collect();
    let queries: Vec<_> = points.par_iter().zip(steps).map(query).collect();
    let index = |(i, weight): (usize, &F)| {
        let weight = times_f(*weight);
        let high = |(_, x, w): &(_, Vec<u32>, F)| wide(w.scale(x[i]));
        let high: Vec<_> = queries.iter().map(high).collect();
        from_fn::<_, { PLACES / 8 }, _>(|v| {
            let mut sum = F8::zero().add_scaled(&places[v], &weight);
            for ((low, ..), w) in queries.iter().zip(&high) {
                add_term(&mut sum, low[v], w)
            }
            sum.loose().reduced().elements()
        })
    };
    let all: Vec<_> = indices.par_iter().enumerate().map(index).collect();
    all.into_flattened().into_flattened()
}
/// The weights of step 8 over F', formed as over F.
fn digest_entry_weights(places: &[Fp], indices: &[Fp], step: Fp, points: &[u64]) -> Vec<Fp> {
    let places: Vec<Fp8<Best>> = places.chunks(8).map(|p| Fp8::new(|k| p[k])).collect();
    let query = |(x, weight): (&u64, Fp)| {
        let low: Vec<u64> = powers(1, *x, fp::mulp).take(PLACES + 1).collect();
        let lanes: [Best; PLACES / 8] = from_fn(|v| Best::load(&from_fn(|k| low[8 * v + k])));
        let high: Vec<u64> = powers(1, low[PLACES], fp::mulp).take(indices.len()).collect();
        (lanes, high, weight)
    };
    let steps: Vec<Fp> = powers(step, step, |a, b| a * b).take(points.len()).collect();
    let queries: Vec<_> = points.par_iter().zip(steps).map(query).collect();
    let index = |(i, weight): (usize, &Fp)| {
        let weight = times_fp(*weight);
        let high = |(_, x, w): &(_, Vec<u64>, Fp)| times_fp(w.scale(x[i]));
        let high: Vec<_> = queries.iter().map(high).collect();
        from_fn::<_, { PLACES / 8 }, _>(|v| {
            let mut sum = SumFp8::zero().add_scaled(&places[v], &weight);
            for ((low, ..), w) in queries.iter().zip(&high) {
                sum.add_term(0, low[v], w)
            }
            sum.loose().reduced().elements()
        })
    };
    let all: Vec<_> = indices.par_iter().enumerate().map(index).collect();
    all.into_flattened().into_flattened()
}
/// Writes step 7 from its grinding on, and step 8. `open` gives the rows and siblings of tree 0 for a list of
/// positions. Returns the points xz and yz, and the weights of step 9.
pub fn folds(
    tr: &mut Writer,
    st: &Statement,
    open: impl FnOnce(&[u32]) -> Vec<u64> + Send,
    values: &Values,
    places: Places,
    entries: &[Entry],
) -> (Vec<F>, Vec<Fp>, Weights) {
    const { assert!(DEGREE == PLACES * HALF) }
    tr.grind(st.pin.grind_queries);
    let positions = (0..st.pin.queries).map(|_| registered::position(tr.sponge().squeeze()));
    let positions: Vec<u32> = positions.collect();
    let (ring_step, digest_step) = (tr.draw_f(), tr.draw_fp());
    let (x, y): (Vec<_>, Vec<_>) = positions.iter().map(|at| registered::points(*at)).unzip();
    let ring = || {
        let indices = by_index(st.indices, fq::eq_table(&values.ends.ring.slot));
        ring_entry_weights(&places.ring, &indices, ring_step, &x)
    };
    let digest = || {
        let indices = by_index(st.indices, fp::eq_table(&values.ends.digest.slot));
        digest_entry_weights(&places.digest, &indices, digest_step, &y)
    };
    let folds = || {
        let ring = || entries.par_iter().map(|e| unpack(e).0).collect();
        rayon::join(ring, || entries.par_iter().map(|e| unpack(e).1).collect())
    };
    // The records' table has one value for each row y0, from the last words of its 16 entries. Its weight is
    // the claim's power of ga times eq(pq, y0), and over F' also times S.
    let records = || {
        let record = |e: &[Entry; records::WORDS]| unpack(&from_fn(|i| e[i][LAST]));
        let rows = entries.as_chunks::<{ records::WORDS }>().0;
        let (ring, digest) = rayon::join(
            || rows.par_iter().map(|e| record(e).0).collect(),
            || rows.par_iter().map(|e| record(e).1).collect(),
        );
        let last = (after_queries(ring_step, x.len()), after_queries(digest_step, y.len()));
        let weights = rayon::join(
            || fq::eq_table_scaled(&row_point(&values.ends.ring), last.0),
            || fp::eq_table_scaled(&row_point(&values.ends.digest), last.1 * values.matrix),
        );
        ([weights.0, ring], [weights.1, digest])
    };
    let tables = || rayon::join(|| rayon::join(ring, digest), || rayon::join(folds, records));
    let (hints, ((ring, digest), ((f, g), records))) = rayon::join(|| open(&positions), tables);
    tr.hint(&hints);
    let (mut ring, mut digest) = (Pairs(vec![[ring, f], records.0]), Pairs(vec![[digest, g], records.1]));
    // The rounds bind an entry's number from its top bit. The records' table does not depend on the low bits and
    // weighs only the entry with low bits zero. So it is spread over the low bits just before their rounds.
    let high = st.pin.log_entries() - LOG_RECORD_WORDS;
    let (mut xz, mut yz) = primes::rounds(tr, &mut ring, &mut digest, high, 0..high);
    let [weight, value] = &mut ring.0[1];
    weight.resize(records::WORDS, F::ZERO);
    value.resize(records::WORDS, value[0]);
    let [weight, value] = &mut digest.0[1];
    weight.resize(records::WORDS, Fp::ZERO);
    value.resize(records::WORDS, value[0]);
    let low = LOG_RECORD_WORDS;
    let (x_low, y_low) = primes::rounds(tr, &mut ring, &mut digest, low, 0..low);
    xz.splice(0..0, x_low);
    yz.splice(0..0, y_low);
    let weights = Weights {
        entries: (ring.0[0][0][0], digest.0[0][0][0]),
        records: (ring.0[1][0][0], digest.0[1][0][0]),
    };
    (xz, yz, weights)
}

#[cfg(test)]
mod tests;
