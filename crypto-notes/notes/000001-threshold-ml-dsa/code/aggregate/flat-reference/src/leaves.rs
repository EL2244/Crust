//! The leaves of the product trees: ring parts and digest places (flat 4), and H1~, H2~ (flat 5, steps 7 and 9).
use crate::binary::{E, Windows, eq_table, squares};
use crate::class::Digest;
use crate::prime::{self, Field, Q};
use crate::ring::{Ring, inverse_of_32};

/// A segment or a digit: its weight in the field, and its planes with their integer weights.
pub type Part<F> = (F, Vec<(usize, u64)>);

/// Twenty planes from first on, with the weights 2^e and then top.
fn twenty(first: usize, top: u64) -> Vec<(usize, u64)> {
    (0..20).map(|e| (first + e, if e < 19 { 1 << e } else { top })).collect()
}

/// The segments of z, which all forms have.
fn responses<F: Field>(a: &[F]) -> Vec<Part<F>> {
    (0..5).map(|m| (a[m], twenty(20 * m, 523_895))).collect()
}

/// The segments of the half form.
pub fn half_segments<F: Field>(a: &[F], om_star: F) -> Vec<Part<F>> {
    let rests = (0..6).map(|k| (-om_star * F::x(k), twenty(100 + 20 * k, 523_267)));
    responses(a).into_iter().chain(rests).collect()
}

/// The segments of the whole form. The planes of y_k have the link's factors of segment 7 + k (inner 5).
pub fn whole_segments<F: Field>(a: &[F], om_star: F) -> Vec<Part<F>> {
    let mut all = responses(a);
    all.push((a[5], vec![(250, 1), (251, Q - 1)]));
    for k in 0..6 {
        let mut planes: Vec<(usize, u64)> = (0..16).map(|i| (100 + 24 * k + i, 1 << (5 + i))).collect();
        planes.extend((0..4).map(|d| (116 + 24 * k + d, 2 << d)));
        planes.extend([(120 + 24 * k, 1), (121 + 24 * k, 1 << 5), (123 + 24 * k, 1 << 21)]);
        planes.push((244 + k, (1 << 22) - (1 << 13)));
        all.push((-(om_star * F::x(k)).scale(inverse_of_32()), planes));
    }
    all
}

/// The segments of the registered form: the whole form's, and the nibbles of tr.
pub fn registered_segments<F: Field>(a: &[F], om_star: F) -> Vec<Part<F>> {
    let mut all = whole_segments(a, om_star);
    all.push((-om_star * F::x(6), (0..4).map(|d| (252 + d, 1 << d)).collect()));
    all
}

/// The digits, each with the weight eq(yg, g) and the planes of its places. The half form has 100 places.
pub fn digits<G: Field>(yg: &[G], digest: &Digest, half: bool) -> Vec<Part<G>> {
    let mut all: Vec<Part<G>> = prime::eq_table(yg).into_iter().map(|e| (e, Vec::new())).collect();
    let planes = (0..100).chain((0..6).map(|k| 122 + 24 * k)).chain([250, 251]);
    for (t, plane) in planes.take(if half { 100 } else { 108 }).enumerate() {
        all[t / digest.bd].1.push((plane, 1 << (t % digest.bd)));
    }
    all
}

/// The extension at pt of the leaves that these parts give, summed from step 7's definition. pt has two coordinates
/// for d, |entry| for x and six for b, and entry is the point at which the exponents read x < ne.
pub fn extension<const D: usize, F: Field>(
    pt: &[E<D>],
    parts: &[Part<F>],
    entry: &[F],
    ne: usize,
    eta: &[E<D>],
) -> E<D> {
    let bits = F::MODULUS.ilog2() as usize + 1;
    let windows: Vec<Windows<D>> = eta.iter().map(|&e| Windows::new(e, bits)).collect();
    let (x_part, b_part) = pt[2..].split_at(entry.len());
    let (at_x, at_plane) = (eq_table(x_part), eq_table(&[&pt[..2], b_part].concat()));
    let exponents = prime::eq_table(entry);
    let mut total = E::ONE;
    for (ws, planes) in parts.iter().filter(|part| !part.1.is_empty()) {
        let top = planes.iter().map(|p| p.1.ilog2() as usize).max().unwrap_or(0);
        let mut sums = vec![E::ZERO; planes.len()];
        for x in 0..ne {
            let f = *ws * exponents[x];
            let g = windows.iter().zip(f.coordinates()).map(|(w, &c)| w.pow(c.into())).product();
            let g = squares(g, top + 1);
            for (sum, &(_, wt)) in sums.iter_mut().zip(planes) {
                let set = (0..=top).filter(|e| (wt >> e) & 1 == 1).map(|e| g[e]);
                *sum += at_x[x] * (set.reduce(|a, b| a * b).unwrap_or(E::ONE) + E::ONE);
            }
        }
        total += sums.iter().zip(planes).map(|(&sum, p)| at_plane[p.0] * sum).sum();
    }
    total
}

/// H1~(pt), on the segments, for slots j = jl + 2^jr jh.
pub fn h1<const D: usize, F: Field, G>(
    pt: &[E<D>],
    segments: &[Part<F>],
    ring: &Ring<F, G>,
    jr: usize,
    ne: usize,
    eta: &[E<D>],
) -> E<D> {
    extension(pt, segments, &[&ring.xu[..4], &ring.xs[jr..]].concat(), ne, &eta[..F::DEGREE])
}

/// H2~(pt), on the digits.
pub fn h2<const D: usize, F: Field, G: Field>(
    pt: &[E<D>],
    digits: &[Part<G>],
    ring: &Ring<F, G>,
    jr: usize,
    ne: usize,
    eta: &[E<D>],
) -> E<D> {
    extension(pt, digits, &[&ring.yu[..4], &ring.ys[jr..]].concat(), ne, &eta[F::DEGREE..])
}
