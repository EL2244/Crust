//! The ring rounds and their public parts: flat 5, steps 2 to 6, with the digest of appendix 1.
use crate::binary::{E, Windows, eq_table as binary_eq_table};
use crate::class::Digest;
use crate::keys::Key;
use crate::mldsa::Poly;
use crate::prime::{Field, P, Q, dot, eq_at, eq_table, extend, mul_mod, pow_mod, power_weight};
use crate::transcript::Transcript;
use crate::{Check, Checked, field};

/// The coins of step 2, and the claims and points that step 3 leaves. With no digest the parts in F' stay zero.
pub struct Ring<F, G> {
    /// rho.
    pub rho: Vec<F>,
    /// rho'.
    pub rho_prime: G,
    /// cl.
    pub cl: F,
    /// cl'.
    pub cl_prime: G,
    /// The point on slots over F.
    pub xs: Vec<F>,
    /// The point on coefficients over F.
    pub xu: Vec<F>,
    /// The point on slots over F'.
    pub ys: Vec<G>,
    /// The point on coefficients over F'.
    pub yu: Vec<G>,
    /// The point on digits over F'.
    pub yg: Vec<G>,
}

/// cl' of step 2, from the words of ct.
pub fn digest_claim<G: Field>(digest: &Digest, ct: &[u64], rho_prime: G) -> G {
    let [o1, o2] = digest.dropped;
    let (k1, k2) = (41 - o1, 41 - o2);
    let term = |v: usize| {
        let (c1, c2) = (field(ct, v * (k1 + k2), k1), field(ct, v * (k1 + k2) + k1, k2));
        G::new(&[mul_mod(c1 as u64, 1 << o1, P), mul_mod(c2 as u64, 1 << o2, P)])
    };
    let one = |ci: usize| (0..4096).rev().fold(G::ZERO, |sum, v| sum * rho_prime + term(v + 4096 * ci));
    (0..digest.nt).map(|ci| G::x(2 * ci) * one(ci)).sum()
}

/// The claim after a round with the pair (m0, m2), at its challenge.
pub fn next_claim<F: Field>(claim: F, [m0, m2]: [F; 2], ch: F) -> F {
    m0 + ch * (claim - m0 - m0 - m2 + ch * m2)
}

/// Two ReadF or two ReadF'.
pub fn read_pair<F: Field>(t: &mut Transcript) -> Checked<[F; 2]> {
    Ok([t.read_f()?, t.read_f()?])
}

/// Step 2 from tf on, and step 3. The nonces are those of flat 7, steps 3 and 4, which the other forms lack.
pub fn ring_rounds<F: Field, G: Field>(
    t: &mut Transcript,
    n: usize,
    digest: Option<(&Digest, &[u64])>,
    nonces: bool,
) -> Checked<Ring<F, G>> {
    let nonce = |t: &mut Transcript, value, check| if nonces { t.nonce(value, check) } else { Ok(()) };
    nonce(t, 8, Check::FirstNonce)?;
    let tf: Vec<F> = t.chal_fs(n);
    nonce(t, 8, Check::SecondNonce)?;
    let rho = t.chal_fs(8);
    let rho_prime = if digest.is_some() { t.chal_f() } else { G::ZERO };
    let mut cl = F::ZERO;
    let mut cl_prime = digest.map_or(G::ZERO, |(d, ct)| digest_claim(d, ct, rho_prime));
    // The challenges in the order of the rounds: slot bits, bits of u, bits of g, each from the top.
    let (mut x, mut y) = (Vec::new(), Vec::new());
    for round in 0..n + 8 + digest.map_or(0, |(d, _)| 3 + d.nt) {
        let pair = if round < n + 8 { Some(read_pair::<F>(t)?) } else { None };
        let pair_prime = if digest.is_some() { Some(read_pair::<G>(t)?) } else { None };
        if let Some([a, b]) = pair {
            nonce(t, 6, Check::RingNonce)?;
            let ch = t.chal_f();
            cl = match round < n {
                true => cl - tf[n - 1 - round] * (a + b) + ch * (a + ch * b),
                false => next_claim(cl, [a, b], ch),
            };
            x.push(ch);
        }
        if let Some(pair) = pair_prime {
            let ch = t.chal_f();
            cl_prime = next_claim(cl_prime, pair, ch);
            y.push(ch);
        }
    }
    y.resize(y.len().max(n + 8), G::ZERO);
    let (xs, xu) = (reversed(&x[..n]), reversed(&x[n..]));
    let (ys, yu, yg) = (reversed(&y[..n]), reversed(&y[n..n + 8]), reversed(&y[n + 8..]));
    Ok(Ring { rho, rho_prime, cl, cl_prime, xs, xu, ys, yu, yg })
}

/// The list from its end.
pub fn reversed<T: Copy>(list: &[T]) -> Vec<T> {
    list.iter().rev().copied().collect()
}

/// Om(i) for i < 256 (step 4).
pub fn om<F: Field>(rho: &[F], xu: &[F]) -> Vec<F> {
    let zeta = |i: usize| F::new(&[pow_mod(1753, 2 * u64::from((i as u8).reverse_bits()) + 1, Q)]);
    eq_table(rho).iter().enumerate().map(|(i, &e)| e * power_weight(xu, zeta(i))).collect()
}

/// sel~(xs).
pub fn selector<F: Field>(xs: &[F], s: usize) -> F {
    eq_table(xs)[..s].iter().copied().sum()
}

/// sum_(k<6) X^k f(k).
fn over_rows<F: Field>(f: impl Fn(usize) -> F) -> F {
    (0..6).map(|k| F::x(k) * f(k)).sum()
}

/// A_0, ..., A_5 (step 4), from the keys of the slots.
pub fn key_sums<F: Field>(xs: &[F], om: &[F], keys: &[&Key]) -> Vec<F> {
    let (slots, row) = (eq_table(xs), |m, k| if m < 5 { 5 * k + m } else { 30 + k });
    let one = |m, j: usize| slots[j] * over_rows(|k| dot(om, &keys[j].rows[row(m, k)]));
    (0..6).map(|m| (0..keys.len()).map(|j| one(m, j)).sum()).collect()
}

/// 1/32 modulo q.
pub fn inverse_of_32() -> u64 {
    pow_mod(32, Q - 2, Q)
}

/// Pub of the whole form (step 4).
pub fn whole_pub<F: Field>(om_star: F, selector: F) -> F {
    -(om_star * selector * over_rows(|_| F::ONE)).scale(inverse_of_32())
}

/// Pub of the half form (step 4), from c_j and the 768 bytes of w1_j.
pub fn half_pub<F: Field, G>(ring: &Ring<F, G>, om_star: F, a5: F, c: &[Poly], w1: &[&[u64]]) -> F {
    let (slots, eu) = (eq_table(&ring.xs), eq_table(&ring.xu));
    let nibbles =
        |j: usize, k| (0..256).map(|u| field(w1[j], 1024 * k + 4 * u, 4) as u64).collect::<Vec<_>>();
    let cx: F = (0..c.len()).map(|j| slots[j] * dot(&eu, &c[j])).sum();
    let wx: F = (0..c.len()).map(|j| slots[j] * over_rows(|k| dot(&eu, &nibbles(j, k)))).sum();
    let big_j = selector(&ring.xs, c.len()) * over_rows(|_| F::ONE);
    a5 * cx + om_star * (big_j.scale(523_777) - wx.scale(523_776))
}

/// Om'(t) for t < 4,096 (step 5).
pub fn om_prime<F, G: Field>(ring: &Ring<F, G>) -> Vec<G> {
    let y = [&ring.yg[..4], &ring.yu].concat();
    let (e, wrap) = (eq_table(&y), ring.rho_prime.pow(4096) + G::ONE);
    let mut om = vec![power_weight(&y, ring.rho_prime)];
    for t in 0..4095 {
        om.push(ring.rho_prime * om[t] - wrap * e[4095 - t]);
    }
    om
}

/// U Er (step 5; appendix 1), which is zero if the digest is not rounded.
pub fn error_part<F, G: Field>(ring: &Ring<F, G>, digest: &Digest, s: usize) -> G {
    if !digest.rounded() {
        return G::ZERO;
    }
    let [first, second] = digest.wl;
    let all = [first, second].concat();
    let term = |f: usize| {
        let (ci, k) = (f / 16 / all.len(), f / 16 % all.len());
        let place = eq_at(&ring.ys, s + f / digest.fr) * eq_at(&ring.yg, f % digest.fr);
        let x = G::x(usize::from(k >= first.len()) + 2 * ci);
        place * x.scale(all[k]) * ring.rho_prime.pow(f as u64 % 16)
    };
    power_weight(&ring.yu, ring.rho_prime.pow(16)) * (0..16 * digest.nt * all.len()).map(term).sum()
}

/// The sum over keys in S (step 5). A key with a short matrix was refused before.
pub fn matrix_sum<F, G: Field>(ring: &Ring<F, G>, keys: &[&Key]) -> G {
    let (om, slots) = (om_prime(ring), eq_table(&ring.ys));
    let one = |key: &Key| key.matrix.as_ref().map_or(G::ZERO, |[a, b]| dot(&om, a) + G::x(1) * dot(&om, b));
    (0..keys.len()).map(|j| slots[j] * one(keys[j])).sum()
}

/// The integers V_y[t] of one row.
pub type Row = Vec<u128>;

/// The rows V_y for y < 2^r, each of this many words (step 6).
pub fn read_rows(t: &mut Transcript, r: usize, words: usize) -> Checked<Vec<Row>> {
    (0..1 << r).map(|_| Ok(t.read_k(words)?.iter().map(|&w| w.into()).collect())).collect()
}

/// sum_y eq(point, y) Vq_y, or the same with Vp_y, whose coordinates begin at place from of a row (step 6).
pub fn row_sum<F: Field>(point: &[F], rows: &[Row], from: usize) -> F {
    let least = |v: &u128| (v % u128::from(F::MODULUS)) as u64;
    let element = |row: &Row| F::new(&row[from..from + F::DEGREE].iter().map(least).collect::<Vec<_>>());
    extend(&rows.iter().map(element).collect::<Vec<F>>(), point)
}

/// sum_y eq(tau, y) prod_t eta_t^V_y[t], the claim on the roots of the product trees (step 8).
pub fn root_claim<const D: usize>(eta: &[E<D>], tau: &[E<D>], rows: &[Row]) -> E<D> {
    let windows: Vec<Windows<D>> = eta.iter().map(|&e| Windows::new(e, 72)).collect();
    let root = |row: &Row| windows.iter().zip(row).map(|(w, &v)| w.pow(v)).product::<E<D>>();
    binary_eq_table(tau).iter().zip(rows).map(|(&e, row)| e * root(row)).sum()
}
