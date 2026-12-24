//! Step 12 of the appendix after the flat step 9: the leaves of the four sides, the twist and the tree of powers.
use crate::binary::{E, bit_sum, eq, eq_at, eq_table, powers, squares};
use crate::prime::{self, F9, Field, G5, P, Q};
use crate::rounds::Run;
use crate::{Check, Checked};

/// The exponents (fa, fa') of side 1 at a kind of place: two factors, and the points whose eq tables they multiply.
pub type Exponents<'a> = ((F9, G5), &'a [F9], &'a [G5]);

/// The places of side 1.
pub struct Places<'a> {
    /// The 2^e entries of C2, for its words c < 7.
    pub entries: Exponents<'a>,
    /// The 2^hx records, for word 7.
    pub records: Exponents<'a>,
}

/// k(g, a), where it is defined.
fn field_bit(g: usize, a: usize) -> Option<usize> {
    if g < 9 {
        return (a < 23).then_some(23 * g + a);
    }
    let (v, d) = ((g - 9) / 3, (g - 9) % 3);
    (a < 14.min(41 - 14 * d)).then_some(207 + 41 * v + 14 * d + a)
}

/// sum_(a<count) weights[at + a] (base^(2^a) + 1).
fn run_of_squares<const D: usize>(weights: &[E<D>], at: usize, count: usize, base: E<D>) -> E<D> {
    squares(base, count).iter().zip(&weights[at..]).map(|(&x, &w)| w * (x + E::ONE)).sum()
}

/// Bv, on the leaves of side 2: the fields rm_t and qt_t of a record (appendix 2).
fn record_leaves<const D: usize>(point: &[E<D>], eta: &[E<D>]) -> E<D> {
    let weights = eq_table(point);
    let one = |t: usize| {
        let (rm, qt, md) = match t {
            0..9 => ((23 * t, 23), (448 + 35 * t, 35), Q),
            _ => ((207 + 41 * (t - 9), 41), (763 + 26 * (t - 9), 26), P),
        };
        run_of_squares(&weights, rm.0, rm.1, eta[t])
            + run_of_squares(&weights, qt.0, qt.1, eta[t].pow(md.into()))
    };
    (0..14).map(one).sum()
}

/// Reads ya, and requires that the claim is H1~ H2~. A1 and A2 are the flat extensions over side 0.
pub fn leaves<const D: usize>(
    run: &mut Run<D>,
    pt: &[E<D>],
    [a1, a2]: [E<D>; 2],
    eta: &[E<D>],
) -> Checked<Vec<E<D>>> {
    let ya = run.reads(23)?;
    let side = eq_table(&pt[pt.len() - 2..]);
    let bs: E<D> = (0..23).map(|a| ya[a].frob(a)).sum();
    let bv = record_leaves(&pt[..10], eta);
    let first = side[0] * (a1 + E::ONE) + side[1] * (E::ONE + pt[13]) * bs;
    let h1 = E::ONE + first + side[2] * eq_at(&pt[10..14], 0) * bv;
    let h2 = E::ONE + side[0] * (a2 + E::ONE);
    run.t.require(run.claim == h1 * h2, Check::Leaves)?;
    Ok(ya)
}

/// Mw~(tx, tg), for the point pt without its two coordinates on sides.
fn twist<const D: usize>(pt: &[E<D>], lt: &[E<D>], tx: &[E<D>], tg: &[E<D>]) -> E<D> {
    let (e, hx, bases) = (tx.len() - 1, pt.len() - 14, eq_table(tg));
    let (mut root, mut total) = (pt.to_vec(), E::ZERO);
    for a in 0..23 {
        let (pkf, pvf) = ([&root[..6], &root[10..13]].concat(), [&root[6..10], &root[14..]].concat());
        let (pkr, pvr, cr) = (&root[..10], &root[14..], root[10] * root[11] * root[12]);
        let entries = (E::ONE + tx[e]) * eq(&pvf, &tx[..e]);
        let records = tx[e] * eq_at(&tx[hx..e], 0) * cr * eq(pvr, &tx[..hx]);
        for (g, k) in (0..24).filter_map(|g| Some((g, field_bit(g, a)?))) {
            total += lt[a] * bases[g] * (entries * eq_at(&pkf, k) + records * eq_at(pkr, k));
        }
        root = root.iter().map(|x| x.sqrt()).collect();
    }
    total
}

/// The four words of sum_u ex[u] 2^(width u).
fn packed(ex: &[u64], width: usize) -> [u64; 4] {
    let mut words = [0; 5];
    for (u, &x) in ex.iter().enumerate() {
        let shifted = u128::from(x) << (width * u % 64);
        words[width * u / 64] |= shifted as u64;
        words[width * u / 64 + 1] |= (shifted >> 64) as u64;
    }
    core::array::from_fn(|i| words[i])
}

/// The extension of the bits of dataP, computed from the exponents.
fn power_bits<const D: usize>(places: &Places, row: &[E<D>], word: &[E<D>], bit: &[E<D>]) -> E<D> {
    let (rows, words, bits) = (eq_table(row), eq_table(word), eq_table(bit));
    // The nine bases over F have one exponent, and the five bases of each piece d over F' have one.
    let shared = |of: &dyn Fn(usize) -> bool, cj| (0..24).filter(|&g| of(g)).map(|g| words[cj + 4 * g]).sum();
    let mut weights: Vec<E<D>> = (0..4).map(|cj| shared(&|g| g < 9, cj)).collect();
    weights.extend((0..12).map(|i| shared(&|g| g >= 9 && g % 3 == i / 4, i % 4)));
    let mut exponents = Vec::new();
    for (factor, over_q, over_p) in [places.entries, places.records] {
        let tables = prime::eq_table(over_q).into_iter().zip(prime::eq_table(over_p));
        exponents.extend(tables.map(|(f, g)| (factor.0 * f, factor.1 * g)));
    }
    let at = |&(fa, fa_prime): &(F9, G5)| {
        let mut data = vec![packed(fa.coordinates(), 23)];
        data.extend((0..3).map(|d| packed(fa_prime.scale(1 << (14 * d)).coordinates(), 41)));
        data.as_flattened().iter().zip(&weights).map(|(&w, &weight)| weight * bit_sum(&bits, w)).sum()
    };
    exponents.iter().zip(rows).map(|(x, e)| e * at(x)).sum()
}

/// 1 + sum_li eq(point, li) (Hp(li) + 1).
fn power_leaves<const D: usize>(point: &[E<D>], eta: &[E<D>]) -> E<D> {
    let (weights, mut total) = (eq_table(point), E::ONE);
    for g in 0..24 {
        let (v, dg, wg, og) = if g < 9 { (g, 9, 23, 0) } else { ((g - 9) / 3, 5, 41, 9) };
        for u in 0..dg {
            let zb = if u + v < dg { eta[og + u + v] } else { eta[og + u + v - dg].square() };
            total += run_of_squares(&weights, 256 * g + wg * u, wg, zb);
        }
    }
    total
}

/// Step 12 from lt on.
pub fn tree_of_powers<const D: usize>(
    run: &mut Run<D>,
    pt: &[E<D>],
    ya: &[E<D>],
    places: &Places,
    eta: &[E<D>],
) -> Checked<()> {
    let (e, lt) = (places.entries.1.len(), powers(run.chal()?, 23));
    run.claim = crate::binary::inner(&lt, ya);
    let point = run.rising(2, e + 6)?;
    let (tx, tg) = point.split_at(e + 1);
    let vb = run.read()?;
    run.t.require(run.claim == twist(&pt[..pt.len() - 2], &lt, tx, tg) * (vb + E::ONE), Check::Twist)?;
    run.claim = vb;
    let (row, pos) = run.dense(6, tx, tg)?;
    let b = run.bottom(7, &row, &pos)?;
    let point = run.table_claim(&b)?;
    run.t.require(b.value == power_bits(places, &b.row, &b.word, &b.bit), Check::PowerBits)?;
    run.t.require(run.claim == power_leaves(&point, eta), Check::PowerLeaves)
}
