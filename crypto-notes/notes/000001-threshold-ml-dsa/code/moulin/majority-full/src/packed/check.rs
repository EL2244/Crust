//! The check of a packed batch, section 5 of the packed form. This file holds a party's values for the two
//! product rounds of the folds, the sum over the slots in the final product test, and `check_packed`. That
//! function reads the claims through `first_part` and `take_summed` and runs the six rounds of the check. The
//! first part lies on S at degree f̄ = f + κ - 1, and the second part lies on W at degree f.
use crate::engine::Data;
use crate::engine::check::{
    first_products, fold, inner, integers_as_points, joined, last_coin, less, listed, pieces,
    roots_as_points, second_products, weights_at,
};
use crate::field::{Fp, Fq, Kp, Kq, Scalar};
use crate::hadamard::SYLVESTER;
use crate::link::{Link, Received};
use crate::prep::Running;
use crate::quorum::Side;
use crate::secret::Secret;
use crate::shamir::{Fit, numbers};
use crate::wire::{Field, Name, Route, Vector, len, read_into, write_values};
use crate::{End, Test, check};

use super::claims::{FirstPart, first_part};
use super::products::{tailed_fold, tailed_products};
use super::program::Packed;
use super::weights::over_slots;
use super::weights::{at_zero, mu, slot_factors};

/// Returns a party's values for a product round of a fold, before the pad. For each point it takes `mu` (its
/// weight L^ς over the slots) times its product of the first part there, plus `weight` times its product of
/// the second part less its mask there. `weight` is the party's Lagrange weight at 0 among the dealers, and 0
/// elsewhere. A party with no second part passes empty `second` and `masks`.
pub fn both_sent(mu: Kp, first: &[Kp], weight: Fp, second: &[Kp], masks: &[Fp]) -> Secret<Vec<Fp>> {
    let mut values = Secret::new(Vec::with_capacity(8 * first.len()));
    for e in 0..first.len() {
        let mut sum = mu * first[e];
        if e < second.len() {
            sum = sum + (second[e] - Kp::at(masks, e)).scale(weight);
        }
        values.extend_from_slice(&sum.0);
    }
    values
}

/// Evaluates at x a polynomial given by its coefficients, from the constant up.
fn value_at(coefficients: &[Fp], x: Fp) -> Fp {
    let mut value = Fp::ZERO;
    let mut c = coefficients.len();
    while c > 0 {
        c -= 1;
        value = value * x + coefficients[c];
    }
    value
}

/// Computes the slot sum of Test::Products. The parties of S list x and y of the first part, eight values
/// each and sixteen in all, and these must fit degree `degree` over S. The result is the sum over slots h of
/// ς^(h+1) x(sl_h) y(sl_h), where `factors` holds ς^(h+1). Returns None if a column does not fit. `rows`
/// holds each party's sixteen values in party order, x first and then y.
pub fn over_slots_fitted(
    parties: &[u8],
    degree: usize,
    rows: &[Fp],
    factors: &[Kp],
    slots: &[Fp],
) -> Option<Kp> {
    let coefficients = Fit::<Fp>::coefficients(parties, degree).open(rows)?;
    let mut products = Vec::with_capacity(slots.len());
    for s in 0..slots.len() {
        let mut at = [Fp::ZERO; 16];
        for g in 0..16 {
            at[g] = value_at(&coefficients[(degree + 1) * g..(degree + 1) * (g + 1)], slots[s]);
        }
        products.push(Kp::at(&at, 0) * Kp::at(&at, 1));
    }
    Some(over_slots(factors, &products))
}

/// Gives H at the points whose sums came back: the sums plus this signer's masks.
fn unmasked(sums: &[Fp], masks: &[Fp]) -> Secret<Vec<Kp>> {
    let mut h = Secret::new(Vec::with_capacity(sums.len() / 8));
    for e in 0..sums.len() / 8 {
        h.push(Kp::at(sums, e) + Kp::at(masks, e));
    }
    h
}

/// A party's lists from the weighing step up to the first fold. At a helper the lists of the second part and
/// z are empty.
struct Lists {
    first: FirstPart,
    xk: Secret<Vec<Kp>>,
    yk: Secret<Vec<Fp>>,
    z: Secret<Vec<Kp>>,
    /// The party's weights for the two product rounds: L^ς over the slots, and its Lagrange weight at 0 among
    /// the dealers. They are public but differ from party to party. Each lies on the heap in one element, so
    /// that no frame of the run keeps a copy.
    mu: Secret<Vec<Kp>>,
    weight: Secret<Vec<Fp>>,
}

/// A party's lists between the first fold and the opening: X and Y at the points 0 to M_2 of each part, and
/// H(γ_c') in z.
struct Folded {
    x: Secret<Vec<Kp>>,
    y: Secret<Vec<Kp>>,
    xk: Secret<Vec<Kp>>,
    yk: Secret<Vec<Kp>>,
    z: Secret<Vec<Kp>>,
}

/// Gives where each part of the check's output values starts after the four coins: the masks of the first
/// fold, the pair (x'_0, y'_0), and the masks of the second fold.
fn starts(k1: usize) -> [usize; 3] {
    [32, 16 * k1 + 16, 16 * k1 + 32]
}

/// Reads two elements of Kp = F_P\[Z\]/(Z^8 - 7) from a list of values, starting at element e.
fn pair_at(values: &[Fp], e: usize) -> [Kp; 2] {
    [Kp::at(values, e), Kp::at(values, e + 1)]
}

/// Computes the values of the first fold's product round. Every party contributes its products of the first
/// part under L^ς. A signer also contributes its products of the second part less its masks, under its
/// Lagrange weight among the dealers.
fn first_sums(lists: &Lists, own: &[Fp], k1: usize) -> Secret<Vec<Fp>> {
    let first = &lists.first;
    let products = tailed_products(k1, &first.x, &first.y, first.at, &first.tail);
    if lists.z.is_empty() {
        return both_sent(lists.mu[0], &products, Fp::ZERO, &[], &[]);
    }
    let kept = first_products(k1, &lists.xk, &lists.yk);
    both_sent(lists.mu[0], &products, lists.weight[0], &kept, &own[starts(k1)[0]..])
}

/// Folds both parts at γ_c' and computes the values of the second fold's product round. A signer also moves z
/// to H(γ_c'), using the sums of the first product round.
fn second_sums(
    lists: Lists,
    own: &[Fp],
    pair: &[Fp],
    sums: &[Fp],
    r: Kp,
    k1: usize,
) -> (Folded, Secret<Vec<Fp>>) {
    let ((pieces, all), at) = (roots_as_points(k1), starts(k1));
    let weights = weights_at(r, &pieces);
    let first = &lists.first;
    let (x, y) = tailed_fold(&weights, &first.x, &first.y, first.at, &first.tail, pair_at(pair, 0));
    let products = second_products(&x, &y);
    let (mut z, empty) = (lists.z, Secret::new(Vec::new()));
    if z.is_empty() {
        let sent = both_sent(lists.mu[0], &products, Fp::ZERO, &[], &[]);
        return (Folded { x, y, xk: empty, yk: Secret::new(Vec::new()), z }, sent);
    }
    let h = unmasked(sums, &own[at[0]..]);
    let moved = weights_at(r, &all);
    z[0] = moved[0] * less(z[0], &h[..k1 - 1]) + inner(&moved[1..], &h);
    let (xk, yk) = fold(&weights, &lists.xk, &lists.yk, pair_at(own, at[1] / 8));
    let kept = second_products(&xk, &yk);
    let sent = both_sent(lists.mu[0], &products, lists.weight[0], &kept, &own[at[2]..]);
    (Folded { x, y, xk, yk, z }, sent)
}

/// Folds at γ_c'' and forms the party's entry of the opening round. Every party lists its shares of x and y
/// of the first part and its Comb over working values. A signer adds x', y' and z of the second part and its
/// Comb over output values modulo P and modulo q.
fn last_entry(
    folded: Folded,
    own: &[Fp],
    sums: &[Fp],
    r: Kp,
    [k1, k2]: [usize; 2],
    fits: [Secret<Vec<u8>>; 3],
) -> Vec<u8> {
    let weights = weights_at(r, &integers_as_points(k2));
    let mut left = Secret::new(Vec::with_capacity(16));
    left.extend_from_slice(&inner(&weights, &folded.x).0);
    left.extend_from_slice(&inner(&weights, &folded.y).0);
    let entry = joined(&Secret::new(write_values(&left)), &fits[0]);
    if folded.z.is_empty() {
        return entry;
    }
    let entry = Secret::new(entry);
    let (h, all) = (unmasked(sums, &own[starts(k1)[2]..]), weights_at(r, &integers_as_points(2 * k2)));
    let mut kept = Secret::new(Vec::with_capacity(24));
    kept.extend_from_slice(&inner(&weights, &folded.xk).0);
    kept.extend_from_slice(&inner(&weights, &folded.yk).0);
    kept.extend_from_slice(
        &(all[0] * h[0] + all[1] * less(folded.z[0], &h[1..k2]) + inner(&all[2..], &h[1..])).0,
    );
    let entry = Secret::new(joined(&entry, &Secret::new(write_values(&kept))));
    let entry = Secret::new(joined(&entry, &fits[1]));
    joined(&entry, &fits[2])
}

/// The length M of the packed check for `attempts` attempts and κ = `k` slots: the larger of the first part's
/// count of products and 2816 per attempt.
pub fn packed_products(attempts: usize, k: usize) -> usize {
    let (c, groups) = (SYLVESTER.div_ceil(k), attempts.div_ceil(k));
    let first = 82 * 11 * c * attempts + 3457 * groups + c + 1;
    if first > 2816 * attempts { first } else { 2816 * attempts }
}

/// The fields of the weighing round, in which the dealers list γ_c, ς and γ_q to all of S.
fn first_coins() -> Vec<Field> {
    vec![
        Field::of(Route::Listed, vec![Vector::values(8), Vector::values(8), Vector::values_q(16)])
            .from(Side::Dealers),
    ]
}

/// Reads the coins γ_c, ς and γ_q as the dealers listed them at degree f (`Test::CoinDegree`).
/// `Test::CoinRange` requires ς to be nonzero.
fn opened_first(received: &Received) -> Result<(Kp, Kp, Kq), End> {
    let (r0, sigma, r_q) =
        (listed::<Fp>(received, 0)?, listed::<Fp>(received, 1)?, listed::<Fq>(received, 2)?);
    check(Test::CoinRange, sigma != Kp::zero())?;
    Ok((r0, sigma, r_q))
}

/// Reads the coin γ_c'' of the second fold for a packed batch of this many attempts and slots.
/// `Test::CoinRange` refuses values from 1 to M_2, the second count of pieces of the packed check's products.
/// Such a coin would open a sum that no mask hides.
fn second_fold(received: &Received, attempts: usize, k: usize) -> Result<Kp, End> {
    last_coin(received, packed_products(attempts, k))
}

/// The fields of the two fold coin rounds, in which the dealers list γ_c' or γ_c''.
fn coin() -> Vec<Field> {
    vec![Field::of(Route::Listed, vec![Vector::values(8)]).from(Side::Dealers)]
}

/// The fields of the two fold product rounds for this many elements, which all of S send under pads over S.
fn summed(count: usize) -> Vec<Field> {
    vec![Field::values(8 * count).from(Side::Old)]
}

/// The fields of the opening round. Each party of S sends its shares of x and y of the first part and its
/// Comb over working values. Each signer adds its shares of x', y' and z of the second part and its Comb over
/// output values modulo P and modulo q.
fn gate() -> Vec<Field> {
    let (p, q) = (Vector::values(8), Vector::values_q(16));
    let signers = vec![Vector::values(16), p, Vector::values(24), p, q];
    vec![Field::of(Route::Echo(Name::Gate), signers).with_other_entry(vec![Vector::values(16), p])]
}

/// Masks a party's values for a fold's product round with the pad over all of S for the next round.
fn padded_over_s(link: &Link, mut values: Secret<Vec<Fp>>) -> Vec<u8> {
    link.pad_run("show pad", link.round, Side::Old, &mut values);
    write_values(&values)
}

/// Collects vector `k` of each party's entry on a side, party after party.
fn rows_of<F: Scalar>(received: &Received, side: Side, k: usize) -> Vec<F> {
    let (quorum, mut rows) = (received.quorum(), Vec::new());
    for place in quorum.places(side) {
        let forms = received.field(0).entry_of(quorum, place);
        let start = len(&forms[..k]);
        read_into(&received.entry(0, place)[start..start + forms[k].len()], &mut rows);
    }
    rows
}

/// The slot points sl_0 = 0 and sl_h = 128 + h, `k` in all.
pub fn slot_points(k: usize) -> Vec<Fp> {
    let mut slots = Vec::with_capacity(k);
    slots.push(Fp::ZERO);
    for s in 1..k {
        slots.push(Fp::small(128 + s as i64));
    }
    slots
}

/// The rows of the opening round, party after party. They hold x and y of the first part and the Comb over
/// working values from each party of S. They also hold x', y' and z of the second part and the two Comb
/// values over output values from each signer.
struct GateRows {
    first: Vec<Fp>,
    plain: Vec<Fp>,
    kept: Vec<Fp>,
    kept_p: Vec<Fp>,
    kept_q: Vec<Fq>,
}

/// Runs the tests of the opening round at the degrees of the packed form: f̄ = f + κ - 1 over S, and f over
/// W.
fn gate_holds(
    parties: &[u8],
    signers: &[u8],
    f: usize,
    k: usize,
    factors: &[Kp],
    rows: &GateRows,
) -> Result<(), End> {
    let d = f + k - 1;
    gate_at(parties, signers, d, f, k, factors, rows)
}

/// Runs `Test::Products` and `Test::DealtDegree` on the rows of the opening round. `Test::Products` requires
/// that the first part's x and y fit degree `d` over S and that the signers' x', y' and z fit degree f over
/// W. It also requires that the sum over slots of ς^(h+1) x_h y_h, plus x' y', equals z. `Test::DealtDegree`
/// requires that the Comb over working values fits degree `d` over S and that both Comb values over output
/// values fit degree f over W.
fn gate_at(
    parties: &[u8],
    signers: &[u8],
    d: usize,
    f: usize,
    k: usize,
    factors: &[Kp],
    rows: &GateRows,
) -> Result<(), End> {
    let first = over_slots_fitted(parties, d, &rows.first, factors, &slot_points(k));
    let kept = Fit::<Fp>::at_zero(signers, f).open(&rows.kept);
    let holds = match (first, kept) {
        (Some(slots), Some(kept)) => slots + Kp::at(&kept, 0) * Kp::at(&kept, 1) == Kp::at(&kept, 2),
        _ => false,
    };
    check(Test::Products, holds)?;
    let plain = Fit::<Fp>::at_zero(parties, d).open(&rows.plain).is_some();
    let kept_p = Fit::<Fp>::at_zero(signers, f).open(&rows.kept_p).is_some();
    let kept_q = Fit::<Fq>::at_zero(signers, f).open(&rows.kept_q).is_some();
    check(Test::DealtDegree, plain && kept_p && kept_q)
}

/// Runs the tests of the opening round at each party, on the rows received.
fn gated(received: &Received, k: usize, factors: &[Kp]) -> Result<(), End> {
    let quorum = received.quorum();
    let rows = GateRows {
        first: rows_of::<Fp>(received, Side::Old, 0),
        plain: rows_of::<Fp>(received, Side::Old, 1),
        kept: rows_of::<Fp>(received, Side::Signers, 2),
        kept_p: rows_of::<Fp>(received, Side::Signers, 3),
        kept_q: rows_of::<Fq>(received, Side::Signers, 4),
    };
    gate_holds(&quorum.points(Side::Old), &quorum.points(Side::Signers), quorum.f, k, factors, &rows)
}

/// Runs the weighing step at a party. The first part comes from the party's claims. At a signer the second
/// part comes from `take_summed`, with weights that follow those of the first part's claims.
fn weighed(packed: &mut Packed, link: &Link, coins: [Kp; 2], k: usize, length: usize) -> Lists {
    let (quorum, place) = (&link.quorum, link.place);
    let (r, factors, slots) = (coins[0], slot_factors(coins[1], k), slot_points(k));
    let at = Fp::small(quorum.point(place) as i64);
    let first = first_part(packed, r, &factors, &slots, at, length);
    let slot_weight = mu(&numbers(&quorum.points(Side::Old)), at, &slots, &factors);
    let weight = at_zero(&numbers(&quorum.points(Side::Dealers)), at);
    if !quorum.has(Side::Signers, place) {
        let (xk, yk, z) = (Secret::new(Vec::new()), Secret::new(Vec::new()), Secret::new(Vec::new()));
        return Lists {
            first,
            xk,
            yk,
            z,
            mu: Secret::new(vec![slot_weight]),
            weight: Secret::new(vec![weight]),
        };
    }
    let (mut xk, yk, mut z) = packed.take_summed().weigh(r, length);
    for i in 0..xk.len() {
        xk[i] = first.top * xk[i];
    }
    z[0] = first.z[0] + first.top * z[0];
    Lists { first, xk, yk, z, mu: Secret::new(vec![slot_weight]), weight: Secret::new(vec![weight]) }
}

/// The share of γ_c, followed by those of ς and γ_q. Each piece is wiped.
fn first_listed(first: Vec<u8>, own: &[Fp], rq: &[Fq]) -> Vec<u8> {
    let both = Secret::new(joined(&Secret::new(first), &Secret::new(write_values(&own[8..16]))));
    joined(&both, &Secret::new(write_values(rq)))
}

/// Forms a dealer's entry in the list of coin n: γ_c, ς and γ_q for n = 0, γ_c' for n = 1 and γ_c'' for n =
/// 2. Other parties list nothing, and the coordinator adds nothing.
fn listed_coins(link: Option<&Link>, own: &[Fp], rq: &[Fq], n: usize) -> Data {
    match link {
        Some(link) => {
            let mut entry = Vec::new();
            if link.quorum.is_dealer(link.place) && !own.is_empty() {
                let first = if n == 0 { 0 } else { 8 * n + 8 };
                entry = write_values(&own[first..first + 8]);
                if n == 0 {
                    entry = first_listed(entry, own, rq);
                }
            }
            vec![entry]
        }
        None => Data::new(),
    }
}

/// The check's own values: the output values modulo P, the working values modulo P and the output values
/// modulo q.
pub(crate) type Own = (Secret<Vec<Fp>>, Secret<Vec<Fp>>, Secret<Vec<Fq>>);

/// Takes the check's own values and closes both programs. The coordinator gets none.
fn taken(packed: &mut Packed, sizes: [usize; 2]) -> Own {
    let own = packed.take_check(sizes);
    packed.close();
    own
}

/// Runs the weighing step at a party and forms its entry of the first fold's product round. The coordinator
/// does nothing here.
fn first_step(
    link: Option<&Link>,
    packed: &mut Packed,
    own: &[Fp],
    coins: [Kp; 2],
    k: usize,
    k1: usize,
    k2: usize,
) -> (Option<Lists>, Data) {
    match link {
        Some(link) => {
            let lists = weighed(packed, link, coins, k, k1 * k2);
            let sent = padded_over_s(link, first_sums(&lists, own, k1));
            (Some(lists), vec![sent])
        }
        None => (None, Data::new()),
    }
}

/// Folds at γ_c' at a party and forms its entry of the second fold's product round. The coordinator does
/// nothing here.
fn second_step(
    link: Option<&Link>,
    lists: Option<Lists>,
    own: &[Fp],
    pair: &[Fp],
    sums: &[Fp],
    r: Kp,
    k1: usize,
) -> (Option<Folded>, Data) {
    match lists {
        Some(lists) => match link {
            Some(link) => {
                let (folded, sent) = second_sums(lists, own, pair, sums, r, k1);
                (Some(folded), vec![padded_over_s(link, sent)])
            }
            None => (None, Data::new()),
        },
        None => (None, Data::new()),
    }
}

/// Folds at γ_c'' at a party and forms its entry of the opening round. The coordinator does nothing here.
fn last_step(
    folded: Option<Folded>,
    packed: &Packed,
    own: &[Fp],
    sums: &[Fp],
    coins: (Kp, Kq, Kp),
    sizes: [usize; 2],
) -> Data {
    match folded {
        Some(folded) => vec![last_entry(folded, own, sums, coins.2, sizes, packed.fits(coins.0, coins.1))],
        None => Data::new(),
    }
}

/// Runs the six rounds of the check of a packed batch (section 5 of the packed form), once the reply to the
/// last Reveal has been received. The coordinator carries each round and makes its tests before the reply
/// leaves. Each party also forms its entries: a helper on the first part alone and a signer on both parts. A
/// dealer also lists the coins. Unlike the plain check, it keeps the working shares and masks until the
/// reply to its last round. They are dropped before the echo committed.
pub async fn check_packed(role: &mut impl Running, packed: &mut Packed) -> Result<(), End> {
    let quorum = role.quorum().clone();
    let (k, products) = (quorum.k, packed_products(packed.layout.attempts, quorum.k));
    let [k1, k2] = pieces(products);
    let (own, pair, rq) = clearing!(taken(packed, [k1, k2]));
    let (r0, sigma, r_q) =
        opened_first(&role.carry(first_coins(), clearing!(listed_coins(role.link(), &own, &rq, 0))).await?)?;
    let factors = slot_factors(sigma, k);
    let (lists, data) = clearing!(first_step(role.link(), packed, &own, [r0, sigma], k, k1, k2));
    let sums = role.carry(summed(2 * k1 - 2), data).await?;
    let r1 = listed::<Fp>(&role.carry(coin(), clearing!(listed_coins(role.link(), &own, &rq, 1))).await?, 0)?;
    let (folded, data) = clearing!(second_step(role.link(), lists, &own, &pair, &sums.values(0), r1, k1));
    let sums = role.carry(summed(2 * k2), data).await?;
    let r2 = second_fold(
        &role.carry(coin(), clearing!(listed_coins(role.link(), &own, &rq, 2))).await?,
        packed.layout.attempts,
        k,
    )?;
    let data = clearing!(last_step(folded, packed, &own, &sums.values(0), (r0, r_q, r2), [k1, k2]));
    gated(&role.carry(gate(), data).await?, k, &factors)
}
