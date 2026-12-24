//! What cheaters form from their own state and from relayed bytes. The honest party stands at place 0.
use glaze_lasting::check::Claim;
use glaze_lasting::code::{self, Columns, Table};
use glaze_lasting::columns;
use glaze_lasting::matrix::Matrix;
use glaze_lasting::pairs::{Pairs, draw_p};
use glaze_lasting::params::{COLUMNS, CUT, DEGREE, FREE, GAPS, MASKS, OPENED, SAMPLE_BITS, WIDTH};
use glaze_lasting::ring::{self, Vectors};
use glaze_lasting::store::Loaded;
use glaze_lasting::zq::{self, Q, Zq};
use mldsa::keccak::Xof;
use moulin_core::field::{Fp, P};
use moulin_core::secret::Secret;
use moulin_mpc::ring::I192;
use moulin_mpc::toss::Coin;
use moulin_mpc::wire::Vector;

type Digest = [u8; 64];

/// 2^57 times a sent sample, or a sum of so many, plus the middle of the bits that were cut.
pub fn whole(sent: u128, count: u128) -> Zq {
    Zq::from_big(I192::from_i128(sent as i128).shl(CUT)) + Zq::from_words(count << (CUT - 1), 0)
}

/// The n samples at the start of these bytes.
pub fn samples(bytes: &[u8], n: usize) -> Vec<u128> {
    Vector::integers(n, SAMPLE_BITS).read_wide(&bytes[..n * SAMPLE_BITS as usize / 8])
}

/// Adds so many steps of 2^57 to the first coefficient of each sample, and gives the shifts modulo Q.
pub fn shift(bytes: &mut [u8], n: usize, steps: u128) -> Vec<Zq> {
    let (mut sent, mut by, mut out) = (samples(bytes, n), Vec::new(), Vec::new());
    for x in sent.iter_mut().step_by(DEGREE) {
        let new = (*x + steps) % (1 << SAMPLE_BITS);
        by.push(whole(new, 0) - whole(*x, 0));
        *x = new;
    }
    Vector::integers(n, SAMPLE_BITS).write_wide(&mut out, &sent);
    bytes[..out.len()].copy_from_slice(&out);
    by
}

/// G times such a shift.
pub fn projected(g: &Matrix, by: &[Zq]) -> Vec<Zq> {
    let term = |r: usize, j: usize| by[j] * Zq::from_i64(g.row(r)[DEGREE * j] as i64);
    (0..MASKS).map(|r| (0..by.len()).fold(Zq::ZERO, |sum, j| sum + term(r, j))).collect()
}

/// The sum of the cheaters' shares of zero, which is that of the honest party with the other sign.
pub fn zero(cheaters: &[Pairs], label: &str, on: &Digest, n: usize) -> Vec<Zq> {
    let mut sum = vec![Zq::ZERO; n];
    cheaters.iter().for_each(|p| p.add_zero_q(label, &[on], &mut sum));
    sum
}

/// Changes the residues of a handed message, puts other bytes after them, and tags it anew.
pub fn rehand(
    from: &Pairs,
    to: usize,
    step: (u8, &Digest),
    part: &mut [u8],
    change: impl FnOnce(&mut [Zq]),
    tail: &[u8],
) {
    let count = (part.len() - 32 - tail.len()) * 8 / zq::BITS;
    let (mut values, mut bytes, mut out) =
        (zq::unpack(&part[..zq::bytes(count)], count).expect("residues"), Vec::new(), Vec::new());
    change(&mut values);
    zq::pack(&values, &mut bytes);
    bytes.extend_from_slice(tail);
    from.hand(to, step.0, step.1, &bytes, &mut out);
    part.copy_from_slice(&out);
}

/// The weights chi of the early test, and the sum that it forms on lasting and fresh tags or keys.
pub fn early(
    a: &Vectors,
    g: &Matrix,
    toss: &Coin,
    on: (Zq, &Table, &[Zq]),
    rows: usize,
) -> (Vec<Zq>, Columns) {
    let mut s = Xof::labelled(b"glaze-lasting/early").with(&toss.stream(0, 0).bytes::<64>()).finish();
    let chi = Vec::from_iter((0..MASKS).map(|_| Zq::draw(&mut s)));
    let weights = Vec::from_iter(a.adjoint(&g.back(&chi)).into_iter().map(|x| -x));
    let fresh = Table { rows: on.2.len() / COLUMNS, data: Secret::new(on.2.to_vec()) };
    let lasting = code::dots(&[code::encode_grouped(&weights)], on.1)[0];
    let (masks, cover) = (code::dot(&code::encode(&chi), &fresh, 0), fresh.row(rows));
    (chi, std::array::from_fn(|c| on.0 * lasting[c] + masks[c] + cover[c]))
}

/// The message of the early test with d added to the polynomial, on these sums of tags.
pub fn reopen(from: &Pairs, to: usize, digest: &Digest, part: &mut [u8], d: &Columns, tags: Columns) {
    let hash = columns::hash(digest, from.party(), to, &[tags]);
    rehand(from, to, (5, digest), part, |r| (0..OPENED).for_each(|c| r[c] += d[c]), &hash);
}

/// The residue near which a sent share of a product puts its term over P.
pub fn term(sent: u64, bits: u32) -> Zq {
    Zq::from_big(Q.mul_u64(sent).shr(bits))
}

/// x times this number over Q, to the nearest integer.
pub fn part(x: Zq, of: u64) -> u64 {
    x.value().mul_u64(of).add(I192::pow2(131)).shr(132).low_i64() as u64
}

/// 1 / P modulo Q.
pub fn over_p() -> Zq {
    Zq::from_u64(P).inverse()
}

/// The product of two lists of elements.
pub fn times(x: &[Zq], y: &[Zq]) -> Vec<Zq> {
    let (mut x, mut y) = (x.to_vec(), y.to_vec());
    ring::forward(&mut x);
    ring::forward(&mut y);
    x.iter_mut().zip(y).for_each(|(a, b)| *a = *a * b);
    ring::backward(&mut x);
    x
}

/// The coefficients of <a_j, x> for all j.
pub fn inner(a: &Vectors, x: &[Zq]) -> Vec<Zq> {
    let mut hat = x.to_vec();
    ring::forward(&mut hat);
    let mut out = a.inner(&hat).to_vec();
    ring::backward(&mut out);
    out
}

/// The solution of the first equations on so many unknowns. The last entry of a row is its right side.
pub fn eliminate(mut rows: Vec<Vec<Zq>>, count: usize) -> Vec<Zq> {
    rows.truncate(count);
    for c in 0..count {
        let inverse = rows[c][c].inverse();
        let top = Vec::from_iter(rows[c].iter().map(|&x| x * inverse));
        for row in rows.iter_mut() {
            let factor = row[c];
            (c..=count).for_each(|x| row[x] -= factor * top[x]);
        }
        rows[c] = top;
    }
    rows.iter().map(|row| row[count]).collect()
}

/// The x of this rank with <a_j, x> = b_j, from the first samples of these sessions, root by root.
pub fn solve(sessions: &[(&Vectors, Vec<Zq>)], rank: usize) -> Vec<Zq> {
    let unit =
        |u| Vec::from_iter((0..rank * DEGREE).map(|i| if i / DEGREE == u { Zq::ONE } else { Zq::ZERO }));
    let mut columns = vec![Vec::new(); rank + 1];
    for (a, b) in sessions {
        (0..rank).for_each(|u| columns[u].extend_from_slice(&a.inner(&unit(u))));
        columns[rank].extend_from_slice(b);
    }
    ring::forward(&mut columns[rank]);
    let mut out = vec![Zq::ZERO; rank * DEGREE];
    for i in 0..DEGREE {
        let row = |j| Vec::from_iter(columns.iter().map(|x| x[DEGREE * j + i]));
        let found = eliminate(Vec::from_iter((0..rank).map(row)), rank);
        (0..rank).for_each(|u| out[DEGREE * u + i] = found[u]);
    }
    ring::backward(&mut out);
    out
}

/// "so many of so many" entries that agree.
pub fn agree<T: PartialEq>(found: &[T], truth: &[T]) -> String {
    format!("{} of {}", found.iter().zip(truth).filter(|(a, b)| a == b).count(), truth.len())
}

/// What a prover holds for a Check on group 0 of a session with one group and five lanes.
pub struct Held<'a> {
    pub own: &'a Loaded,
    pub weight: Zq,
    pub vectors: Vectors,
    /// The verifier, with the fresh values and tags toward it before the call.
    pub to: usize,
    pub fresh: [Vec<Zq>; 2],
}

/// The message of Check for claims on n slots whose values are too high by known errors. Omega moves by the weighted
/// errors of each lane, and the sums of tags move by digit times the false part at the nine last columns.
pub fn false_check(
    from: &Pairs,
    held: &Held,
    cx: &Digest,
    asked: (usize, &[Claim], &[Fp]),
    digits: &[u16],
    part: &mut [u8],
) {
    let (n, claims, errors) = asked;
    let mut s = Xof::labelled(b"glaze-lasting/lanes").with(cx).finish();
    let (mut weights, mut shift) = (vec![vec![Fp::ZERO; n]; 5], Vec::new());
    for lane in weights.iter_mut() {
        let drawn = Vec::from_iter(claims.iter().map(|_| draw_p(&mut s)));
        let terms = claims.iter().zip(&drawn).flat_map(|(c, &x)| c.terms.iter().map(move |t| (t.0, x * t.1)));
        terms.for_each(|(slot, x)| lane[slot] = lane[slot] + x);
        shift.push(Zq::from_i64(Fp::dot(&drawn, errors).centred()));
    }
    let mut beta = vec![Vec::from_iter((0..5).map(|_| Zq::draw(&mut s)))];
    for m in 0..4 {
        let x = &beta[m];
        beta.push(vec![x[4] * Zq::from_u64(4), x[0] + x[4], x[1], x[2], x[3]]);
    }
    let fresh =
        held.fresh.each_ref().map(|x| Table { rows: x.len() / COLUMNS, data: Secret::new(x.clone()) });
    let opened = |l: usize| {
        let g = Vec::from_iter(ring::functional(&weights[l]).into_iter().map(Zq::from_i64));
        let back = [code::encode_grouped(&Vec::from_iter(held.vectors.adjoint(&g).into_iter().map(|x| -x)))];
        let unit = (0..5).map(|m| if m == l { Zq::ONE } else { Zq::ZERO });
        let row = code::encode(&Vec::from_iter(unit.chain((0..5).map(|m| beta[m][l]))));
        let sum = |lasting: &Table, fresh: &Table| {
            let (x, y) = (code::dots(&back, lasting)[0], code::dot(&row, fresh, MASKS / WIDTH));
            std::array::from_fn(|c| held.weight * x[c] + y[c])
        };
        [sum(held.own.rows(), &fresh[0]), sum(&held.own.facing(held.to).0.tags, &fresh[1])]
    };
    let lanes: Vec<[Columns; 2]> = (0..5).map(opened).collect();
    let (mut sent, mut bytes) = (zq::unpack(&part[..zq::bytes(67)], 67).expect("residues"), Vec::new());
    sent.truncate(5 + 2 * GAPS);
    (0..5).for_each(|l| sent[l] += shift[l]);
    zq::pack(&sent, &mut bytes);
    let mut second = Xof::labelled(b"glaze-lasting/second");
    [&cx[..], &[from.party() as u8, held.to as u8], &bytes].into_iter().for_each(|x| second.absorb_string(x));
    let (mut s, mut sums) = (second.finish(), Vec::new());
    for e in 0..2 {
        let xi = Vec::from_iter((0..5).map(|_| Zq::draw(&mut s)));
        let joined =
            |k: usize, c: usize| (0..5).fold(fresh[k].row(6 + e)[c], |sum, l| sum + xi[l] * lanes[l][k][c]);
        let more = code::complete(&[Zq::ZERO; FREE], zq::dot(&xi, &shift));
        let digit = |c: usize| if c < FREE { Zq::ZERO } else { Zq::from_u64(digits[c - FREE] as u64) };
        sent.extend((0..FREE).map(|c| joined(0, c)));
        sums.push(std::array::from_fn(|c| joined(1, c) + digit(c) * more[c]));
    }
    let hash = columns::hash(cx, from.party(), held.to, &sums);
    rehand(from, held.to, (12, cx), part, |x| x.copy_from_slice(&sent), &hash);
}
