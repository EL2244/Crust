//! What follows from points of a packed batch: sources, signs, nonces, noise, and equations in the key.
use crate::dealing;
use crate::layout::{Layout, slots, weights};
use crate::live::{Seen, Tested};
use attacks_moulin_helped::centred;
use mldsa::Poly;
use mldsa::ring::{add_assign, multiply, reduce_signed, sub_assign};
use moulin_core::dist::{self, BITS, COORDINATES, SIGNS};
use moulin_core::field::{Fp, Fq, P, Q, Scalar};
use moulin_core::hadamard::{PALEY, on_blocks};
use moulin_core::pack::{Vector, read_values, write_values};
use moulin_core::shamir::numbers;
use moulin_majority::channel::Channel;
use moulin_majority::coins::COIN_BITS;
use moulin_majority::committee::{Share, Shared, Task};
use moulin_majority::plain::RUNS;
use moulin_majority::prepare::placed;
use moulin_majority::wire::Reply;

/// The working values that reply n gave to place j, with their places.
fn given(task: &Task, reply: &Reply, n: usize, j: usize) -> (Vec<usize>, Vec<Fp>) {
    let places = Layout::of(task).got(&task.group, n, 0, j);
    let values = read_values(&reply.private[j][..Vector::values(places.len()).len()]);
    (places, values)
}

/// Changes what reply 3 gives to place j. The call takes the number of a returned polynomial and the point.
pub fn change(task: &Task, reply: &mut Reply, j: usize, to: impl Fn(usize, Fp) -> Fp) {
    let (places, values) = given(task, reply, 3, j);
    let values = write_values(&Vec::from_iter(places.into_iter().zip(values).map(|(g, x)| to(g, x))));
    reply.private[j][..values.len()].copy_from_slice(&values);
}

/// A party's points of the sources, from its stored share and what the coordinator gave it.
pub fn sources(share: &Share, seen: &Seen) -> Vec<Fp> {
    let (group, l, me) = (&seen.task.group, Layout::of(&seen.task), share.index as usize - 1);
    let mut ch = Channel::new(group.clone(), me, placed(share, group));
    ch.session = seen.session;
    ch.derive_session_keys();
    let (mut points, (places, values)) =
        (dealing::send(&ch, &l).1, given(&seen.task, &seen.replies[1], 2, me));
    places.into_iter().zip(values).for_each(|(g, x)| points[g] = points[g] + x);
    points[l.rest(false)..][..l.roots].to_vec()
}

/// The slots of the polynomials of degree d through the first rows of points, polynomial by polynomial.
fn in_slots(l: &Layout, rows: &[Vec<Fp>]) -> Vec<Fp> {
    let nodes = numbers::<Fp>(&Vec::from_iter(1..=l.d as u8 + 1));
    let weights = weights(&nodes, l.d + 1, &slots(0, l.k));
    let at = |g: usize, s: usize| (0..=l.d).fold(Fp::ZERO, |sum, j| sum + weights[s][j] * rows[j][g]);
    Vec::from_iter((0..l.k * l.roots).map(|n| at(n / l.k, n % l.k)))
}

/// The roots of the squares, as the coordinator returned them.
pub fn roots(seen: &Seen) -> Vec<Fp> {
    let l = Layout::of(&seen.task);
    let row = |j| {
        let (mut row, (places, values)) =
            (vec![Fp::ZERO; 2 * l.roots], given(&seen.task, &seen.replies[2], 3, j));
        places.into_iter().zip(values).for_each(|(g, x)| row[g] = x);
        row
    };
    in_slots(&l, &Vec::from_iter((0..=l.d).map(row)))
}

/// The sign of each source over its root, as a bit.
fn over(sources: &[Fp], roots: &[Fp]) -> Vec<u8> {
    sources.iter().zip(roots).map(|(a, b)| u8::from(a == b)).collect()
}

/// For judges alone: the true signs, from the shares of d + 1 parties.
pub fn true_signs(shares: &[Share], seen: &Seen) -> Vec<u8> {
    let l = Layout::of(&seen.task);
    over(&in_slots(&l, &Vec::from_iter(shares[..=l.d].iter().map(|s| sources(s, seen)))), &roots(seen))
}

/// A call on the roots and the known points of one source. It gives the first pattern of signs for which a polynomial of
/// degree d meets them, and whether no other fits.
pub fn fitting(l: &Layout, known: &[u8]) -> impl Fn(&[Fp], &[Fp]) -> (Vec<u8>, bool) + use<> {
    let (k, nodes) = (l.k, [slots(0, l.k), numbers::<Fp>(known)].concat());
    let over =
        |a: usize| (0..nodes.len()).filter(|&b| b != a).fold(Fp::ONE, |x, b| x * (nodes[a] - nodes[b])).inv();
    let check = |t: usize| Vec::from_iter((0..nodes.len()).map(|a| over(a) * nodes[a].pow(t as u64)));
    let checks = Vec::from_iter((0..nodes.len().saturating_sub(l.d + 1)).map(check));
    move |roots, points| {
        let signed = |bits: usize, s: usize| if bits >> s & 1 == 1 { roots[s] } else { -roots[s] };
        let fits = |&bits: &usize| {
            let sum = |w: &Vec<Fp>| (0..k).fold(Fp::dot(&w[k..], points), |x, s| x + w[s] * signed(bits, s));
            checks.iter().all(|w| sum(w) == Fp::ZERO)
        };
        let mut found = (0..1 << k).filter(fits);
        let first = found.next();
        let bits = Vec::from_iter((0..k).map(|s| (first.unwrap_or(0) >> s & 1) as u8));
        (bits, first.is_some() && found.next().is_none())
    }
}

/// The signs by the points of the corrupt parties, and the count of sources for which one pattern alone fits.
pub fn by_degree(corrupt: &[&Share], seen: &Seen) -> (Vec<u8>, usize) {
    let (l, roots) = (Layout::of(&seen.task), roots(seen));
    let rows = Vec::from_iter(corrupt.iter().map(|s| sources(s, seen)));
    let fit = fitting(&l, &Vec::from_iter(corrupt.iter().map(|s| s.index)));
    let one = |g: usize| fit(&roots[l.k * g..l.k * (g + 1)], &Vec::from_iter(rows.iter().map(|row| row[g])));
    let (bits, alone): (Vec<_>, Vec<_>) = (0..l.roots).map(one).unzip();
    (bits.concat(), alone.into_iter().filter(|&x| x).count())
}

/// The values that each party showed in round n.
pub fn shown(seen: &Seen, n: usize) -> Vec<Vec<Fp>> {
    let bytes = Vector::values(Layout::of(&seen.task).shown(n)).len();
    seen.sent[n - 1].iter().map(|m| read_values(&m[..bytes])).collect()
}

/// The signs from the messages of round 3, read as points of a(X)^2, and one corrupt point of a(X). It also gives the
/// count of sources whose messages are such a square.
pub fn by_squares(corrupt: &Share, seen: &Seen) -> (Vec<u8>, usize) {
    let (l, own, rows, c) =
        (Layout::of(&seen.task), sources(corrupt, seen), shown(seen, 3), corrupt.index as i64);
    let m = rows.len();
    // Row j holds the coefficients in X - c of the polynomial that is 1 at party j + 1 and 0 at the others.
    let basis = |j: usize| {
        let mut out = vec![Fp::ONE];
        for i in (0..m).filter(|&i| i != j) {
            let (root, over) = (Fp::from_i64(i as i64 + 1 - c), Fp::from_i64(j as i64 - i as i64).inv());
            out.insert(0, Fp::ZERO);
            (0..out.len() - 1).for_each(|e| out[e] = out[e] - root * out[e + 1]);
            out.iter_mut().for_each(|x| *x = *x * over);
        }
        out
    };
    let (basis, mut values, mut squares) = (Vec::from_iter((0..m).map(basis)), Vec::new(), 0);
    for g in 0..l.roots {
        let square =
            Vec::from_iter((0..m).map(|e| (0..m).fold(Fp::ZERO, |x, j| x + basis[j][e] * rows[j][g])));
        let (mut a, over) = (vec![own[g]], (own[g] + own[g]).inv());
        let inner = |a: &[Fp], e: usize, from: usize| {
            (from..=e - from)
                .filter(|&i| i < a.len() && e - i < a.len())
                .fold(Fp::ZERO, |x, i| x + a[i] * a[e - i])
        };
        for e in 1..=l.d {
            a.push((square[e] - inner(&a, e, 1)) * over);
        }
        squares += usize::from((0..m).all(|e| inner(&a, e, 0) == square[e]));
        let at = |x: Fp| a.iter().rev().fold(Fp::ZERO, |sum, &y| sum * (x - Fp::from_i64(c)) + y);
        values.extend(slots::<Fp>(0, l.k).into_iter().map(at));
    }
    (over(&values, &roots(seen)), squares)
}

/// The source of sign e of polynomial p among n kinds, as the batch orders them.
pub fn in_block(l: &Layout, n: usize, e: usize, p: usize) -> usize {
    let block = PALEY * l.c;
    block * (n * (p / block) + e) + p % block
}

/// The nonces of all attempts in a row, and E + r of each attempt that is not void.
pub fn hidden(seen: &Seen, signs: &[u8]) -> (Vec<Fp>, Vec<Option<Fp>>) {
    let l = Layout::of(&seen.task);
    let sign = |g: usize, e: usize| {
        let [p, s] = l.coordinate(g / COORDINATES, g % COORDINATES);
        signs[l.k * in_block(&l, RUNS, e, p) + s]
    };
    let entry =
        |g| dist::entry(&std::array::from_fn(|e| sign(g, e)), &std::array::from_fn(|e| sign(g, SIGNS + e)));
    let mut x = Vec::from_iter((0..COORDINATES * seen.task.attempts).map(|g| Fp::from_i64(entry(g))));
    on_blocks(&mut x);
    x.iter_mut().enumerate().filter(|(g, _)| sign(*g, SIGNS + BITS) == 0).for_each(|(_, x)| *x = -*x);
    let coin = |i: usize| {
        let bit = |n: usize| signs[l.k * (RUNS * l.b + COIN_BITS * (i / l.k) + n) + i % l.k];
        let number =
            |first: usize, bits: usize| (0..bits).map(|n| u64::from(bit(first + n)) << n).sum::<u64>();
        let noise =
            dist::noise(&std::array::from_fn(|n| number(46 * n, 46)), &std::array::from_fn(|n| bit(552 + n)));
        let mask = [number(676, 44), number(720, 44)].into_iter().find(|&r| r < P)?;
        Some(Fp::reduce(noise) + Fp::reduce(mask))
    };
    (x, (0..seen.task.attempts).map(coin).collect())
}

fn conjugate(a: &Poly) -> Poly {
    std::array::from_fn(|i| if i == 0 { a[0] } else { (Q - a[256 - i]) % Q })
}

fn poly(x: impl Fn(usize) -> i64) -> Poly {
    std::array::from_fn(|i| reduce_signed(x(i)))
}

/// The conjugates of the entries of A, column by column.
pub fn turned(on: &Shared) -> Vec<Vec<Poly>> {
    let column = |j: usize| {
        let unit = Vec::from_iter((0..1_280).map(|k| if k == 256 * j { Fq::ONE } else { Fq::ZERO }));
        let a = on.key.matrix().times(&unit);
        a.chunks(256).map(|a| conjugate(&poly(|i| a[i].value().into()))).collect()
    };
    (0..5).map(column).collect()
}

/// One equation mod q in the 128 values of the autocorrelation and in s1. Less E + r, the opened v is a small integer
/// that is linear in the key, and s2 is t - A s1.
pub fn equation(seen: &Seen, on: &Shared, turned: &[Vec<Poly>], x: &[Fp], coin: Fp, t: &Tested) -> Vec<Fq> {
    let c = conjugate(&poly(|i| t.pick.c[i]));
    let on_s = |b: usize| multiply(&c, &poly(|i| -12 * seen.task.params.scale(b) * x[256 * b + i].centred()));
    let on_s = Vec::from_iter((0..11).map(on_s));
    let mut row =
        Vec::from_iter((0..128).map(|j| Fq::from_i64(t.pick.cc[j] * if j == 0 { -12 } else { -24 })));
    for j in 0..5 {
        let (mut own, mut through) = (on_s[j], [0; 256]);
        (0..6).for_each(|i| add_assign(&mut through, &multiply(&turned[j][i], &on_s[5 + i])));
        sub_assign(&mut own, &through);
        row.extend(own.map(|x| Fq::reduce(x.into())));
    }
    let on_t = Vec::from_iter(on_s[5..].as_flattened().iter().map(|&x| Fq::reduce(x.into())));
    row.push(Fq::small(centred(t.v - coin)) - Fq::dot(&on_t, on.key.t()));
    row
}
