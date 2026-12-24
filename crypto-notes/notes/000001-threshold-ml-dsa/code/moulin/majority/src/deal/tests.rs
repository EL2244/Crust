//! A test that dealt values are free against f corrupt parties and the coordinator.
//!
//! All that a deal sends or gives is linear in the values of its streams, and dealings of one kind follow one map. So
//! the dealings of a run are samples, and the rank that the outputs add to the rank of a view counts the dimensions
//! that the view leaves open.
use moulin_core::fips::{LEN_K, Matrix, PublicKey};
use moulin_core::hash::shake;
use moulin_core::pack::read_values;

use super::*;
use crate::committee::{Committee, KEM_KEY, KEY, Shared, Task};
use crate::group::span;
use crate::wire::{Cut, reply};

/// The dimensions of the targets that the view leaves open. Each column holds one value of each sample.
pub(crate) fn free<F: Scalar>(view: &[Vec<F>], targets: &[Vec<F>]) -> usize {
    let (mut basis, mut ranks) = (Vec::<(usize, Vec<F>)>::new(), [0; 2]);
    let step = targets[0].len() / (view.len() + targets.len() + 8);
    for (n, column) in view.iter().chain(targets).enumerate() {
        let mut column = Vec::from_iter(column.iter().copied().step_by(step));
        for (pivot, other) in &basis {
            let x = column[*pivot];
            column.iter_mut().zip(other).for_each(|(a, &b)| *a = *a - x * b);
        }
        if let Some(pivot) = column.iter().position(|&x| x != F::ZERO) {
            let over = column[pivot].inv();
            basis.push((pivot, column.into_iter().map(|x| x * over).collect()));
            ranks[(n >= view.len()) as usize] += 1;
        }
    }
    ranks[1]
}

/// The public part of a sharing among n parties, with no key behind it.
pub(crate) fn shared(t: usize, n: usize, mark: u8) -> Shared {
    let keys = Vec::from_iter((0..n).map(|i| vec![i as u8; KEM_KEY]));
    let key = PublicKey::new(Matrix::expand(&[0; 32]), vec![Fq::ZERO; LEN_K]);
    Shared { name: [1; 64], committee: Committee::new(t as u8, &keys, &[mark; 96]).unwrap(), key }
}

/// The channels of all places after round 1, on pair keys from a hash.
pub(crate) fn channels(group: &Group) -> Vec<Channel> {
    let key = |i: usize, j: usize| shake(136, &[&[i.min(j) as u8, i.max(j) as u8]]).bytes::<KEY>();
    let one = |i| {
        let keys = Vec::from_iter((0..group.size()).flat_map(|j| key(i, j)));
        let mut ch = Channel::new(group.clone(), i, Secret::new(keys));
        ch.session = [3; 64];
        ch.derive_session_keys();
        ch
    };
    (0..group.size()).map(one).collect()
}

/// The stream from place i to place j, as the channel's party reads it.
pub(crate) fn stream<F: Scalar>(
    ch: &Channel,
    label: &str,
    kept: bool,
    pair: [usize; 2],
    count: usize,
) -> Vec<F> {
    let mut values = vec![F::ZERO; count];
    ch.draw(label, &Deal::name(kept), &[pair], true, count, &mut values, &[0]);
    values
}

/// All streams under a label that these places can read.
pub(crate) fn known<F: Scalar>(
    all: &[Channel],
    corrupt: &[usize],
    label: &str,
    kept: bool,
    count: usize,
) -> Vec<Vec<F>> {
    let pairs = corrupt.iter().flat_map(|&c| all[c].group.partners(c).into_iter().map(move |o| (c, o)));
    let both =
        |(c, o): (usize, usize)| [[c, o], [o, c]].map(|pair| stream(&all[c], label, kept, pair, count));
    pairs.filter(|&(c, o)| c < o || !has(corrupt, o)).flat_map(both).collect()
}

/// The values at x of the polynomials through one row for each point.
pub(crate) fn through<F: Scalar>(points: &[u8], rows: &[impl AsRef<[F]>], x: F) -> Vec<F> {
    let mut out = vec![F::ZERO; rows[0].as_ref().len()];
    for (weight, row) in lagrange(&numbers(points), x).into_iter().zip(rows) {
        out.iter_mut().zip(row.as_ref()).for_each(|(a, &b)| *a = *a + weight * b);
    }
    out
}

/// Output r of dealing g, at place width g + r, is the sum over the dealers of the r-th power of their point times
/// their value in that dealing.
pub(crate) fn mixed<F: Scalar>(dealers: &[u8], rows: &[Vec<F>], width: usize, count: usize) -> Vec<F> {
    let powers = Vec::from_iter(dealers.iter().map(|&x| powers(F::small(x.into()), width)));
    let one =
        |n: usize| powers.iter().zip(rows).fold(F::ZERO, |x, (p, row)| x + p[n % width] * row[n / width]);
    (0..count).map(one).collect()
}

/// A party's points of a deal in one field, formed from the streams and the pieces as the specification says.
fn points_as_specified<F: Scalar>(ch: &Channel, kept: bool, count: usize, pieces: &[Vec<F>]) -> Vec<F> {
    let (group, me, dealers) = (&ch.group, ch.me, ch.group.dealers());
    let (width, to_new) = (dealers.len() - group.f, kept && group.new > 0);
    let (circle, degree) = if to_new { (group.news(), group.new_f) } else { (dealers.clone(), group.f) };
    let seeded = |d: usize| Vec::from_iter((1..degree + 2).map(|k| circle[(d + k) % circle.len()]));
    let (draw, mut pieces) =
        (|label, pair| stream(ch, label, kept, pair, count.div_ceil(width)), pieces.iter());
    let row = |(d, &i): (usize, &usize)| {
        if i == me {
            let fixed = Vec::from_iter(seeded(d).into_iter().map(|j| draw(POINT, [me, j])));
            through(&group.points(&seeded(d)), &fixed, F::small(group.point(me).into()))
        } else if has(&seeded(d), me) {
            draw(POINT, [i, me])
        } else {
            pieces.next().unwrap().iter().zip(draw(DEAL, [i, me])).map(|(&a, b)| a - b).collect()
        }
    };
    mixed(&group.points(&dealers), &Vec::from_iter(dealers.iter().enumerate().map(row)), width, count)
}

/// The same in both fields, from field n of the reply. A party that receives nothing has no points.
pub(crate) fn as_specified(ch: &Channel, deal: Deal, landed: &Landed, n: usize) -> (Vec<Fp>, Vec<Fq>) {
    let (group, form) = (&ch.group, &landed.fields[n].entry[0]);
    if !has(
        &if !deal.kept {
            group.dealers()
        } else if group.new > 0 {
            group.news()
        } else {
            group.olds()
        },
        ch.me,
    ) {
        return (Vec::new(), Vec::new());
    }
    let pieces =
        landed.private.at(n).chunks(form[0].len() + form[1].len()).map(|x| x.split_at(form[0].len()));
    let (p, q): (Vec<_>, Vec<_>) = pieces.map(|(p, q)| (read_values(p), read_values(q))).unzip();
    (
        points_as_specified(ch, deal.kept, deal.counts[0], &p),
        points_as_specified(ch, deal.kept, deal.counts[1], &q),
    )
}

/// Column r of each whole row of width values.
pub(crate) fn columns<F: Scalar>(values: &[F], width: usize, rows: usize) -> Vec<Vec<F>> {
    (0..width).map(|r| (0..rows).map(|g| values[width * g + r]).collect()).collect()
}

/// The first places, the last places, and places spread over the list.
pub(crate) fn sets(places: &[usize], f: usize) -> [Vec<usize>; 3] {
    let n = places.len();
    [places[..f].to_vec(), places[n - f..].to_vec(), (0..f).map(|i| places[(1 + i * n / f) % n]).collect()]
}

/// One deal in one field: the sent rows, each dealer's point at each receiver, and the outputs at 0, by column.
struct Dealt<F> {
    all: Vec<Channel>,
    kept: bool,
    sent: Vec<Vec<F>>,
    points: Vec<Vec<Vec<F>>>,
    outputs: Vec<Vec<F>>,
}

fn dealt<F: Scalar>(group: &Group, kept: bool, samples: usize) -> Dealt<F> {
    let (count, q) = ((samples + 1) * group.dealers().len(), F::MODULUS != Fp::MODULUS);
    let (deal, all) = (Deal { kept, counts: if q { [0, count] } else { [count, 0] } }, channels(group));
    let (field, rows, to) = (deal.field(group), deal.dealings::<F>(group), deal.receivers(group));
    let made = Vec::from_iter(all.iter().map(|ch| deal.send(ch)));
    let cuts = Vec::from_iter(
        made.iter().enumerate().map(|(i, m)| Cut::message(std::slice::from_ref(&field), i, &m.1).unwrap()),
    );
    let out = reply(std::slice::from_ref(&field), group, &cuts, &[], &[]);
    let one = |both: &Both| -> Vec<F> {
        let values = both.0.iter().map(|x| x.value()).chain(both.1.iter().map(|x| x.value() as u64));
        values.map(F::reduce).collect()
    };
    let taken = |&j: &usize| {
        let landed = Landed::cut(vec![field.clone()], group, j, &out.to(j)).unwrap();
        one(&deal.take(&all[j], &made[j].0, &landed, 0))
    };
    let degree = if kept && group.new > 0 { group.new_f } else { group.f };
    let base = &to[..degree + 1];
    let at_zero = through(&group.points(base), &Vec::from_iter(base.iter().map(taken)), F::ZERO);
    let piece = |i: usize, k: usize| {
        let bytes = Vector::of::<F>(rows).len();
        read_values::<F>(&made[i].1[bytes * k..bytes * (k + 1)])[..samples].to_vec()
    };
    let point = |i: usize, j: usize| match field.to[i].iter().position(|&x| x == j) {
        Some(k) => {
            let pad = stream::<F>(&all[j], DEAL, kept, [i, j], samples);
            piece(i, k).into_iter().zip(pad).map(|(a, b)| a - b).collect()
        }
        None if i == j => one(&made[i].0)[..samples].to_vec(),
        None => stream(&all[j], POINT, kept, [i, j], samples),
    };
    let dealers = group.dealers();
    let sent = dealers.iter().flat_map(|&i| (0..field.to[i].len()).map(move |k| piece(i, k))).collect();
    let points = dealers.iter().map(|&i| to.iter().map(|&j| point(i, j)).collect()).collect();
    let outputs = columns(&at_zero, count.div_ceil(rows), samples);
    Dealt { all, kept, sent, points, outputs }
}

impl<F: Scalar> Dealt<F> {
    /// The outputs that stay open against all messages and all streams of these places, and the count of outputs.
    fn open(&self, corrupt: &[usize]) -> [usize; 2] {
        let count = self.outputs[0].len();
        let streams = [POINT, DEAL].map(|label| known(&self.all, corrupt, label, self.kept, count)).concat();
        [free(&[&streams[..], &self.sent].concat(), &self.outputs), self.outputs.len()]
    }
}

fn batch(t: usize, n: usize) -> Group {
    Task::batch(&shared(t, n, 0), &Vec::from_iter(1..=n as u8), 4, 0, 0).unwrap().group
}

fn resharing([t, n]: [usize; 2], [u, m]: [usize; 2]) -> Group {
    Task::reshare(&shared(t, n, 0), &Vec::from_iter(1..=t as u8), &shared(u, m, 1).committee).unwrap().group
}

/// Against each of three sets of f old and new_f new parties, and with one more of the receivers as a control.
fn stays_free<F: Scalar>(group: &Group, kept: bool) {
    let (f, size, to_new) = (group.f + group.new_f, group.size(), kept && group.new > 0);
    let deal = dealt::<F>(group, kept, 4 * (f + 1) * size + size * size + 16);
    let (old, new) = (sets(&group.olds(), group.f), sets(&group.news(), group.new_f));
    for (old, new) in old.iter().zip(&new) {
        let [open, all] = deal.open(&[&old[..], new].concat());
        assert_eq!(open, all, "{:?} with {old:?} and {new:?} corrupt", group.kind);
    }
    let more = if to_new { group.news()[..group.new_f + 1].to_vec() } else { span(0, group.f + 1) };
    assert_eq!(deal.open(&more)[0], 0);
}

#[test]
fn dealt_values_are_free_against_all_that_f_parties_see() {
    let groups =
        [batch(3, 3), batch(5, 6), batch(7, 10), resharing([3, 4], [5, 5]), resharing([7, 7], [3, 6])];
    for (group, kept) in groups.iter().flat_map(|group| [(group, false), (group, true)]) {
        stays_free::<Fp>(group, kept);
        stays_free::<Fq>(group, kept);
    }
}

/// The same in parts, which reach the largest sizes: each polynomial keeps its value at 0 from the corrupt points, the
/// values of the dealers are independent, and the mixing keeps the outputs from the values of f dealers.
fn stays_free_in_parts(group: &Group, kept: bool) {
    let (deal, to_new) = (dealt::<Fp>(group, kept, 2 * group.size() + 16), kept && group.new > 0);
    let (degree, to) =
        (if to_new { group.new_f } else { group.f }, Deal { kept, counts: [0; 2] }.receivers(group));
    let base = group.points(&to[..degree + 1]);
    let values = Vec::from_iter(deal.points.iter().map(|rows| through(&base, &rows[..degree + 1], Fp::ZERO)));
    assert_eq!(free(&[], &values), values.len());
    for (i, set) in sets(&span(0, to.len()), degree).iter().cycle().take(values.len()).enumerate() {
        let seen = Vec::from_iter(set.iter().map(|&j| deal.points[i][j].clone()));
        assert_eq!(free(&seen, &values[i..i + 1]), 1, "the polynomial of dealer {i}");
    }
    for set in sets(&span(0, values.len()), group.f) {
        let seen = Vec::from_iter(set.iter().map(|&i| values[i].clone()));
        assert_eq!(free(&seen, &deal.outputs), deal.outputs.len());
    }
}

#[test]
fn dealt_values_are_free_at_large_sizes() {
    let mut groups = vec![batch(17, 25), batch(35, 40), batch(67, 100), resharing([20, 25], [33, 40])];
    if std::env::var_os("FULL").is_some() {
        groups.extend([batch(128, 128), resharing([128, 128], [128, 128])]);
    }
    for (group, kept) in groups.iter().flat_map(|group| [(group, false), (group, true)]) {
        stays_free_in_parts(group, kept);
    }
}
