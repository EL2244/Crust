//! A batch of Varve keys on a log, and the search for the signs of its secret. A play that includes this file also
//! includes shared/memory.rs as memory, shared/varve.rs as shared and the driver of varve's tests as common.
#![allow(dead_code)]
use crate::common::Draft;
use crate::memory::within;
use crate::shared::{Committee, Posts, Ran};
use std::collections::BTreeMap;
use varve::deal::{Frame, ROWS, Sharing, coins};
use varve::ext::{self, CAPSULE};
use varve::field::{self, P, add, hankel, inverse, mul, sub, through};
use varve::session::phase_seed;
use varve::setup::{others, set_bytes};
use varve::source::Source;
use varve::{Setup, count, hash, log, open};
use varve_keys::ring::{self, VECTOR};
use varve_keys::secret::{DIGITS, SQUARES, inverse_roots, pack};
use varve_keys::{End, Key, Keys, Member, Step};

/// What the log holds after a batch.
pub struct Batch {
    pub keys: Keys,
    pub name: hash::Digest,
    pub active: Vec<u16>,
    pub posts: BTreeMap<u8, Posts>,
}

/// All members of the session run the first batch, each on its own heap, and erase.
pub fn batch(c: &Committee, s: &Setup, ran: &mut Ran) -> Batch {
    let active: Vec<u16> = c.all().into_iter().filter(|&j| ran.carries[j as usize - 1].is_some()).collect();
    let mut new = |&j: &u16| {
        let carry = ran.carries[j as usize - 1].take().unwrap();
        (j, within(j, || Member::new(s, j, &ran.table, carry).ok().unwrap()))
    };
    let mut members: Vec<_> = active.iter().map(&mut new).collect();
    let (mut posts, mut last) = (BTreeMap::new(), Posts::new());
    while members[0].1.posted().0 != Some(Step::Show) {
        let mut next = vec![Vec::new(); s.n];
        for (j, m) in &mut members {
            let incoming = log::deliver(&last, *j);
            next[*j as usize - 1] = within(*j, || m.round(s, c.of(*j), &incoming)).unwrap();
        }
        posts.insert(members[0].1.posted().0.unwrap() as u8, next.clone());
        last = next;
    }
    assert!(members.iter().all(|m| m.1.erased()));
    let Ok(End::Keys(keys, _)) = members[0].1.finish(s, &log::deliver(&last, active[0])) else {
        panic!("no key")
    };
    let name = varve_keys::hash::batch(&ran.table.root(), 1, &set_bytes(&others(s.n, &active)));
    Batch { keys, name, active, posts }
}

/// The batch seed that follows from the seed of a process.
pub fn batch_seed(s: &Setup, process: &Source, name: &hash::Digest) -> Source {
    let phase = phase_seed(process, process.owner(), &s.sid);
    Source::new(&phase.under(name).key(8, 0), process.owner(), name)
}

type Row = Vec<u16>;
type Points = BTreeMap<u16, Row>;

/// What the thief knows of a batch: the log, and points of both sharings of each dealer.
pub struct Thief<'a> {
    f: usize,
    /// The squares and the digits of all keyed views.
    squares: usize,
    digits: usize,
    /// The outputs of a place, in each sharing.
    rows: [usize; 2],
    batch: &'a Batch,
    pub frame: Frame,
    exposed: Vec<u16>,
    points: BTreeMap<u16, [Points; 2]>,
}

impl<'a> Thief<'a> {
    fn draft(&self, step: Step, j: u16) -> Draft {
        Draft::of(j, self.batch.name, &self.batch.posts[&(step as u8)][j as usize - 1])
    }

    /// It starts from the batch seeds of f exposed parties. The parts show how many outputs a place has.
    pub fn new(s: &Setup, batch: &'a Batch, seeds: &[Source]) -> Thief<'a> {
        let body =
            |&j: &u16| Draft::of(j, batch.name, &batch.posts[&(Step::Join as u8)][j as usize - 1]).body;
        let keys: Vec<_> = batch.active.iter().map(body).collect();
        let joins: Vec<u8> =
            batch.active.iter().zip(&keys).flat_map(|(&j, k)| [&[j as u8], &k[..]].concat()).collect();
        let (run, members) = (hash::run(&batch.name, &joins), batch.active.clone());
        let frame = Frame { run, n: s.n, members, keys, sharings: Vec::new() };
        let exposed = seeds.iter().map(Source::owner).collect();
        let (squares, digits, points) = (SQUARES * s.plan.count, DIGITS * s.plan.count, BTreeMap::new());
        let mut thief = Thief { f: s.f, squares, digits, rows: [0; 2], batch, frame, exposed, points };
        let received = |thief: &mut Thief, seed: &Source| {
            let (j, dk) = (seed.owner(), ext::kem_expanded(&count::kem_seed(seed)));
            batch.active.iter().filter(|&&d| d != j).all(|&d| {
                let part = thief.draft(Step::Deal, d).parts.swap_remove(j as usize - 1);
                thief.take(d, j, &[*ext::decapsulate(&dk, &part[..CAPSULE]).unwrap()])
            })
        };
        let fits = |more: &[usize; 2]| {
            thief.rows = more.map(|more| batch.active.len() - s.f + more);
            let uniform =
                Sharing { degree: s.f, len: (squares + digits).div_ceil(thief.rows[0]), zero: false };
            let zeros = Sharing { degree: 2 * s.f, len: squares.div_ceil(thief.rows[1]), zero: true };
            thief.frame.sharings = vec![uniform, zeros];
            seeds.iter().all(|seed| received(&mut thief, seed))
        };
        assert!([[0, 0], [0, 1], [1, 0], [1, 1]].iter().any(fits));
        for seed in seeds {
            thief.draws(seed);
        }
        for &e in &thief.exposed.clone() {
            let own = [0, 1].map(|kind| thief.at(e, kind, e).unwrap());
            thief
                .points
                .get_mut(&e)
                .unwrap()
                .iter_mut()
                .zip(own)
                .for_each(|(list, row)| drop(list.insert(e, row)));
        }
        thief
    }

    /// The coins with which a source would deal. It gives the number of parts that they open.
    pub fn draws(&mut self, seed: &Source) -> usize {
        let (d, bound) = (seed.owner(), seed.under(&self.frame.run));
        let key = |(&j, ek): (&u16, &Vec<u8>)| (j, *ext::encapsulate(ek, &coins(&bound, j)).unwrap().1);
        let keys: Vec<_> = self.frame.members.iter().zip(&self.frame.keys).map(key).collect();
        keys.into_iter().filter(|(j, key)| *j != d && self.take(d, *j, &[*key])).count()
    }

    /// Tries each candidate as the key of the part from dealer d to j. The public check on degrees shows the true one.
    pub fn take(&mut self, d: u16, j: u16, candidates: &[[u8; 32]]) -> bool {
        let (deal, frame) = (self.draft(Step::Deal, d), &self.frame);
        let digests: Vec<_> = deal.parts.iter().map(|part| log::part_digest(part)).collect();
        let sums = frame.sums(&deal.body).unwrap();
        let after: Vec<u16> =
            frame.members.iter().cycle().skip_while(|&&m| m != d).skip(1).take(2 * self.f).copied().collect();
        let (mut rest, mut found) = (&deal.parts[j as usize - 1][CAPSULE..], Vec::new());
        let mut left = candidates.to_vec();
        for (kind, sharing) in frame.sharings.iter().enumerate() {
            let (len, nodes) = (sharing.len, [&[0], &after[..sharing.degree]].concat());
            let rows = if kind == 0 {
                sums[..=self.f].to_vec()
            } else {
                [&[vec![0; ROWS]], &sums[self.f + 1..]].concat()
            };
            let (due, mut more) = (through(&nodes, &rows, ROWS, j), vec![0; len + ROWS]);
            if !nodes.contains(&j) {
                let bytes = field::packed_len(len + ROWS);
                let Some(values) = rest.get(..bytes).and_then(|x| field::unpack(x, len + ROWS)) else {
                    return false;
                };
                more = values;
                rest = &rest[bytes..];
            }
            let weights = hash::weigh(&frame.run, kind as u8, d as u8, &digests, len + ROWS - 1);
            let point = |key: &[u8; 32]| {
                let mut point = hash::stream(&frame.run, kind as u8, d as u8, j as u8, key, len + ROWS);
                field::add_assign(&mut point, &more);
                let mut sum = hankel::<ROWS>(&weights, &point[..len]);
                field::add_assign(&mut sum, &point[len..]);
                (sum[..] == due[..]).then(|| (*key, point[..len].to_vec()))
            };
            let Some((key, point)) = left.iter().find_map(point) else { return false };
            left = vec![key];
            found.push(point);
        }
        let lists = self.points.entry(d).or_default();
        lists.iter_mut().zip(found).for_each(|(list, point)| drop(list.insert(j, point)));
        true
    }

    /// The values at x of a sharing of dealer d, if the known points fix it.
    fn at(&self, d: u16, kind: usize, x: u16) -> Option<Vec<u16>> {
        let sharing = self.frame.sharings[kind];
        let zero = sharing.zero.then(|| (0, vec![0; sharing.len]));
        let known = zero.into_iter().chain(self.points[&d][kind].clone()).take(sharing.degree + 1);
        let (xs, rows): (Vec<_>, Vec<_>) = known.unzip();
        (xs.len() > sharing.degree).then(|| through(&xs, &rows, sharing.len, x))
    }

    /// A sum of the outputs of each place that reads no hidden dealer: its weights, and its value at x. If too many
    /// dealers are hidden, no such sum exists, and the thief guesses zero for some of them.
    fn relation(&self, kind: usize, x: u16) -> (Vec<u16>, Vec<u16>) {
        let hidden = |d: &&u16| self.at(**d, kind, 0).is_none();
        let mut weights = vec![1];
        for &u in self.frame.members.iter().filter(hidden).take(self.rows[kind] - 1) {
            weights = (0..=weights.len())
                .map(|l| sub(if l > 0 { weights[l - 1] } else { 0 }, mul(u, *weights.get(l).unwrap_or(&0))))
                .collect();
        }
        weights.resize(self.rows[kind], 0);
        let mut value = vec![0; self.frame.sharings[kind].len];
        for &d in &self.frame.members {
            let by = weights.iter().rev().fold(0, |sum, &w| add(mul(sum, d), w));
            let row = self.at(d, kind, x).unwrap_or_default();
            value.iter_mut().zip(row).for_each(|(v, y)| *v = add(*v, mul(by, y)));
        }
        (weights, value)
    }

    /// The list of which party h posted its points in the first round of the squares.
    fn shown(&self, h: u16) -> Vec<u16> {
        let (readers, width) = (&self.frame.members[..=self.f], open::columns(self.f, self.squares));
        let parts = self.draft(Step::Spread, h).parts;
        let rows: Vec<_> =
            readers.iter().map(|&k| field::unpack(&parts[k as usize - 1], width).unwrap()).collect();
        (1..=self.f as u32 + 1)
            .flat_map(|k| through(readers, &rows, width, (P - k) as u16))
            .take(self.squares)
            .collect()
    }

    /// The root in [1, 1664] of each public square, and 0 for the square 0.
    fn roots(&self) -> Vec<u16> {
        let at = &self.frame.members[..=2 * self.f];
        let squares = through(at, &at.iter().map(|&h| self.shown(h)).collect::<Vec<_>>(), self.squares, 0);
        let inverses = inverse_roots();
        squares.iter().map(|&x| mul(x, inverses[x as usize])).collect()
    }

    /// The signs by the one relation on the values of each place, with the places that have one solution, more, or none.
    pub fn by_values(&self) -> (Vec<Option<bool>>, [usize; 3]) {
        let (len, roots, (weights, value)) = (self.frame.sharings[0].len, self.roots(), self.relation(0, 0));
        let at = &self.frame.members[..=self.f];
        let body = |&h: &u16| field::unpack(&self.draft(Step::Digits, h).body, self.digits).unwrap();
        let digits = through(at, &at.iter().map(body).collect::<Vec<_>>(), self.digits, 0);
        let system = |p: usize| {
            let outputs = (0..weights.len()).map(|l| l * len + p);
            let (signs, rest): (Vec<_>, Vec<_>) = outputs.partition(|&o| o < self.squares);
            let mut row: Vec<_> = signs.iter().map(|&o| mul(weights[o / len], roots[o])).collect();
            let mut due = value[p];
            for o in rest {
                due = sub(due, mul(weights[o / len], *digits.get(o - self.squares)?));
            }
            row.push(due);
            Some((signs, vec![row]))
        };
        solve_all(self.squares, (0..len).filter_map(system))
    }

    /// The signs by the f relations on the zeros of each place. A guess of a sign fixes the polynomial of its value,
    /// and the slices then give the polynomial of its zero.
    pub fn by_zeros(&self) -> (Vec<Option<bool>>, [usize; 3]) {
        let (wide, len, roots) = (self.frame.sharings[0].len, self.frame.sharings[1].len, self.roots());
        let outputs = |&e: &u16| {
            let rows: Vec<_> = self.frame.members.iter().map(|d| self.points[d][0][&e].clone()).collect();
            let power =
                |l| self.frame.members.iter().map(|&d| (0..l).fold(1, |x, _| mul(x, d))).collect::<Vec<_>>();
            let sums = |l| field::combine(&power(l), &rows, &field::first(rows.len()), 0, wide);
            (0..self.rows[0]).flat_map(sums).collect::<Vec<_>>()
        };
        let nodes = [&[0], &self.exposed[..]].concat();
        let held: Vec<_> = self.exposed.iter().map(outputs).collect();
        let honest = self.frame.members.iter().filter(|h| !self.exposed.contains(h)).take(self.f);
        let at = |&h: &u16| {
            let w = field::weights(&nodes, h);
            let base = field::combine(&w[1..], &held, &field::first(self.f), 0, self.squares);
            (w[0], base, self.shown(h), self.relation(1, h))
        };
        let seen: Vec<_> = honest.map(at).collect();
        let system = |p: usize| {
            let signs: Vec<_> = (0..self.rows[1]).map(|l| l * len + p).collect();
            let row = |(ell, base, shown, (weights, value)): &(u16, Row, Row, (Row, Row))| {
                let (mut row, mut due) = (Vec::new(), sub(0, value[p]));
                for &o in &signs {
                    let (w, r) = (weights[o / len], mul(roots[o], *ell));
                    row.push(mul(w, mul(2, mul(r, base[o]))));
                    due = add(due, mul(w, sub(shown[o], add(mul(base[o], base[o]), mul(r, r)))));
                }
                row.push(due);
                row
            };
            signs.iter().all(|&o| o < self.squares).then(|| (signs.clone(), seen.iter().map(row).collect()))
        };
        solve_all(self.squares, (0..len).filter_map(system))
    }

    /// The packed secret of the keyed view of this rank. The public key gives the coefficients that the signs leave open.
    pub fn secret(&self, rank: usize, key: &Key, signs: &[Option<bool>]) -> Option<Vec<u16>> {
        let roots = self.roots();
        let used: Vec<_> =
            (rank * SQUARES..).filter(|&o| roots[o] != 0).take(8 * VECTOR).map(|o| signs[o]).collect();
        let half =
            |four: &[Option<bool>]| four.iter().try_fold(P as u16 - 2, |sum, x| Some(add(sum, (*x)? as u16)));
        let both: Vec<_> = used.chunks(4).map(half).collect();
        let times = |v: &[u16]| {
            let mut v = v.to_vec();
            ring::ntt(&mut v);
            let mut out = ring::matrix_times(&key.ek[CAPSULE - 32..], &v);
            ring::inverse_ntt(&mut out);
            out
        };
        let mut due = field::unpack(&key.ek[..CAPSULE - 32], VECTOR)?;
        ring::inverse_ntt(&mut due);
        let mut s: Vec<_> = both[..VECTOR].iter().map(|x| x.unwrap_or(0)).collect();
        field::sub_assign(&mut due, &times(&s));
        let open: Vec<_> = (0..VECTOR).filter(|&i| both[i].is_none()).collect();
        let unit = |&i: &usize| times(&(0..VECTOR).map(|k| (k == i) as u16).collect::<Vec<_>>());
        let known: Vec<_> = (0..VECTOR).filter_map(|r| Some((r, both[VECTOR + r]?))).collect();
        if known.len() < open.len() {
            return None;
        }
        let columns: Vec<_> = open.iter().map(unit).collect();
        let row = |&(r, e): &(usize, u16)| columns.iter().map(|c| c[r]).chain([sub(due[r], e)]).collect();
        let mut rows: Vec<Vec<u16>> = known.iter().take(open.len() + 8).map(row).collect();
        let pivots = echelon(&mut rows);
        pivots.iter().zip(&rows).for_each(|(&k, row)| s[open[k]] = row[open.len()]);
        Some(pack(&s))
    }
}

/// Brings rows (coefficients, then the value) to reduced echelon form, and gives the column of each pivot.
fn echelon(rows: &mut [Vec<u16>]) -> Vec<usize> {
    let mut pivots = Vec::new();
    for c in 0..rows.first().map_or(0, |row| row.len() - 1) {
        let r = pivots.len();
        let Some(at) = (r..rows.len()).find(|&k| rows[k][c] != 0) else { continue };
        rows.swap(r, at);
        let by = inverse(rows[r][c]);
        let pivot: Vec<u16> = rows[r].iter().map(|&x| mul(x, by)).collect();
        for row in rows.iter_mut() {
            let by = row[c];
            row.iter_mut().zip(&pivot).for_each(|(x, &p)| *x = sub(*x, mul(by, p)));
        }
        rows[r] = pivot;
        pivots.push(c);
    }
    pivots
}

/// All vectors of signs that meet the rows, as masks of the places that hold plus one.
fn solutions(mut rows: Vec<Vec<u16>>) -> Vec<u64> {
    let width = rows[0].len() - 1;
    let pivots = echelon(&mut rows);
    let free: Vec<_> = (0..width).filter(|c| !pivots.contains(c)).collect();
    if rows[pivots.len()..].iter().any(|row| row[width] != 0) {
        return Vec::new();
    }
    let mut values: Vec<_> =
        rows.iter().map(|row| free.iter().fold(row[width], |v, &c| add(v, row[c]))).collect();
    let (mut mask, mut out) = (0u64, Vec::new());
    for step in 1..=1u64 << free.len() {
        if values[..pivots.len()].iter().all(|&v| v == 1 || v == P as u16 - 1) {
            out.push(pivots.iter().zip(&values).fold(mask, |m, (&c, &v)| m | ((v == 1) as u64) << c));
        }
        let Some(&c) = free.get(step.trailing_zeros() as usize) else { break };
        mask ^= 1 << c;
        for (v, row) in values.iter_mut().zip(&rows) {
            let twice = add(row[c], row[c]);
            *v = if mask >> c & 1 == 1 { sub(*v, twice) } else { add(*v, twice) };
        }
    }
    out
}

/// The signs on which all solutions of their system agree. A value with square 0 has no sign and is left out.
fn solve_all(
    squares: usize,
    systems: impl Iterator<Item = (Vec<usize>, Vec<Vec<u16>>)>,
) -> (Vec<Option<bool>>, [usize; 3]) {
    let (mut signs, mut counts) = (vec![None; squares], [0; 3]);
    for (outputs, rows) in systems {
        let live: Vec<_> = (0..outputs.len()).filter(|&k| rows.iter().any(|row| row[k] != 0)).collect();
        let cut = |row: &Vec<u16>| live.iter().map(|&k| row[k]).chain([row[outputs.len()]]).collect();
        let found = solutions(rows.iter().map(cut).collect());
        counts[[2, 0, 1][found.len().min(2)]] += 1;
        for (bit, &k) in live.iter().enumerate() {
            let plus = found.iter().filter(|&&m| m >> bit & 1 == 1).count();
            signs[outputs[k]] = (!found.is_empty() && plus % found.len() == 0).then_some(plus > 0);
        }
    }
    (signs, counts)
}
