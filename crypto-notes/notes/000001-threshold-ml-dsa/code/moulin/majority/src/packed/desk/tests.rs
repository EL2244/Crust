//! The test of deal::tests on the deal of a packed batch, with the coordinator's sums and the covers.
use super::super::{dealing, take};
use super::*;
use crate::channel::Channel;
use crate::deal::tests::{channels, columns, free, known, sets, shared, through};
use crate::group::{has, span};
use crate::rounding::{Audit, Dithers};
use crate::suite::{DEAL, POINT};
use crate::wire::{Landed, reply};

type Columns<F> = Vec<Vec<F>>;

/// One deal with so many dealings of each kind. Plain values, kept values mod P and mod q, and covers go by place.
struct Dealt {
    l: Layout,
    all: Vec<Channel>,
    told: [Columns<Fp>; 3],
    told_q: Columns<Fq>,
    points: [Columns<Fp>; 3],
    points_q: Columns<Fq>,
}

fn dealt(task: &Task, count: usize) -> Dealt {
    let (group, l) = (&task.group, Layout::of(task));
    let (mixing, values) = (l.c * per(count, l.c), l.width * count);
    let counts = [l.width * mixing, l.k * values, values];
    let l = Layout { b: 0, groups: 0, roots: values, mixing, tied: count, counts, ..l };
    let (all, field, mut ch) = (channels(group), l.field(group, 2), Channel::follower(group.clone()));
    ch.expect(vec![field.clone()]);
    let (seeds, dithers, audit) = (Vec::new().into(), Dithers::new(task, [0; 64]), Audit::default());
    let e = Early { ch, task: task.clone(), params: task.params, seeds, dithers, audit };
    let made = Vec::from_iter(all.iter().map(|ch| dealing::send(ch, &l)));
    let cuts =
        Vec::from_iter(made.iter().enumerate().map(|(i, m)| Cut::message(e.ch.fields(), i, &m.0).unwrap()));
    let given = Desk { layout: Some(Box::new(l)), covers: Vec::new(), nonces: Vec::new() }
        .give(&e, 2, &cuts)
        .unwrap()
        .1;
    let out = reply(e.ch.fields(), group, &cuts, &[], &given);
    let (mut points, mut points_q) = (<[Columns<Fp>; 3]>::default(), Vec::new());
    for (j, (_, mut plain, covers, (mut kept, mut kept_q))) in made.into_iter().enumerate() {
        let landed = Landed::cut(vec![field.clone()], group, j, &out.to(j)).unwrap();
        take(&all[j], &l, &landed, 2, 0, &mut plain);
        take(&all[j], &l, &landed, 2, 1, &mut kept);
        take(&all[j], &l, &landed, 2, 2, &mut kept_q);
        (0..3).for_each(|v| points[v].push([&plain, &kept, &covers][v].to_vec()));
        points_q.push(kept_q.to_vec());
    }
    let (told, told_q) = ([0, 1, 3].map(|v| told(&field.entry, v, &cuts)), told(&field.entry, 2, &cuts));
    Dealt { l, all, told, told_q, points, points_q }
}

/// The entries of each column at these places.
fn picked<F: Scalar>(all: Columns<F>, rows: &[usize]) -> Columns<F> {
    all.into_iter().map(|column| rows.iter().map(|&g| column[g]).collect()).collect()
}

impl Dealt {
    fn group(&self) -> &Group {
        &self.all[0].group
    }

    /// What the coordinator and these places see of these dealings of vector v, which are of one class, and the values.
    fn vector<F: Scalar>(
        &self,
        v: usize,
        [told, points]: [&Columns<F>; 2],
        corrupt: &[usize],
        rows: &[usize],
    ) -> [Columns<F>; 2] {
        let (l, group) = (&self.l, self.group());
        let ((side, open), count) = (l.side(group, v), per(l.counts[v], l.width));
        let mut view = picked(known(&self.all, corrupt, POINT, v > 0, count), rows);
        for (i, told) in told.iter().enumerate() {
            let (mut table, mut next) = (vec![vec![F::ZERO; count]; side.len()], told.iter());
            for n in (0..side.len() * count)
                .filter(|n| tells(position(&side, i), n / count, n % count, side.len(), open))
            {
                table[n / count][n % count] = *next.next().unwrap();
            }
            view.extend(picked(table, rows).into_iter().filter(|column| column[0] != F::ZERO));
        }
        let (base, at) = if v == 0 { (l.d + 1, slots(0, l.k)) } else { (group.f + 1, vec![F::ZERO]) };
        let values = |&x: &F| columns(&through(&group.old[..base], &points[..base], x), l.width, count);
        [view, picked(at.iter().flat_map(values).collect(), rows)]
    }

    fn mod_p(&self, v: usize, corrupt: &[usize], rows: &[usize]) -> [Columns<Fp>; 2] {
        self.vector(v, [&self.told[v], &self.points[v]], corrupt, rows)
    }

    /// What they see of these dealings of covers, and the points of the other parties.
    fn covers(&self, corrupt: &[usize], rows: &[usize]) -> [Columns<Fp>; 2] {
        let (l, count) = (&self.l, self.l.coverings());
        let told = self.told[2].iter().flat_map(|told| columns(told, l.k - 1, count));
        let view = known(&self.all, corrupt, DEAL, false, count).into_iter().chain(told).collect();
        let honest = self.group().olds().into_iter().filter(|&j| !has(corrupt, j));
        let points = honest.flat_map(|j| columns(&self.points[2][j], l.width, count)).collect();
        [picked(view, rows), picked(points, rows)]
    }

    /// The open dimensions for each output of one class: of plain values, kept values in both fields, covers with the
    /// tie 0, covers of mixed values with their masks, the kept values under a tied cover, and these with the cover.
    fn open(&self, corrupt: &[usize], class: usize) -> [f64; 7] {
        let (l, m, w) = (&self.l, self.group().size(), self.group().holders.len());
        let rows = |period: usize| Vec::from_iter((0..l.tied).filter(|g| g % period == class % period));
        let past = |first: usize, rows: &[usize]| Vec::from_iter(rows.iter().map(|g| first + g));
        let ([plain, slots], [kept, values]) =
            (self.mod_p(0, corrupt, &rows(m)), self.mod_p(1, corrupt, &rows(w)));
        let [kept_q, values_q] = self.vector(2, [&self.told_q, &self.points_q], corrupt, &rows(w));
        let [zero, points] = self.covers(corrupt, &past(l.mixing + l.tied, &rows(m)));
        let [mixing, mixed] = self.covers(corrupt, &rows(m));
        let [mut tied, cover] = self.covers(corrupt, &past(l.mixing, &rows(w)));
        let mut ties = Vec::new();
        for s in 0..l.k {
            let [view, values] = self.mod_p(1, corrupt, &Vec::from_iter(rows(w).iter().map(|g| l.k * g + s)));
            tied.extend(view);
            ties.extend(values);
        }
        let with_masks = free(&[&plain[..], &mixing].concat(), &[&slots[..], &mixed].concat());
        let with_cover = free(&tied, &[&ties[..], &cover].concat());
        let alone =
            [free(&plain, &slots), free(&kept, &values), free(&kept_q, &values_q), free(&zero, &points)];
        let [a, b, c, d] = alone;
        [a, b, c, d, with_masks, free(&tied, &ties), with_cover].map(|x| x as f64 / l.width as f64)
    }
}

fn stays_free(t: usize, m: usize, [k, w]: [usize; 2], classes: usize) {
    let task = Task::batch(&shared(t, m, 0), &Vec::from_iter(1..=m as u8), 4, k, w).unwrap();
    let f = task.group.f;
    let most = (k + 1) * (2 * (f + 1) * m + m * w) + 2 * m * m + m * k + 16;
    let deal = dealt(&task, m * most);
    let due = [k, 1, 1, m - f - k, k + m - f, k, m - f].map(|x| x as f64);
    for (class, set) in sets(&span(0, m), f).iter().cycle().take(classes).enumerate() {
        assert_eq!(deal.open(set, class), due, "{t} of {m}, class {class}, with {set:?} corrupt");
    }
    let more = deal.open(&span(0, f + 1), 0);
    assert!((0..7).all(|n| more[n] < due[n]), "{more:?}");
}

#[test]
fn packed_values_and_covers_are_free_against_all_that_f_parties_see() {
    stays_free(3, 7, [3, 4], 7);
    stays_free(5, 7, [2, 5], 7);
}

#[test]
fn packed_values_and_covers_are_free_among_many_parties() {
    stays_free(3, 18, [2, 3], 1);
    if std::env::var_os("FULL").is_some() {
        stays_free(7, 10, [2, 7], 10);
        stays_free(17, 25, [5, 17], 1);
    }
}
