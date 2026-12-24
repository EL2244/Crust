//! The tests of prepare::tests on a packed batch, where masks move slot by slot.
use std::collections::BTreeMap;

use moulin_core::dist::BLOCK;
use moulin_core::field::weigh;
use moulin_core::shamir::{lagrange, numbers};

use super::layout::{slots, sylvester};
use super::*;
use crate::coins::COIN_BITS;
use crate::deal::tests::{mixed, stream};
use crate::fold;
use crate::prepare::Program;
use crate::prepare::tests::*;
use crate::suite::{DEAL, DQ, POINT};

struct Watched(Packed);

/// The first of the check's own kept values, and whether a kept value is in its pair or the blind.
fn check(l: &Layout, attempts: usize) -> (usize, impl Fn(usize) -> bool) {
    let (own, l) = (l.rest(true) + COORDINATES + N * attempts, *l);
    let pair = own + D * (2 * l.pieces[0] + 2);
    (own, move |n| n >= pair && n < pair + 2 * D || n >= l.counts[1] - D)
}

/// The value at x of the polynomial that vanishes at all slots.
fn vanishing(k: usize, x: u8) -> Fp {
    slots(0, k).into_iter().fold(Fp::ONE, |product, s| product * (Fp::from_i64(x.into()) - s))
}

/// A party's points of vector v before the coordinator's sums, formed from the streams as the specification says, and
/// the values of its own polynomials at further points.
fn vector<F: Scalar>(ch: &Channel, l: &Layout, v: usize, at: &[F]) -> (Vec<F>, Vec<F>) {
    let (group, width) = (&ch.group, ch.group.size() - ch.group.f);
    let (side, degree) =
        if v == 0 { (group.olds(), group.f + l.k - 1) } else { (group.holders.clone(), group.f) };
    let (m, me, count) = (side.len(), ch.me.min(side.len()), l.counts[v].div_ceil(width));
    let draw = |i, j| if i == j { Vec::new() } else { stream::<F>(ch, POINT, v > 0, [i, j], count) };
    let (sent, mut own, mut more) =
        (Vec::from_iter(side.iter().map(|&j| draw(ch.me, j))), Vec::new(), Vec::new());
    // In a dealing of class g the last degree + 1 places from g on fix the polynomial. Place g stands in for the dealer.
    let fixing = |g: usize| {
        let last = (m - degree - 1..m).map(|rank| (g + rank) % m);
        let nodes = Vec::from_iter(last.map(|j| if j == me { g } else { j }));
        let points = numbers::<F>(&group.points(&nodes));
        let each =
            at.iter().copied().chain([F::small(group.point(ch.me).into())]).map(|x| lagrange(&points, x));
        (nodes, Vec::from_iter(each))
    };
    let classes = Vec::from_iter((0..m).map(fixing));
    for g in 0..count {
        let (nodes, weights) = &classes[g % m];
        let value = |w: &Vec<F>| nodes.iter().zip(w).fold(F::ZERO, |x, (&j, &w)| x + w * sent[j][g]);
        more.extend(weights[..at.len()].iter().map(value));
        own.push(value(&weights[at.len()]));
    }
    let rows = group.olds().into_iter().map(|i| if i == ch.me { own.clone() } else { draw(i, ch.me) });
    (if me < m { mixed(&group.old, &Vec::from_iter(rows), width, l.counts[v]) } else { Vec::new() }, more)
}

/// The same for plain values, kept values and covers. A dealer's own point of a cover puts the tie into slot 0.
fn as_specified(ch: &Channel, l: &Layout) -> [Vec<Fp>; 3] {
    let ((plain, at_slots), (kept, at_zero)) =
        (vector(ch, l, 0, &slots(0, l.k)), vector(ch, l, 1, &[Fp::ZERO]));
    let (old, count, over) = (&ch.group.old, l.coverings(), Fp::from_i64(N as i64).inv());
    let mut ties = vec![Fp::ZERO; count];
    for u in 0..l.mixing / l.c {
        let mut unit = Vec::from_iter((0..l.c * l.k).map(|p| at_slots[l.k * (l.c * u + p % l.c) + p / l.c]));
        sylvester(&mut unit);
        (0..l.c).for_each(|p| ties[l.c * u + p] = over * unit[p]);
    }
    (0..l.tied).for_each(|g| ties[l.mixing + g] = at_zero[l.k * g]);
    let weights = lagrange(&numbers(old), Fp::ZERO);
    for j in (0..old.len()).filter(|&j| j != ch.me) {
        ties.iter_mut()
            .zip(stream(ch, DEAL, false, [ch.me, j], count))
            .for_each(|(x, y)| *x = *x - weights[j] * y);
    }
    let over_own = weights[ch.me].inv();
    let own = Vec::from_iter(ties.into_iter().map(|x| x * over_own));
    let row = |i| if i == ch.me { own.clone() } else { stream(ch, DEAL, false, [i, ch.me], count) };
    [plain, kept, mixed(old, &Vec::from_iter((0..old.len()).map(row)), l.width, l.width * count)]
}

/// Adds the coordinator's sums, which the places before the last degree + 1 take.
fn given<F: Scalar>(ch: &Channel, l: &Layout, landed: &Landed, v: usize, points: &mut [F]) {
    let (group, form) = (&ch.group, &landed.fields[0].given[ch.me]);
    let (m, degree) = if v == 0 { (group.size(), group.f + l.k - 1) } else { (group.holders.len(), group.f) };
    let sums = read_values::<F>(&landed.private.at(0)[len(&form[..v])..len(&form[..v + 1])]);
    let takes = |n: &usize| (ch.me + m - n / l.width % m) % m < m - degree - 1;
    (0..points.len()).filter(takes).zip(sums).for_each(|(n, x)| points[n] = points[n] + x);
}

impl Watched {
    /// Moves the masks under covers and the kept masks, after the audit.
    fn masks(&mut self, e: &Early, point: impl Fn(&dyn Fn(usize) -> Fp) -> Fp) {
        let (l, p) = (self.0.l, &mut self.0);
        // Output r of c dealings in a row is a unit: its covers hide what Sylvester's matrix turns into its masks.
        for (first, r) in (0..l.mixing).step_by(l.c).flat_map(|g| (0..l.width).map(move |r| (g, r))) {
            let at = |i: usize| l.width * (first + i) + r;
            let mut unit = Vec::from_iter((0..l.c * l.k).map(|v| moved(1, at(v % l.c), v / l.c)));
            sylvester(&mut unit);
            for i in 0..l.c {
                p.covers[at(i)] = p.covers[at(i)] + point(&|s| moved(1, at(i), s));
                p.work.plain[at(i)] = p.work.plain[at(i)] + point(&|s| unit[l.c * s + i]);
            }
        }
        // Output r of tied dealing g hides, in slot s, output r of kept dealing k g + s.
        for n in 0..l.width * l.tied {
            let at = l.width * l.mixing + n;
            p.covers[at] = p.covers[at] + point(&|s| moved(2, n, s));
            for s in 0..if p.holds() { l.k } else { 0 } {
                let at = l.width * (l.k * (n / l.width) + s) + n % l.width;
                p.kept[at] = p.kept[at] + moved(2, n, s);
            }
        }
        let (own, blind) = check(&l, e.task.attempts);
        for n in l.rest(true) + COORDINATES..if p.holds() { l.counts[1] } else { 0 } {
            if n < own || n >= own + 4 * D && !blind(n) {
                p.kept[n] = p.kept[n] + moved(3, n, 0);
            }
        }
    }

    /// Moves the pairs and the blinds of the check.
    fn blinds(&mut self, e: &Early, point: impl Fn(&dyn Fn(usize) -> Fp) -> Fp) {
        let (l, p) = (self.0.l, &mut self.0);
        for n in l.counts[0] - 3 * D..l.counts[0] {
            p.work.plain[n] = p.work.plain[n] + point(&|s| moved(0, n, s));
        }
        for n in (0..p.kept.len()).filter(|&n| check(&l, e.task.attempts).1(n)) {
            p.kept[n] = p.kept[n] + moved(3, n, 0);
        }
        for n in l.counts[2] - 2 * DQ..if p.holds() { l.counts[2] - DQ } else { 0 } {
            p.kept_q[n] = p.kept_q[n] + moved(3, n, 0);
        }
    }
}

impl Program for Watched {
    fn new(task: &Task) -> Self {
        Self(Packed::new(task))
    }

    fn step(&mut self, e: &Early, landed: &Landed) -> Result<Option<Message>, Abort> {
        let (round, l, me) = (e.ch.round, self.0.l, e.ch.me);
        if !e.ch.is_party() {
            return self.0.step(e, landed);
        }
        let (moves, plant, turned) = RUN.with_borrow(|run| (run.moves, run.plant, run.turned.clone()));
        let weights = lagrange(&slots(0, l.k), Fp::from_i64(e.ch.group.point(me).into()));
        let point = |x: &dyn Fn(usize) -> Fp| (0..l.k).fold(Fp::ZERO, |sum, s| sum + weights[s] * x(s));
        let p = &mut self.0;
        if round == 3 {
            let [mut plain, mut kept, covers] = as_specified(&e.ch, &l);
            let mut kept_q = vector::<Fq>(&e.ch, &l, 2, &[]).0;
            given(&e.ch, &l, landed, 0, &mut plain);
            given(&e.ch, &l, landed, 1, &mut kept);
            given(&e.ch, &l, landed, 2, &mut kept_q);
            note("plain", me, &plain);
            note("covers", me, &covers);
            note("kept", me, &kept);
            note("kept q", me, &kept_q);
            for n in 0..if moves == Moves::Blinds { p.covers.len() } else { 0 } {
                // Under plant 2, one cover moves as its neighbour does, as if it served twice.
                let twin = n - (plant == 2 && n == l.cover_of(&[], 8, l.start(8), 1)) as usize;
                p.covers[n] = p.covers[n] + moved::<Fp>(4, twin, 0) * vanishing(l.k, e.ch.group.point(me));
            }
        } else if round > 3 && round < 13 && moves == Moves::Nothing {
            still("plain", me, &p.work.plain);
            still("covers", me, &p.covers);
            still("kept", me, &p.kept);
            still("kept q", me, &p.kept_q);
        }
        if round == 4 {
            let plain = &mut p.work.plain;
            turned.iter().for_each(|&(n, s, a)| plain[n] = plain[n] - weights[s] * (a + a));
            for n in
                l.rest(false) + l.roots..if moves == Moves::Masks { l.rest(false) + l.start(11) } else { 0 }
            {
                plain[n] = plain[n] + point(&|s| moved(0, n, s));
            }
            note("plain", me, plain);
        } else if round == 5 && moves == Moves::Masks {
            self.masks(e, point);
        } else if round == 5 && moves == Moves::Blinds {
            self.blinds(e, point);
        }
        // A mask that serves twice, and a source that changes between two of its uses.
        let p = &mut self.0;
        match if round == 5 { plant } else { 0 } {
            1 => p.work.plain[p.work.next + 5] = p.work.plain[p.work.next + 9],
            3 => p.work.plain[l.rest(false) + 7] = -p.work.plain[l.rest(false) + 7],
            _ => (),
        }
        if round == 5 && plant == 1 {
            note("plain", me, &p.work.plain);
        }
        // The live candidates move while the audit is answered.
        let live = if round == 4 && moves == Moves::Blinds && p.holds() { &e.audit.live[..] } else { &[] };
        let shift = |p: &mut Packed, x| {
            for (&c, g) in live.iter().flat_map(|c| (0..COORDINATES).map(move |g| (c, g))) {
                let ([at, s], n) = (l.coordinate(c, g), COORDINATES * c + g);
                p.kept[l.tie_at(at, s)] = p.kept[l.tie_at(at, s)] + Fp::from_i64(x);
                p.kept_q[n] = p.kept_q[n] + Fq::from_i64(x);
            }
        };
        shift(p, 1);
        let message = self.0.step(e, landed)?;
        shift(&mut self.0, -1);
        if let Some(message) = message.as_ref().filter(|_| round == 4) {
            note_audit(e, message);
        } else if round == 12 {
            note::<Fp>("clear", 0, &landed.values(1, 0));
            for (i, made) in self.0.outputs.attempts.iter().enumerate() {
                let all = made.as_ref().map(|m| [&m.nonce[..], &m.coin, &m.correlation].concat());
                note(&format!("attempt {i}"), me, &all.unwrap_or_default());
            }
        }
        Ok(message)
    }

    fn outputs(self) -> Outputs {
        self.0.outputs()
    }
}

fn audit(t: usize, m: usize, shape: [usize; 2], plant: usize) -> Result<(), &'static str> {
    in_parts(t, m, shape, plant, true)
}

/// The same, where the runs in which values move may be left out.
fn in_parts(
    t: usize,
    m: usize,
    [attempts, k]: [usize; 2],
    plant: usize,
    all_runs: bool,
) -> Result<(), &'static str> {
    let (world, task) = keyed(t, m, attempts, k);
    let (l, at, old, f) = (Layout::of(&task), slots(0, k), &task.group.old, task.group.f);
    let packed = |log: &Log, name: &str, count| read(log, name, old, count, &at);
    let p = |log: &Log, name: &str| read(log, name, old, f + 1, &[Fp::ZERO]);
    let q = |log: &Log, name: &str| read(log, name, old, f + 1, &[Fq::ZERO]);
    // Slot s of polynomial i of a unit is value c s + i, and attempt k g + s takes slot s.
    let dealt = packed(&batch::<Watched>(&world, &task, Run::default(), 2).0, "plain", l.d + 1);
    let place = |i, j| k * (l.rest(false) + RUNS * l.b + COIN_BITS * (i / k) + j) + i % k;
    let turned = forced().map(|(i, j, due)| (place(i, j), due)).filter(|&(n, due)| bit(dealt[n]) != due);
    let turned = Vec::from_iter(turned.map(|(n, _)| (n / k, n % k, dealt[n])));
    let play = |moves, last| {
        batch::<Watched>(&world, &task, Run { moves, plant, turned: turned.clone(), ..Run::default() }, last)
    };
    let (base, ready) = play(Moves::Nothing, 20);
    let (plain, kept, kept_q) = (packed(&base, "plain", l.d + 1), p(&base, "kept"), q(&base, "kept q"));
    let covers = Vec::from_iter(base[&("covers".into(), m - 1)].iter().map(|&x| Fp::reduce(x)));
    ensure(plant > 0 || distinct(&[&plain[..], &kept, &covers].concat()), "a dealt value repeats")?;
    let unit = |g: usize| k * (l.c * (g / N) + g % N % l.c) + g % N / l.c;
    let sign = |b, e, g| bit(plain[k * (l.rest(false) + PALEY * l.c * (RUNS * b + e)) + unit(g)]);
    let shown = |i, c| Fp::reduce(base[&("clear".into(), 0)][k * (2 * (i / k) + c) + i % k]);
    let clear = program(attempts, sign, |i, j| bit(plain[place(i, j)]), shown)?;
    // Slot s of tied cover n hides output n mod width of kept dealing k floor(n / width) + s.
    let tie = |n: usize| kept[l.width * (k * (n / k / l.width) + n % k) + n / k % l.width];
    let (count, mask) = (COORDINATES * l.candidates, kept[l.rest(true)..][..COORDINATES].to_vec());
    let held = Kept {
        candidates: (0..count).map(|g| tie(unit(g))).collect(),
        candidates_q: kept_q[..count].to_vec(),
        mask,
    };
    const { assert!(BLOCK == PALEY * N) };
    signs(&world, &task, (&base, ready), &held, &clear)?;
    if !all_runs {
        return Ok(());
    }
    let masks = play(Moves::Masks, 17).0;
    // Each opened value moves by the number of a mask that no other value takes. Squares and bits do not move, and
    // audited candidates mask nothing.
    let counts = [l.counts[0], l.width * l.mixing, l.width * l.tied, l.counts[1], covers.len()];
    let each =
        |kind: usize| (0..counts[kind] * k).map(move |n| (moved::<Fp>(kind, n / k, n % k).value(), kind));
    let mut unused = BTreeMap::from_iter((0..5).flat_map(each));
    for n in base[&("audited".into(), 0)]
        .iter()
        .flat_map(|&c| 11 * l.c * k * c as usize..11 * l.c * k * (c as usize + 1))
    {
        unused.remove(&moved::<Fp>(2, n / k, n % k).value());
    }
    for x in [7, 13, 15]
        .map(|n| format!("{n} 0 0"))
        .iter()
        .flat_map(|n| less(&sum(&base, n), &sum::<Fp>(&masks, n)))
    {
        ensure(unused.remove(&x.value()) == Some(3), "a sum has no mask of its own")?;
    }
    for n in 3..12 {
        let name = format!("{n} {} 0", (n == 7) as usize);
        for (j, x) in less(&packed(&base, &name, m), &packed(&masks, &name, m)).into_iter().enumerate() {
            let (lead, bits) = (j < k * l.ahead(n), n == 11 && j < 2 * k * l.groups);
            let kind = if lead { n - 4 } else { 2 * (n == 11) as usize };
            let own = if n == 3 || bits { x == Fp::ZERO } else { unused.remove(&x.value()) == Some(kind) };
            ensure(own, "an opened value has no mask of its own")?;
        }
    }
    let blinds = turning(f, move |n| if n == 7 { 2 * f + 1 } else { m }, || play(Moves::Blinds, 17).0);
    // Each point moves with a cover that no other value takes.
    for n in 3..12 {
        let name = format!("{n} {} 0", (n == 7) as usize);
        let by = |j: usize| {
            let [a, b] = [&base, &blinds].map(|log| log[&(name.clone(), j)].iter().map(|&x| Fp::reduce(x)));
            Vec::from_iter(a.zip(b).map(|(a, b)| (a - b) * vanishing(k, old[j]).inv()))
        };
        let own = by(0).iter().all(|x| unused.remove(&x.value()) == Some(4));
        ensure(own && (1..m).all(|j| by(j) == by(0)), "an opened value has no cover of its own")?;
    }
    let moves = |i| p(&base, &format!("attempt {i}")) != p(&masks, &format!("attempt {i}"));
    ensure(!(0..attempts).any(moves), "an output moves with a mask")?;
    padded([&base, &blinds], "7 0 0", 7, 2 * f + 1)?;
    padded([&base, &blinds], "13 0 0", 13, m)?;
    audited([&base, &blinds], f)?;
    // The coins are values of their own, and the last lists move with their blinds, slot by slot.
    let ((own, blind), [plains, kepts, last]) = (check(&l, attempts), l.counts);
    let coins = ["12 0 0", "12 0 1", "14 0 0", "16 0 0"].map(|name| p(&base, name)).concat();
    ensure(
        coins == kept[own..own + 4 * D] && q(&base, "12 0 2") == kept_q[last - DQ..],
        "another coin opens",
    )?;
    let mut first = vec![K::ZERO; l.pieces[1] + 1];
    first[0] = K::ONE;
    let (r, weight) = (K::at(&coins, 0), fold::second_fold(K::at(&coins, 3), &first));
    let hides = |moves: &[Fp], pair: usize, xy: &[Fp], fit: &[Fp]| {
        let (rest, blind) = moves.split_at(moves.len() - D);
        let due = [(weight * K::at(&moves[pair..], 0)).0, (weight * K::at(&moves[pair..], 1)).0].concat();
        xy[..2 * D] == due && (K::at(blind, 0) + weigh(r, rest, &[])).0 == fit && weight != K::ZERO
    };
    let [xy, fit] =
        ["17 0 0", "17 0 1"].map(|n| less(&packed(&blinds, n, l.d + 1), &packed(&base, n, l.d + 1)));
    for s in 0..k {
        let slot = |all: &[Fp]| Vec::from_iter(all.iter().copied().skip(s).step_by(k));
        let moves = (0..plains).map(|n| if n >= plains - 3 * D { moved(0, n, s) } else { Fp::ZERO });
        ensure(
            hides(&Vec::from_iter(moves), plains - 3 * D, &slot(&xy), &slot(&fit)),
            "a blind hides nothing",
        )?;
    }
    let [xy, fit] = ["17 0 2", "17 0 3"].map(|n| less(&p(&blinds, n), &p(&base, n)));
    let moves = Vec::from_iter((0..kepts).map(|n| if blind(n) { moved(3, n, 0) } else { Fp::ZERO }));
    ensure(hides(&moves, own + D * (2 * l.pieces[0] + 2), &xy, &fit), "a blind hides nothing")?;
    let by_q = less(&q(&blinds, "17 0 4"), &q(&base, "17 0 4"));
    ensure((last - 2 * DQ..last - DQ).map(|n| moved::<Fq>(3, n, 0)).eq(by_q), "a blind hides nothing")
}

#[test]
fn each_value_has_one_role_from_the_deal_to_the_signatures() {
    assert_eq!(audit(3, 7, [8, 3], 0), Ok(()));
}

#[test]
fn each_value_has_one_role_at_higher_degrees() {
    assert_eq!(audit(5, 9, [4, 3], 0), Ok(()));
    if std::env::var_os("FULL").is_some() {
        for (t, m, shape) in [(7, 10, [32, 2]), (17, 25, [8, 5]), (67, 100, [4, 17])] {
            assert_eq!(audit(t, m, shape, 0), Ok(()), "{t} of {m}");
        }
    }
}

#[test]
fn each_value_has_one_role_under_the_sealed_layer() {
    assert_eq!(sealed(|| audit(3, 7, [8, 3], 0)), Ok(()));
}

#[test]
fn each_source_has_one_role_in_five_blocks() {
    assert_eq!(in_parts(3, 5, [20, 2], 0, false), Ok(()));
}

#[test]
fn the_audit_sees_planted_faults() {
    let due = [
        "an opened value has no mask of its own",
        "an opened value has no cover of its own",
        "a dealt value changes",
    ];
    let seen = |plant: usize| move || assert_eq!(audit(3, 7, [4, 3], plant), Err(due[plant - 1]));
    std::thread::scope(|scope| (1..4).for_each(|plant| drop(scope.spawn(seen(plant)))));
}
