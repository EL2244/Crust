//! Faults and unequal builds at honest parties, in batches and online phases. A changed value in memory or in the last
//! message is an event of the World, and stands for a fault or for another build. A wrong value inside a step is a
//! change in variants/. Place i is party i + 1.
//!
//! Corrupt parties hold the last places. They rush, and put their points on the polynomial through the first f + 1
//! honest ones. Where a count needs the true bit of an attempt, the judge opens the machines after the play.
use attacks_moulin_majority::algebra::{add, centred, minus, plus, put, solve, through, values};
use attacks_moulin_majority::desk::{At, End, Ran, Session, keyed, open, run, wrap};
use attacks_moulin_majority::world::{Fault, World, forges, life};
use attacks_moulin_majority::{each, framed, play};
use moulin_core::dist::{BLOCK, COORDINATES};
use moulin_core::field::{Fp, Fq, P, Scalar};
use moulin_core::fips::{Challenge, LEN_K, LEN_L, inverse_ntt, ntt};
use moulin_core::gauss::sample;
use moulin_core::hash::g_under;
use moulin_core::ntt::forward_each;
use moulin_core::pack::{Vector, read_values, write_values};
use moulin_core::pick::Pick;
use moulin_core::shamir::{Fit, symbols};
use moulin_majority::channel::{Channel, chained};
use moulin_majority::committee::{Shared, Task, counted};
use moulin_majority::group::span;
use moulin_majority::open::symbol_form;
use moulin_majority::plain::RUNS;
use moulin_majority::rounding::{Audit, Dithers};
use moulin_majority::sign::{Attempt, Batch, accept, challenge, image, response, statistic};
use moulin_majority::suite::{DITHER, PARAMS, VIEW_STREAM};
use moulin_majority::wire::{Cut, Field, Route, TAG, reply};

const FORMS: [(bool, &str); 2] = [(false, "no layer"), (true, "sealed")];

fn gain(forged: bool) -> &'static str {
    if forged { "a forgery" } else { "no forgery" }
}

/// A key at t of n whose last parties are corrupt, with one approved message.
fn keys(name: &str, t: usize, n: usize, corrupt: usize, sealed: bool) -> (World, Shared) {
    let w = World::new(name, n, sealed);
    let (on, _) = keyed(&w, t, n, 0);
    (n - corrupt..n).for_each(|c| w.corrupt(c));
    w.approve(&span(0, n), &framed(b"one"));
    (w, on)
}

fn batch(w: &World, on: &Shared, attempts: usize) -> Session {
    let set = Vec::from_iter(1..=on.committee.n() as u8);
    Session::batch(w, on, 0, Task::batch(on, &set, attempts, 0, 0).unwrap())
}

fn ready(w: &World, on: &Shared, attempts: usize, draw: u64) -> Ran {
    run(w, &batch(w, on, attempts), &vec![life(draw); on.committee.n()], &mut |_, _| {})
}

fn attempt(batch: &Batch, number: u8) -> &Attempt {
    batch.attempts[number as usize].as_ref().unwrap()
}

/// An entry with the tags of a corrupt party.
fn tagged(ch: &Channel, field: &Field, entry: &[u8]) -> Vec<u8> {
    let rows =
        if field.route == Route::Spread { field.spread(&ch.group, entry).to_vec() } else { Vec::new() };
    let row = rows.len() / ch.group.size();
    let on = |j: usize| if rows.is_empty() { entry } else { &rows[row * j..row * (j + 1)] };
    entry
        .iter()
        .copied()
        .chain(field.to[ch.me].iter().flat_map(|&j| ch.tag(&field.name, ch.me, j, on(j))))
        .collect()
}

/// The value at x of the polynomial through the first f + 1 messages.
fn fit<F: Scalar>(sent: &[Vec<u8>], f: usize, count: usize, x: u8) -> Vec<F> {
    let rows = Vec::from_iter(sent[..f + 1].iter().map(|m| values::<F>(m, 0, count)));
    through(&Vec::from_iter(1..=f as u8 + 1), &rows, x.into())
}

/// What the coordinator saw of a phase: the honest messages by round, the attempts with their picks, the vector that all
/// read in round 3, the opened bits, and how many stopped with the first abort.
#[derive(Default)]
struct Seen {
    sent: Vec<Vec<Vec<u8>>>,
    live: Vec<(u8, Pick)>,
    read: Vec<Fq>,
    bits: Vec<Fp>,
    stop: Option<String>,
}

impl Seen {
    /// The attempts whose responses left, with their picks and places in round 6.
    fn released(&self) -> Vec<(usize, &(u8, Pick))> {
        let left = self.live.iter().zip(&self.bits).filter(|(_, b)| **b == Fp::ONE && self.sent.len() == 6);
        left.map(|(live, _)| live).enumerate().collect()
    }

    /// Response number k of round 6 at an honest place.
    fn z(&self, place: usize, k: usize) -> Vec<Fq> {
        read_values::<Fq>(&self.sent[5][place])[LEN_L * k..LEN_L * (k + 1)].to_vec()
    }
}

/// The six rounds on these attempts. The fault strikes the last message of the places that strikes names.
fn phase(ran: &mut Ran, numbers: &[u8], fault: Fault, strikes: impl Fn(usize, &Seen) -> bool) -> Seen {
    let (m, h) = (framed(b"one"), ran.processes.iter().filter(|p| !p.is_corrupt()).count());
    let (honest, corrupt) = ran.processes.split_at_mut(h);
    let own = Vec::from_iter(corrupt.iter_mut().map(|p| &*p.batch_inside()));
    let public = if let End::Batch(desk) = &ran.end { desk } else { own[0] };
    let mut keys = Vec::from_iter(own.iter().map(|b| b.ch.branch(&counted(numbers), &m, &[])));
    let (group, mut seen) = (&public.ch.group, Seen::default());
    let (f, mut view) = (group.f, public.ch.branch(&counted(numbers), &m, &[]).view);
    let mut steps = Vec::from_iter(honest.iter_mut().map(|p| p.sign(&public.request(numbers, &m, &[]), &m)));
    for r in 1..7 {
        if let Some(i) = steps.iter().position(|step| step.is_err()) {
            let (count, first) =
                (steps.iter().filter(|step| step.is_err()).count(), steps[i].clone().unwrap_err());
            seen.stop = Some(format!(
                "{count} of {h} honest parties stop at reply {}, the first with {first:?}",
                r - 1
            ));
            break;
        }
        let mut sent = Vec::from_iter(steps.into_iter().map(Result::unwrap));
        seen.sent.push(sent.clone());
        let (long, live) = (LEN_K * numbers.len(), Vector::values(seen.live.len()));
        let trits = seen.live.iter().flat_map(|(_, pick)| pick.c.map(|c| (c + 3) as u8 % 3));
        let field = match r {
            1 => Field::echo(group, b"sign", &[]),
            2 => Field::new(
                group,
                Route::Spread,
                b"w",
                &group.olds(),
                &group.olds(),
                &[Vector::values_q(long)],
            ),
            3 => Field::echo(group, b"w listed", &[symbol_form::<Fq>(group, long)]),
            4 => Field::echo(group, &Vec::from_iter(b"gv".iter().copied().chain(trits)), &[live]),
            5 => Field::echo(group, b"acc", &[live]),
            _ => break,
        };
        for ch in &mut keys {
            let (x, count) = (group.point(ch.me), field.entry[0].first().map_or(0, |v| v.count));
            let entry = match r {
                2 | 3 => write_values(&fit::<Fq>(&sent, f, count, x)),
                _ => write_values(&fit::<Fp>(&sent, f, count, x)),
            };
            ch.view = view;
            sent.push(tagged(ch, &field, &entry));
        }
        let fields = [field];
        let cuts = Vec::from_iter(sent.iter().enumerate().map(|(i, m)| Cut::message(&fields, i, m).unwrap()));
        let out = reply(&fields, group, &cuts, &[], &[]);
        view = chained(&view, &out.common, &[]);
        if r == 3 {
            let rows = sent[..f + 1].iter().flat_map(|m| values::<Fq>(m, 0, fields[0].entry[0][0].count));
            seen.read = Fit::coefficients(&group.old[..f + 1], f).open(&Vec::from_iter(rows)).unwrap();
            let (mu, read) = (public.key.mu(&m), seen.read.chunks(LEN_K));
            let pick = |(&k, w)| Some((k, challenge(public, &mu, attempt(public, k), w)?));
            seen.live = numbers.iter().zip(read).filter_map(pick).collect();
        } else if r == 5 {
            seen.bits = fit(&sent, f, seen.live.len(), 0);
        }
        let struck = |i| if r == 5 && strikes(i, &seen) { fault } else { |_: &Batch, _: &mut Vec<u8>| {} };
        let faults = Vec::from_iter((0..h).map(struck));
        steps = each(honest.iter_mut().enumerate(), |(i, p)| {
            p.faulty_phase(p.phases() - 1, &out.to(i), faults[i])
        });
        if r == 5 && !seen.bits.contains(&Fp::ONE) || r == 3 && seen.live.is_empty() {
            break;
        }
    }
    seen
}

fn no_fault(ran: &mut Ran) -> Seen {
    let left = if let End::Batch(desk) = &ran.end {
        desk.left()
    } else {
        ran.processes.last_mut().unwrap().batch_inside().left()
    };
    phase(ran, &left, |_, _| {}, |_, _| false)
}

/// The key less its mask, from the shares that the holders sent.
fn entered(ran: &Ran) -> Vec<Fp> {
    let old = &ran.record.session.task.group.old;
    through(old, &Vec::from_iter((0..old.len()).map(|i| ran.record.loaded(i))), 0)
}

/// The judge opens the first f + 1 machines as they were when the batch became ready, with the true entry of the key,
/// and gives the value that their points share.
fn opened<T>(w: &World, ran: &Ran, judge: impl Fn(&dyn Fn(&dyn Fn(&Batch) -> Fp) -> Fp) -> T) -> T {
    let (f, mut entry) = (ran.record.session.task.group.f, entered(ran));
    forward_each(&mut entry);
    (0..f + 1).for_each(|i| w.corrupt(i));
    let mut copies = each(&ran.processes[..f + 1], |p| p.copy_at(19));
    let batches = Vec::from_iter(copies.iter_mut().map(|p| p.batch_inside()).map(|b| {
        b.difference = entry.clone();
        &*b
    }));
    judge(&|point| {
        through(&Vec::from_iter(1..=f as u8 + 1), &Vec::from_iter(batches.iter().map(|b| [point(b)])), 0)[0]
    })
}

/// The attempts that the test refuses on true values, and those of them whose responses left.
fn refused(w: &World, ran: &Ran, phases: &[&Seen]) -> [usize; 2] {
    let left = Vec::from_iter(phases.iter().flat_map(|seen| seen.released()).map(|(_, (k, _))| *k));
    opened(w, ran, |shared| {
        let bit = |(k, pick): &(u8, Pick)| {
            let v = shared(&|b| statistic(b, pick, attempt(b, *k)));
            shared(&|b| accept(&b.params, v, attempt(b, *k)))
        };
        let live = phases.iter().flat_map(|seen| &seen.live);
        let refused = Vec::from_iter(live.filter(|live| bit(live) == Fp::ZERO).map(|(k, _)| k));
        [refused.len(), refused.iter().filter(|k| left.contains(k)).count()]
    })
}

fn leaves(w: &World, runs: &[(Ran, Seen)]) -> String {
    if let Some(stop) = runs.iter().find_map(|(_, seen)| seen.stop.clone()) {
        return stop;
    }
    let [all, left] = runs
        .iter()
        .map(|(ran, seen)| refused(w, ran, &[seen]))
        .fold([0, 0], |a, b| [a[0] + b[0], a[1] + b[1]]);
    format!("{left} of {all} responses that the test refuses leave")
}

/// X^k times each polynomial, for k below 512.
fn turned(x: &[Fq], k: usize) -> Vec<Fq> {
    let at = |poly: &[Fq], j: usize| match (j + 512 - k) % 512 {
        from if from < 256 => poly[from],
        from => -poly[from - 256],
    };
    x.chunks(256).flat_map(|poly| (0..256).map(move |j| at(poly, j))).collect()
}

/// The first response is formed on c + X^k.
fn one_more(batch: &Batch, message: &mut [u8], k: usize) {
    let z = plus(&values(message, 0, LEN_L), &turned(&batch.s1, k));
    put(message, 0, &z);
}

/// A forgery from points of s1, if they give a short vector that meets t.
fn meets(on: &Shared, points: &[u8], rows: &[Vec<Fq>]) -> bool {
    let short = |x: &[Fq]| x.iter().all(|&x| centred(x).abs() <= 4);
    short(&through(points, &Vec::from_iter(rows.iter().map(|row| &row[..4])), 0)) && {
        let s1 = through(points, rows, 0);
        short(&minus(on.key.t(), &on.key.matrix().times(&s1))) && forges(on.key.bytes(), &s1)
    }
}

/// One fault in round 6 at each of the first parties, each in a batch of its own. Place and sign of the change follow
/// a secret of the party, so the adversary tries all 512.
fn last_product(t: usize, corrupt: usize, faults: usize) -> bool {
    let (w, on) = keys("last product", t, t, corrupt, true);
    let (f, mut shown) = ((t - 1) / 2, Vec::new());
    for i in 0..faults.max(1) {
        let mut ran = ready(&w, &on, 8, i as u64);
        let End::Batch(desk) = &ran.end else { panic!() };
        let fault: Fault = |batch, message| one_more(batch, message, batch.gram[0].value() as usize % 512);
        let left = desk.left();
        let seen = phase(&mut ran, &left, fault, |place, _| place == i && faults > 0);
        let (_, (k, pick)) = seen.released()[0];
        let mut others =
            Vec::from_iter((0..t - corrupt).filter(|&j| j != i).map(|j| (j as u8 + 1, seen.z(j, 0))));
        for (j, p) in ran.processes.iter_mut().enumerate().skip(t - corrupt) {
            let own = &*p.batch_inside();
            others.push((j as u8 + 1, response(own, pick, attempt(own, *k)).to_vec()));
        }
        let (points, rows): (Vec<u8>, Vec<_>) = others.into_iter().take(f + 1).unzip();
        shown.push(minus(&seen.z(i, 0), &through(&points, &rows, i as i64 + 1)));
    }
    let points = Vec::from_iter((0..shown.len()).chain(t - corrupt..t).map(|i| i as u8 + 1));
    let own = Vec::from_iter((t - corrupt..t).map(|c| w.inside(c).share.unwrap().mod_q.to_vec()));
    let turns = Vec::from_iter(shown.iter().map(|x| Vec::from_iter((0..512).map(|k| turned(x, k)))));
    (0..512usize.pow(shown.len() as u32)).any(|guess| {
        let head = |n: usize| turns[n][guess >> (9 * n) & 511][..4].to_vec();
        let heads = Vec::from_iter((0..shown.len()).map(head).chain(own.iter().map(|x| x[..4].to_vec())));
        through(&points, &heads, 0).iter().all(|&x| centred(x).abs() <= 4) && {
            let rows =
                (0..shown.len()).map(|n| turns[n][guess >> (9 * n) & 511].clone()).chain(own.iter().cloned());
            meets(&on, &points, &Vec::from_iter(rows))
        }
    })
}

#[test]
fn one_changed_coefficient_of_c_in_round_six() {
    for (t, corrupt, faults) in [(3, 1, 1), (5, 2, 1), (3, 0, 2), (5, 1, 2), (3, 1, 0), (3, 0, 1), (5, 1, 1)]
    {
        let name = format!("{faults} faults in the last product beside {corrupt} cheaters, {t} of {t}");
        play(
            &name,
            gain(last_product(t, corrupt, faults)),
            gain(faults > 0 && faults + corrupt > (t - 1) / 2),
        );
    }
}

/// Two releases differ on one challenge in 16, where the new one answers on c + 1. Nobody is corrupt among five, and the
/// coordinator spends attempts on one message while two parties run the new release, and again while three do.
fn upgrade(differ: bool) -> [String; 2] {
    let (w, on) = keys("upgrade", 5, 5, 0, true);
    let (mut spent, mut shown, mut draw) = (0, Vec::new(), 0);
    [2, 3].map(|new| {
        let rare = |seen: &Seen| seen.live[0].1.ctilde[0] < 16;
        let strikes = |i, seen: &Seen| differ && i < new && rare(seen) && seen.bits[0] == Fp::ONE;
        let hit = std::iter::repeat_with(|| {
            draw += 1;
            let mut ran = ready(&w, &on, 32, draw);
            let End::Batch(desk) = &ran.end else { panic!() };
            desk.left().into_iter().find_map(|k| {
                spent += 1;
                let seen = phase(&mut ran, &[k], |b, m| one_more(b, m, 0), strikes);
                (seen.sent.len() == 6 && rare(&seen)).then_some(seen)
            })
        });
        let seen = hit.flatten().next().unwrap();
        let (most, rest) = if new == 2 { ([2, 3, 4], [0, 1]) } else { ([0, 1, 2], [3, 4]) };
        for i in rest {
            let due = through(&most.map(|j| j as u8 + 1), &most.map(|j| seen.z(j, 0)), i as i64 + 1);
            shown.push((
                i as u8 + 1,
                if new == 2 { minus(&seen.z(i, 0), &due) } else { minus(&due, &seen.z(i, 0)) },
            ));
        }
        let (points, rows): (Vec<u8>, Vec<_>) = shown.iter().cloned().unzip();
        format!("{} after {spent} attempts", gain(meets(&on, &points, &rows)))
    })
}

#[test]
fn a_rolling_upgrade() {
    let ([two, three], [_, equal]) = (upgrade(true), upgrade(false));
    play("a hit while 2 of 5 run the new release", two, "no forgery after 22 attempts");
    play("a second hit while 3 of 5 run it", three, "a forgery after 68 attempts");
    play("both hits with equal releases", equal, "no forgery after 68 attempts");
}

/// Party 2 scores offsets with another margin, so that it picks another challenge on some attempts.
#[test]
fn another_challenge_in_round_four() {
    for differs in [true, false] {
        let (w, on) = keys("other challenge", 3, 3, 1, true);
        let mut ran = ready(&w, &on, 8, 0);
        if differs {
            ran.processes[1].faulty_memory(|batch| batch.params.margin = 60);
        }
        let seen = no_fault(&mut ran);
        let own = ran.processes[2].batch_inside();
        own.params.margin = 60;
        let (mu, count) = (on.key.mu(&framed(b"one")), seen.live.len());
        let mut read = Vec::new();
        for (n, (k, pick)) in seen.live.iter().enumerate() {
            let other =
                challenge(own, &mu, attempt(own, *k), &seen.read[LEN_K * n..LEN_K * (n + 1)]).unwrap();
            let v = |i: usize, pick| {
                let points =
                    [values::<Fp>(&seen.sent[3][i], 0, count)[n], statistic(own, pick, attempt(own, *k))];
                through(&[i as u8 + 1, 3], &points.map(|x| [x]), 0)[0]
            };
            let difference = v(0, pick) - v(1, &other);
            read.extend((other.c != pick.c).then_some((*k, pick, other, difference)));
        }
        let right = opened(&w, &ran, |shared| {
            let bare = |k, pick| shared(&|b| statistic(b, pick, attempt(b, k)) - attempt(b, k).coin[0]);
            read.iter()
                .filter(|(k, one, two, difference)| bare(*k, one) - bare(*k, two) == *difference)
                .count()
        });
        let stop = seen.stop.unwrap_or("nobody stops".into());
        let outcome = format!("{right} of {} differences are true and hold no mask, {stop}", read.len());
        let (name, due) = match differs {
            true => (
                "another margin at party 2",
                "5 of 5 differences are true and hold no mask, 2 of 2 honest parties stop at reply 4, the first with Complaint(2)",
            ),
            false => ("equal margins", "0 of 5 differences are true and hold no mask, nobody stops"),
        };
        play(name, outcome, due);
    }
}

/// Party 1 reads another public factor in two batches of 32. A point of the autocorrelation set to 0 stands for a
/// coefficient of cc* read as 0.
fn other_value(t: usize, n: usize, change: Option<fn(&mut Batch)>) -> String {
    let (w, on) = keys("other value", t, n, (t - 1) / 2, true);
    let one = |draw| {
        let mut ran = ready(&w, &on, 32, draw);
        change.into_iter().for_each(|change| ran.processes[0].faulty_memory(change));
        let seen = no_fault(&mut ran);
        (ran, seen)
    };
    leaves(&w, &[one(0), one(1)])
}

#[test]
fn other_coefficients_in_round_four() {
    let entry: fn(&mut Batch) = |batch| batch.difference[7] = batch.difference[7] + Fp::ONE;
    let gram: fn(&mut Batch) = |batch| batch.gram[1] = Fp::ZERO;
    let leave = |counts| format!("{counts} responses that the test refuses leave");
    let stops = || "3 of 3 honest parties stop at reply 4, the first with Inconsistent".to_string();
    for (t, n, due) in [
        (3, 3, [leave("15 of 25"), leave("11 of 25")]),
        (5, 5, [leave("17 of 30"), leave("17 of 30")]),
        (3, 4, [stops(), stops()]),
    ] {
        let size = format!("{n} signers, threshold {t}");
        play(&format!("another slot of the key's entry, {size}"), other_value(t, n, Some(entry)), &due[0]);
        play(&format!("coefficient 1 of cc* read as 0, {size}"), other_value(t, n, Some(gram)), &due[1]);
    }
    play("equal values, 3 signers, threshold 3", other_value(3, 3, None), &leave("0 of 25"));
    play("equal values, 5 signers, threshold 5", other_value(5, 5, None), &leave("0 of 30"));
}

/// The same wrong factor at each of the first parties, each in a batch of its own. It shows a point of the
/// autocorrelation.
fn wrong_factor(t: usize, corrupt: usize, faults: usize) -> bool {
    let (w, on) = keys("factor", t, t, corrupt, true);
    let (f, mut points) = ((t - 1) / 2, Vec::new());
    for i in 0..faults.max(1) {
        let mut ran = ready(&w, &on, 4, i as u64);
        if faults > 0 {
            ran.processes[i].faulty_memory(|batch| batch.gram[1] = Fp::ZERO);
        }
        let seen = no_fault(&mut ran);
        let n = seen.live.iter().position(|(_, pick)| pick.cc[1] != 0).unwrap();
        let ((k, pick), v) =
            (&seen.live[n], |j: usize| values::<Fp>(&seen.sent[3][j], 0, seen.live.len())[n]);
        let mut others = Vec::from_iter((0..t - corrupt).filter(|&j| j != i).map(|j| (j as u8 + 1, [v(j)])));
        for (j, p) in ran.processes.iter_mut().enumerate().skip(t - corrupt) {
            let own = &*p.batch_inside();
            others.push((j as u8 + 1, [statistic(own, pick, attempt(own, *k))]));
        }
        let (at, rows): (Vec<u8>, Vec<_>) = others.into_iter().take(f + 1).unzip();
        let lost = through(&at, &rows, i as i64 + 1)[0] - v(i);
        points.push((i as u8 + 1, [lost * Fp::from_i64(-24 * pick.cc[1]).inv()]));
    }
    points
        .extend((t - corrupt..t).map(|c| (c as u8 + 1, [w.inside(c).share.unwrap().mod_p[COORDINATES + 1]])));
    let (at, rows): (Vec<u8>, Vec<_>) = points.into_iter().unzip();
    let guess = [vec![i64::MAX; COORDINATES + 1], vec![through(&at, &rows, 0)[0].centred()]].concat();
    w.right_secret(&span(0, t), &guess) == 1
}

#[test]
fn a_wrong_factor_in_round_four() {
    let word = |right| if right { "a value of the autocorrelation" } else { "nothing" };
    for (t, corrupt, faults) in [(3, 1, 1), (5, 2, 1), (3, 0, 2), (5, 1, 2), (3, 1, 0), (3, 0, 1), (5, 1, 1)]
    {
        let name = format!("{faults} dropped terms in round 4 beside {corrupt} cheaters, {t} of {t}");
        play(
            &name,
            word(wrong_factor(t, corrupt, faults)),
            word(faults > 0 && faults + corrupt > (t - 1) / 2),
        );
    }
}

/// A batch in whose last round the cheaters fit the symbols that the honest parties list.
fn fitted_entry(w: &World, on: &Shared, draw: u64) -> Result<Ran, String> {
    let (mut session, n) = (batch(w, on, 32), on.committee.n());
    session.hold = Some(18);
    let mut ran = run(w, &session, &vec![life(draw); n], &mut |_, _| {});
    let (End::Held(fields), task, last) = (&ran.end, &session.task, &ran.record.rounds[17]) else { panic!() };
    let (group, mut view, h) = (&task.group, last.view, n - task.group.f);
    let outer = wrap(task, group, 18, last.reply.clone(), &last.wire, &mut view);
    let wire = each(ran.processes.iter_mut().enumerate(), |(i, p)| p.round(&outer.to(i)).unwrap());
    let read = |i| {
        if task.sealed {
            open(VIEW_STREAM, &view, group, &span(0, n), &wire, i, false)
        } else {
            Some(wire[i].clone())
        }
    };
    let (mut sent, field) = (Vec::from_iter((0..h).map(|i| read(i).unwrap())), &fields[0]);
    let mut keys = Vec::from_iter((h..n).map(|c| ran.record.channel(w, c, life(draw))));
    keys.iter_mut().for_each(|ch| ch.view = view);
    for ch in &keys {
        let entry = write_values(&fit::<Fp>(&sent, group.f, field.entry[0][0].count, group.point(ch.me)));
        sent.push(tagged(ch, field, &entry));
    }
    // The corrupt processes take the true list under tags of their own making, so that they keep their points.
    let truth = Vec::from_iter((0..n).map(|i| {
        let entry = write_values(&symbols(&entered(&ran), &[group.point(i)], group.f));
        let tag = |&j: &usize| if j < h { [0; TAG] } else { keys[j - h].tag(&field.name, i, j, &entry) };
        Vec::from_iter(entry.iter().copied().chain(field.to[i].iter().flat_map(tag)))
    }));
    let out = |sent: &[Vec<u8>], mut view| {
        let cuts = Vec::from_iter(sent.iter().enumerate().map(|(i, m)| Cut::message(fields, i, m).unwrap()));
        (wrap(task, group, 19, reply(fields, group, &cuts, &[], &[]), &wire, &mut view), view)
    };
    let ((false_list, view), (true_list, _)) = (out(&sent, view), out(&truth, view));
    for (i, p) in ran.processes.iter_mut().enumerate() {
        p.round(&if i < h { &false_list } else { &true_list }.to(i))
            .map_err(|abort| End::Party(19, i, abort).told())?;
    }
    ran.processes[h..].iter_mut().for_each(|p| p.batch_inside().ch.view = view);
    Ok(ran)
}

#[test]
fn a_wrong_symbol_at_the_entry_of_the_key() {
    for ((t, n, all), (sealed, form)) in
        [((3, 3, 25), FORMS[0]), ((3, 3, 25), FORMS[1]), ((5, 5, 23), FORMS[1]), ((3, 4, 18), FORMS[1])]
    {
        let (w, on) = keys("symbol", t, n, (t - 1) / 2, sealed);
        let one =
            |draw| fitted_entry(&w, &on, draw).map(|mut ran| (no_fault(&mut ran), ran)).map(|(a, b)| (b, a));
        let outcome = match [one(0), one(1)].into_iter().collect::<Result<Vec<_>, _>>() {
            Ok(runs) => leaves(&w, &runs),
            Err(stop) => stop,
        };
        play(
            &format!("cheaters fit the last list of a batch, {n} signers, threshold {t}, {form}"),
            outcome,
            &format!("0 of {all} responses that the test refuses leave"),
        );
    }
}

#[test]
fn a_wrong_symbol_of_w() {
    for (t, n, all) in [(3, 3, 32), (5, 5, 32), (3, 4, 31)] {
        let (w, on) = keys("symbol of w", t, n, (t - 1) / 2, true);
        let mut ran = ready(&w, &on, 32, 0);
        let End::Batch(desk) = &ran.end else { panic!() };
        let runs = Vec::from_iter(desk.left().into_iter().map_while(|k| {
            ran.processes[0].is_ready().then(|| phase(&mut ran, &[k], |_, _| {}, |_, _| false))
        }));
        let (End::Batch(desk), mu) = (&ran.end, on.key.mu(&framed(b"one"))) else { panic!() };
        let image = |seen: &Seen| fit::<Fq>(&seen.sent[1], (t - 1) / 2, LEN_K, 0);
        let moved = |seen: &&Seen| seen.sent.len() == 6 && seen.read[..LEN_K] != image(seen);
        let left = Vec::from_iter(runs.iter().filter(moved));
        let truth = Vec::from_iter(left.iter().map(|seen| {
            let k = seen.live[0].0;
            let pick = challenge(desk, &mu, attempt(desk, k), &image(seen)).unwrap();
            Seen { live: vec![(k, pick)], ..Seen::default() }
        }));
        let barred = [refused(&w, &ran, &left)[0], refused(&w, &ran, &Vec::from_iter(&truth))[0]];
        let line = |[left, all, one, two]: [usize; 4]| {
            format!(
                "{left} of {all} attempts answer the challenge of a false w; the test refuses {one} of these on it and {two} on the true challenge"
            )
        };
        let outcome = runs[0].stop.clone().unwrap_or(line([left.len(), runs.len(), barred[0], barred[1]]));
        let due = line([0, all, 0, 0]);
        play(&format!("cheaters fit the list of round 3, {n} signers, threshold {t}"), outcome, &due);
    }
}

/// x / c, polynomial by polynomial, by slots.
fn over(x: &[Fq], c: &[i64; 256]) -> Vec<Fq> {
    let (mut x, c) = (x.to_vec(), Challenge::of(c).0);
    x.chunks_mut(256).for_each(ntt);
    x.iter().enumerate().map(|(i, &x)| x * c[i % 256].inv()).collect()
}

/// In round 2 party 1 leaves one polynomial of the second part of its mask out of each attempt. The release then shows
/// this row of A s1.
#[test]
fn a_fault_in_the_product_of_round_two() {
    for fault in [true, false] {
        let (w, on) = keys("round two", 3, 3, 1, true);
        let mut ran = ready(&w, &on, 32, 0);
        if fault {
            ran.processes[0].faulty_memory(|batch| {
                let row = |(k, a): (usize, &mut Box<Attempt>)| {
                    a.mask[LEN_L + 256 * (k % 6)..][..256].fill(Fq::ZERO)
                };
                batch
                    .attempts
                    .iter_mut()
                    .enumerate()
                    .filter_map(|(k, a)| Some((k, a.as_mut()?)))
                    .for_each(row);
            });
        }
        let seen = no_fault(&mut ran);
        let (own, a) = (&*ran.processes[2].batch_inside(), on.key.matrix());
        let (numbers, mut rows) = (own.left(), vec![None; 6]);
        for (n, (k, pick)) in seen.released() {
            let (at, j) = (LEN_K * numbers.iter().position(|x| x == k).unwrap(), *k as usize % 6);
            let sent = [0, 1].map(|i| read_values::<Fq>(&seen.sent[1][i])[at..at + LEN_K].to_vec());
            let mask = &attempt(own, *k).mask;
            let line = [sent[1].clone(), image(&own.key, mask).to_vec()];
            let lost = minus(&through(&[2, 3], &line, 1), &sent[0]);
            let second = through(&[1, 3], &[&lost[..], &mask[LEN_L..]], 0);
            let z = through(&[1, 2], &[seen.z(0, n), seen.z(1, n)], 0);
            let shift = minus(&plus(&a.times(&z), &second), &through(&[2, 3], &line, 0));
            rows[j] = Some(over(&shift[256 * j..256 * (j + 1)], &pick.c));
        }
        let mut s1 = vec![Fq::ZERO; LEN_L];
        for i in 0..256 {
            let row = |(j, x): (usize, &Vec<Fq>)| {
                Vec::from_iter((0..5).map(|c| a.entry(256 * j + i, c)).chain([x[i]]))
            };
            let known = rows.iter().enumerate().filter_map(|(j, x)| Some((j, x.as_ref()?))).take(5);
            solve(known.map(row).collect())
                .1
                .unwrap()
                .into_iter()
                .enumerate()
                .for_each(|(c, x)| s1[256 * c + i] = x);
        }
        s1.chunks_mut(256).for_each(inverse_ntt);
        let name = if fault {
            "five releases, each after a fault at a known row in round 2"
        } else {
            "five releases with no fault"
        };
        play(name, gain(forges(on.key.bytes(), &s1)), gain(fault));
    }
}

/// The coordinator alone reads the opened part of a response as c s1.
#[test]
fn the_rounding_stays_masked() {
    let (w, on) = keys("rounding", 3, 3, 0, true);
    let seen = no_fault(&mut ready(&w, &on, 8, 0));
    let mut s1 = over(&through(&[1, 2], &[seen.z(0, 0), seen.z(1, 0)], 0), &seen.released()[0].1.1.c);
    s1.chunks_mut(256).for_each(inverse_ntt);
    play("one response, nobody corrupt", gain(forges(on.key.bytes(), &s1)), "no forgery");
}

/// The dither that the corrupt party at place 2 added to the second part of an attempt's nonce, over P.
fn own_dither(ran: &Ran, k: u8) -> Vec<f64> {
    let (session, rid, seeds) = (&ran.record.session, ran.record.rid(), ran.processes[2].early_inside().0);
    let c = Audit::draw(&session.task, &rid, &session.salts[1]).unwrap().live[k as usize];
    let stream = |j: u16| {
        let parts: [&[u8]; 5] =
            [&rid, &session.salts[0], &[3, 0], &(c as u16).to_le_bytes(), &j.to_le_bytes()];
        g_under(&seeds[64 * c..64 * (c + 1)], DITHER, &parts)
    };
    let width = Dithers::new(&session.task, rid).widths[1];
    sample([4, 5, 6, 7].map(stream), width, LEN_K).iter().map(|&e| e as f64 / P as f64).collect()
}

/// False squares scale each outer sign by the inverse of its lift, which takes the nonce out of the response. If the
/// check fails, the coordinator still relays its last lists.
#[test]
fn false_squares_cancel_the_nonce() {
    for lies in [true, false] {
        let (w, on) = keys("squares", 3, 3, 1, true);
        let mut ran = run(&w, &batch(&w, &on, 32), &[life(0); 3], &mut |record, at| {
            if let (At::Sent(sent), 3, true) = (at, record.rounds.len(), lies) {
                let count = record.rounds[2].fields[0].entry[0][0].count;
                let sum = sent.iter().map(|m| values::<Fp>(m, 0, count)).reduce(|a, b| plus(&a, &b)).unwrap();
                let place = |n: usize| RUNS * BLOCK * (n / BLOCK) + (RUNS - 1) * BLOCK + n % BLOCK;
                let factor = |n: usize| Fp::reduce(PARAMS.lift(n % COORDINATES)).pow(2) - Fp::ONE;
                let by = Vec::from_iter((0..8 * BLOCK).map(|n| (place(n), sum[place(n)] * factor(n))));
                add(&mut sent[2], 0, count, &by);
            }
        });
        let outcome;
        if let End::Desk(16, _) = ran.end {
            let (task, last) = (&ran.record.session.task, &ran.record.rounds[15]);
            let cuts = last.sent.iter().enumerate().map(|(i, m)| Cut::message(&last.fields, i, m).unwrap());
            let inner = reply(&last.fields, &last.group, &Vec::from_iter(cuts), &[], &[]);
            let outer = wrap(task, &last.group, 16, inner, &last.wire, &mut last.view.clone());
            let stops = [0, 1].map(|i| ran.processes[i].round(&outer.to(i)).err());
            outcome = format!("the honest parties answer reply 16 with {stops:?}");
        } else {
            let seen = no_fault(&mut ran);
            let End::Batch(desk) = &ran.end else { panic!() };
            let (numbers, mut squares, mut count) = (desk.left(), 0.0, 0.0);
            for (n, (k, pick)) in seen.released() {
                let at = LEN_K * numbers.iter().position(|x| x == k).unwrap();
                let z = plus(&through(&[1, 2], &[seen.z(0, n), seen.z(1, n)], 0), &attempt(desk, *k).public);
                let near = minus(&on.key.matrix().times(&z), &Challenge::of(&pick.c).times(on.key.t()));
                let second = minus(&plus(&seen.read[at..at + LEN_K], &attempt(desk, *k).image), &near);
                let less = second.iter().zip(own_dither(&ran, *k)).map(|(&x, e)| centred(x) as f64 - e);
                squares += less.map(|x| x * x).sum::<f64>();
                count += LEN_K as f64;
            }
            outcome = format!(
                "less the cheater's dither, the second part of the responses has deviation {}00",
                ((squares / count).sqrt() / 100.0).round()
            );
        }
        match lies {
            true => play(
                "false squares",
                outcome,
                "the honest parties answer reply 16 with [Some(FalseRelation), Some(FalseRelation)]",
            ),
            false => play(
                "true squares",
                outcome,
                "less the cheater's dither, the second part of the responses has deviation 17400",
            ),
        }
    }
}
