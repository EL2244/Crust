//! The event: the operator of one new party of a resharing approves a key with another matrix, with no key file and no
//! comparison with other operators, and its application approves messages under that key. variants/ drops the hash of
//! the key from the tasks.
#![allow(clippy::type_complexity)]
use attacks_moulin_majority::algebra::{centred, minus, plus, solve, through, under_difference, values};
use attacks_moulin_majority::desk::{End, Ran, Round, Session, follow, keyed, run};
use attacks_moulin_majority::world::{Job, Truth, World, forges, life};
use attacks_moulin_majority::{each, framed, play};
use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Fq, P, Scalar};
use moulin_core::fips::{LEN_K, LEN_L, Matrix, PublicKey};
use moulin_core::gauss::sample;
use moulin_core::hash::g_under;
use moulin_core::lift::phase;
use moulin_core::pick::{OffsetTable, pick};
use moulin_core::statistic::WEIGHT;
use moulin_majority::channel::{empty, entry, single, source};
use moulin_majority::committee::{KEY, Shared, Task, counted};
use moulin_majority::open::{gathered, spread, symbol_form};
use moulin_majority::rounding::{Audit, Dithers, rounded};
use moulin_majority::sign::{challenge, image, statistic};
use moulin_majority::suite::{DITHER, FOR_BATCH, PARAMS};
use moulin_majority::wire::{Cut, Field, TAG, reply};

const FORMS: [(bool, &str); 2] = [(false, "no layer"), (true, "sealed")];

/// A resharing in which the approval of new party 2 names another matrix. The coordinator sends it the task of the
/// others, or the task for its own key.
fn moved_with_two_keys(sealed: bool, own_task: bool) -> (World, Ran) {
    let w = World::new("two keys", 6, sealed);
    let (on, _) = keyed(&w, 3, 3, 0);
    w.corrupt(5);
    let other = Shared { key: PublicKey::new(Matrix::expand(&[9; 32]), on.key.t().to_vec()), ..on.clone() };
    let to = w.committee(3, 3..6);
    let mut session = Session::reshare(&w, &on, 0, &[1, 2, 3], &to, 3);
    session.jobs[4] = Job::Take(other.clone(), to.clone());
    if own_task {
        session.told.push((4, Session::reshare(&w, &other, 0, &[1, 2, 3], &to, 3).task.write()));
    }
    let ran = run(&w, &session, &[life(0); 6], &mut |_, _| {});
    (w, ran)
}

/// The end of a run. Where the coordinator's own code stops, the adversary relays the messages that it can read.
fn pushed(mut ran: Ran) -> String {
    let (End::Desk(r, _), rounds) = (&ran.end, &ran.record.rounds) else { return ran.end.told() };
    let Some(Round { group, fields, sent, .. }) = rounds.get(r - 1) else {
        return format!("the messages of round {r} stay shut");
    };
    let cuts = Vec::from_iter((0..sent.len()).map(|i| Cut::message(fields, i, &sent[i]).unwrap()));
    let out = reply(fields, group, &cuts, &[vec![0; 64]], &[]);
    End::Party(*r, 0, ran.processes[0].round(&out.to(0)).unwrap_err()).told()
}

#[test]
fn a_resharing_binds_the_key() {
    for (sealed, form) in FORMS {
        for (own_task, due) in [(false, "place 4 stops at reply 0 (Task)"), (true, "")] {
            let (w, ran) = moved_with_two_keys(sealed, own_task);
            let key = if let End::Key(to, _) = &ran.end { Some(to.clone()) } else { None };
            let mut outcome = pushed(ran);
            if let Some(to) = &key {
                let held = w.holds(4).unwrap();
                outcome += if held.key.bytes() == to.key.bytes() { " one key" } else { " two keys" };
                for own_task in [false, true] {
                    let task = |on: &Shared| {
                        Session::batch(&w, on, 3, Task::batch(on, &[1, 2, 3], 4, 0, 0).unwrap())
                    };
                    let mut session = task(to);
                    session.told.extend(own_task.then(|| (1, task(&held).task.write())));
                    outcome += &format!(
                        "; a batch on {} task: {}",
                        ["the common", "its own"][own_task as usize],
                        pushed(run(&w, &session, &[life(1); 3], &mut |_, _| {}))
                    );
                }
            }
            let late = if sealed {
                "the messages of round 3 stay shut"
            } else {
                "place 0 stops at reply 3 (FalseTag)"
            };
            let name = format!(
                "another matrix at one new party, {} task, {form}",
                ["the common", "its own"][own_task as usize]
            );
            play(&name, outcome, if own_task { late } else { due });
        }
    }
}

/// The dithers that the corrupt party 3 drew for one of the 64 candidates, in units of the nonce mod q. Its source gives
/// a nonce and then a seed for each.
fn own_noise(w: &World, ran: &Ran, draw: u64, c: usize) -> Vec<f64> {
    let (session, rid, mut seeds) = (&ran.record.session, ran.record.rid(), vec![0; KEY * (1 + 64)]);
    source(&w.seeds_inside(5, life(draw))[0], FOR_BATCH).fill(&mut seeds);
    let stream = |j: u16| {
        let parts: [&[u8]; 5] =
            [&rid, &session.salts[0], &[3, 0], &(c as u16).to_le_bytes(), &j.to_le_bytes()];
        g_under(&seeds[KEY * (c + 1)..KEY * (c + 2)], DITHER, &parts)
    };
    let widths = Dithers::new(&session.task, rid).widths;
    let part = |p: u16| {
        sample([0, 1, 2, 3].map(|j| stream(4 * p + j)), widths[p as usize], [LEN_L, LEN_K][p as usize])
    };
    part(0).iter().chain(part(1).iter()).map(|&e| e as f64 / P as f64).collect()
}

/// One batch of 32 and three rounds on it. Round 2 shows each nonce, since parties 1 and 2 apply two matrices to their
/// points of it, and round 4 shows v on two challenges. Each attempt gives the nonce less the own dither, the difference
/// of the challenges, and their inner product with the key, up to the honest dithers and a small term in the Gram values.
/// With judged set, an attempt counts only if the judge finds the point of its nonce at party 1 and both v true.
fn equations(
    w: &World,
    on: &Shared,
    other: &PublicKey,
    draw: u64,
    judged: bool,
) -> Vec<(Vec<f64>, [i64; 256], f64)> {
    let session = Session::batch(w, on, 3, Task::batch(on, &[1, 2, 3], 32, 0, 0).unwrap());
    let mut ran = run(w, &session, &[life(draw); 3], &mut |_, _| {});
    let (rounds, live) =
        (&ran.record.rounds, Audit::draw(&session.task, &ran.record.rid(), &session.salts[1]).unwrap().live);
    let sent = |i| values::<Fq>(&rounds[2].entry(2, i), 0, 64 * COORDINATES);
    let sums = plus(&plus(&sent(0), &sent(1)), &sent(2));
    let told = values::<Fp>(&rounds[4].reply.common, 0, rounds[4].fields[0].entry[0][0].count);
    let noise = Vec::from_iter(live.iter().map(|&c| own_noise(w, &ran, draw, c)));
    let truth = judged.then(|| Truth::of(&ran.processes));
    let (honest, corrupt) = ran.processes.split_at_mut(2);
    let (own, m) = (corrupt[0].batch_inside(), framed(b"one"));
    let (numbers, table) = (own.left(), OffsetTable::new(other.matrix()));
    let (mut ch, count) = (own.ch.branch(&counted(&numbers), &m, &[]), LEN_K * numbers.len());
    let mut sent = [0, 1].map(|i| honest[i].sign(&own.request(&numbers, &m, &[]), &m).unwrap());
    let (mut images, mut opened) = ([vec![], vec![]], vec![]);
    for r in 1..4 {
        let form = symbol_form::<Fq>(&ch.group, count);
        let line = |count| [0, 1].map(|i| values::<Fq>(&sent[i], 0, count));
        let message = match r {
            1 => single(Field::echo(&ch.group, b"sign", &[]), empty()),
            2 => spread(&ch, b"w", &through(&[1, 2], &line(count), 3), count).0,
            _ => single(
                Field::echo(&ch.group, b"w listed", &[form]),
                entry(&through(&[1, 2], &line(form.count), 3)),
            ),
        };
        let mine = ch.send(message);
        let out = Round::on(&ch, vec![sent[0].clone(), sent[1].clone(), mine]).reply;
        let landed = follow(&mut ch, &out);
        if r == 2 {
            images = line(count);
        } else if r == 3 {
            opened = gathered(&ch, &landed, count).unwrap();
        }
        sent = [0, 1].map(|i| honest[i].phase(0, &out.to(i)).unwrap());
    }
    let (mut out, mut at, two) = (Vec::new(), [0, 0], Fq::from_i64(2));
    for (n, &k) in numbers.iter().enumerate() {
        let (attempt, k) = (own.attempts[k as usize].as_ref().unwrap(), k as usize);
        let (part, public) = (
            LEN_K * n..LEN_K * (n + 1),
            rounded(&PARAMS, &told[COORDINATES * k..][..COORDINATES], &[0; COORDINATES]),
        );
        let moved = plus(&minus(&attempt.image, &image(&on.key, &public)), &image(other, &public));
        let phases = Vec::from_iter(plus(&opened[part.clone()], &moved).into_iter().map(phase));
        let picks = [
            challenge(own, &on.key.mu(&m), attempt, &opened[part.clone()]),
            pick(&table, PARAMS.margin, &other.mu(&m), &phases),
        ];
        let places = at;
        (0..2).for_each(|i| at[i] += usize::from(picks[i].is_some()));
        let [Some(a), Some(b)] = picks else { continue };
        let doubled = Vec::from_iter(images[1][part.clone()].iter().map(|&x| two * x));
        let apart = minus(&minus(&doubled, &image(other, &attempt.mask)), &images[0][part.clone()]);
        let mut first = under_difference(other.matrix(), on.key.matrix(), &apart);
        first.extend(minus(&images[0][part], &on.key.matrix().times(&first)));
        let mask = through(&[1, 3], &[&first[..], &attempt.mask[..]], 0);
        let nonce = plus(&plus(&mask, &public), &sums[COORDINATES * live[k]..][..COORDINATES]);
        let v = |i: usize, pick| {
            let point =
                values::<Fp>(&sent[i], 0, (sent[i].len() - 2 * TAG) * 8 / Fp::BITS as usize)[places[i]];
            through(&[i as u8 + 1, 3], &[[point], [statistic(own, pick, attempt)]], 0)[0]
        };
        if let Some(truth) = &truth {
            let right = truth.right_mask(0, k as u8, &first) == COORDINATES;
            if !(right
                && a.c != b.c
                && truth.is_v(k as u8, &a, v(0, &a))
                && truth.is_v(k as u8, &b, v(1, &b)))
            {
                continue;
            }
        }
        let y = nonce.iter().zip(&noise[k]).map(|(&y, e)| centred(y) as f64 - e).collect();
        let product = ((v(0, &a) - v(1, &b)) * Fp::from_i64(WEIGHT).inv()).centred();
        out.push((y, std::array::from_fn(|j| a.c[j] - b.c[j]), product as f64));
    }
    out
}

/// The factors of one equation on the key, over the weight of each part.
fn row(y: &[f64], d: &[i64; 256], weights: [f64; 2]) -> Vec<f32> {
    let mut out = vec![0.0; COORDINATES];
    for (i, &d) in d.iter().enumerate().filter(|(_, d)| **d != 0) {
        for (g, x) in out.iter_mut().enumerate() {
            let (start, j) = (g - g % 256, g % 256 + i);
            *x += d as f64 * if j < 256 { y[start + j] } else { -y[start + j - 256] };
        }
    }
    out.iter().enumerate().map(|(g, x)| (x * weights[usize::from(g >= LEN_L)]) as f32).collect()
}

/// Least squares on the free coefficients by conjugate gradients, with the fixed ones taken off.
fn fitted(rows: &[(Vec<f32>, f64)], fixed: &[Option<i64>]) -> Vec<f64> {
    let dot = |a: &[f32], x: &[f64]| a.iter().zip(x).map(|(&a, x)| a as f64 * x).sum::<f64>();
    let back = |r: &(dyn Fn(&(Vec<f32>, f64)) -> f64 + Sync)| {
        let part = |rows: &[(Vec<f32>, f64)]| {
            let mut sum = vec![0.0; COORDINATES];
            for row in rows {
                let r = r(row);
                sum.iter_mut().zip(&row.0).for_each(|(s, &a)| *s += a as f64 * r);
            }
            sum
        };
        let parts = each(rows.chunks(rows.len().div_ceil(4)), part);
        Vec::from_iter(
            (0..COORDINATES).map(|g| if fixed[g].is_some() { 0.0 } else { parts.iter().map(|p| p[g]).sum() }),
        )
    };
    let mut x = Vec::from_iter(fixed.iter().map(|f| f.unwrap_or(0) as f64));
    let mut r = back(&|row| row.1 - dot(&row.0, &x));
    let (mut p, mut size) = (r.clone(), r.iter().map(|r| r * r).sum::<f64>());
    for _ in 0..30 {
        let q = back(&|row| dot(&row.0, &p));
        let step = size / p.iter().zip(&q).map(|(p, q)| p * q).sum::<f64>();
        (0..COORDINATES).for_each(|g| (x[g], r[g]) = (x[g] + step * p[g], r[g] - step * q[g]));
        let next = r.iter().map(|r| r * r).sum::<f64>();
        p.iter_mut().zip(&r).for_each(|(p, r)| *p = r + next / size * *p);
        size = next;
    }
    x
}

/// s1 from the equations: the coefficients nearest to whole numbers are fixed in four steps, up to eight more than
/// t needs to give the others.
fn key_from(key: &PublicKey, rows: &[(Vec<f32>, f64)], noise: [f64; 2]) -> Option<Vec<Fq>> {
    let mut fixed = vec![None; COORDINATES];
    for target in [400, 800, 1_100, LEN_L + 8] {
        let x = fitted(rows, &fixed);
        let near = |g: usize| x[g].round().clamp(-4.0, 4.0);
        let inward = |g: usize| {
            if near(g).abs() == 4.0 { (near(g) - x[g]) * near(g).signum() } else { (near(g) - x[g]).abs() }
        };
        let mut free = Vec::from_iter((0..COORDINATES).filter(|&g| fixed[g].is_none()));
        let sure = |g: usize| (1.0 - 2.0 * inward(g)) / noise[usize::from(g >= LEN_L)].powi(2);
        free.sort_by(|&a, &b| sure(b).total_cmp(&sure(a)));
        let more = target + free.len() - COORDINATES;
        free[..more].iter().for_each(|&g| fixed[g] = Some(near(g) as i64));
    }
    let known = Vec::from_iter(fixed.iter().map(|f| Fq::from_i64(f.unwrap_or(0))));
    let (rest, open) =
        (minus(key.t(), &image(key, &known)), Vec::from_iter((0..LEN_L).filter(|&g| fixed[g].is_none())));
    let column =
        |&g: &usize| key.matrix().times(&Vec::from_iter((0..LEN_L).map(|h| Fq::from_i64((h == g).into()))));
    let columns = Vec::from_iter(open.iter().map(column));
    let system = (0..LEN_K).filter(|&m| fixed[LEN_L + m].is_some());
    let found = solve(system.map(|m| columns.iter().map(|c| c[m]).chain([rest[m]]).collect()).collect()).1?;
    let mut s1 = known[..LEN_L].to_vec();
    open.iter().zip(found).for_each(|(&g, x)| s1[g] = x);
    Some(s1)
}

#[test]
fn a_resharing_binds_the_key_of_each_nonce() {
    let (w, ran) = moved_with_two_keys(false, false);
    let mut outcome = ran.end.told();
    if let End::Key(on, _) = &ran.end {
        let task = Task::batch(on, &[1, 2, 3], 4, 0, 0).unwrap();
        outcome = run(&w, &Session::batch(&w, on, 3, task), &[life(1); 3], &mut |_, _| {}).end.told();
        if outcome == "the batch is ready" {
            w.approve(&[3, 4], &framed(b"one"));
            let shown = equations(&w, on, &w.holds(4).unwrap().key, 2, true).len();
            outcome = format!("the nonce and v on two challenges show in {shown} of 32 attempts");
        }
    }
    play("a phase under two matrices, 3 of 3, no layer", outcome, "place 4 stops at reply 0 (Task)");
}

#[test]
#[ignore = "seven minutes on four cores once the rules are dropped"]
fn attempts_under_two_matrices() {
    let (w, ran) = moved_with_two_keys(false, false);
    let End::Key(on, _) = &ran.end else {
        return play(
            "attempts under two matrices, 3 of 3, no layer",
            ran.end.told(),
            "place 4 stops at reply 0 (Task)",
        );
    };
    let other = w.holds(4).unwrap().key;
    w.approve(&[3, 4], &framed(b"one"));
    let (mut seen, mut batches) = (Vec::new(), 0);
    // The honest dithers have this deviation, and the noise of an estimate falls with the size of its column.
    let dither = PARAMS.widths.map(|width| width as f64 / (PARAMS.signers as f64).sqrt());
    for upto in [128, 144, 160, 176, 192] {
        while batches < upto {
            seen.extend(
                each(batches..batches + 4, |k| equations(&w, on, &other, 1 + k, false)).into_iter().flatten(),
            );
            batches += 4;
        }
        let spread = |from: usize, to: usize| {
            seen.iter().flat_map(|(y, ..)| &y[from..to]).map(|y| y * y).sum::<f64>()
                / (seen.len() * (to - from)) as f64
        };
        let spread = [spread(0, LEN_L), spread(LEN_L, COORDINATES)];
        let weights =
            [0, 1].map(|p| 2.0 * (PARAMS.scales[p] as f64).powi(2) * (1.0 - dither[p].powi(2) / spread[p]));
        let rows =
            Vec::from_iter(seen.iter().map(|(y, d, v)| (row(y, d, weights.map(|x| x * 1e-8)), v * 1e-8)));
        let noise = [0, 1].map(|p| 1.0 / (weights[p] * spread[p].sqrt()));
        if key_from(&on.key, &rows, noise).is_some_and(|s1| forges(on.key.bytes(), &s1)) {
            let outcome = format!(
                "a forgery after {} attempts in {batches} batches, tried at each 16 batches from 128",
                seen.len()
            );
            return play("attempts under two matrices, 3 of 3, no layer", outcome, "");
        }
    }
    play("attempts under two matrices, 3 of 3, no layer", "no forgery after 192 batches of 32", "");
}
