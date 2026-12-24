//! One honest helper whose build expands A to an unrelated A' (specification, section 12), at M = 5, h = 2 and one
//! lane, in setting B at 2 of 3. As built its load refuses the key, and variants/load-image-one-helper.toml drops this
//! test. Two helpers and the coordinator are corrupt, and no holder is. The odd helper adds an error to D at its
//! weight among all five points, and the check reads this error at its weight among the three honest points. The two
//! weights are equal if its place is the sum of the two corrupt places. The corrupt helpers then fit their points of
//! the last opening to the honest ones, the batch passes, and each attempt that passes the test shows
//! m' + c r (A - A') s1 for a public r. Key generation, the load, batches, hand-off and signing are real. Public data
//! on A' stand for the other expansion, and the helpers run the engine and the circuit without Preparer.
#[path = "support/loads.rs"]
mod loads;
#[path = "support/passes.rs"]
mod passes;
use attacks_gyre_helped::algebra::{from_transform, solve};
use attacks_gyre_helped::dealer::{Batch, round};
use attacks_gyre_helped::judge::{key, report};
use attacks_gyre_helped::lock::APPROVED;
use attacks_gyre_helped::world::{Keys, hand_off, request};
use gyre_helped::circuit::Attempts;
use gyre_helped::engine::{Helper, Relay, Step, relay};
use gyre_helped::field::{add, centre, inverse, mul, of_signed, sub};
use gyre_helped::finish::Session;
use gyre_helped::hand_off::shown;
use gyre_helped::hash::{digest, short};
use gyre_helped::key::{N2, Public, SET, poly_of};
use gyre_helped::keygen::Committee;
use gyre_helped::pack::{Geometry, dot, point, weights};
use gyre_helped::public_test::{response, w1_of};
use gyre_helped::shows::{Fresh, Many, Out, Program, Show, View, apply};
use gyre_helped::sign::{digits_of, formatted};
use gyre_helped::wire::{Abort, Reader, Writer};
use loads::{Build, REFUSED, load, on_other_matrix};
use mldsa::ring::{Poly, ntt};
use passes::{Pass, common_factor};
use std::sync::{Arc, Mutex};

const GROUPS: usize = 4;
const GAMMA2: i64 = 261888;

/// The circuit of a corrupt helper. It runs under A, and beside it under A' on the same values. The shows of D then
/// differ by 16 (A' - A) times its points of the nonce, which it keeps.
struct Both {
    under: [Many<Attempts>; 2],
    fresh: Vec<Fresh>,
    gap: Vec<u32>,
}

struct Corrupt(Arc<Mutex<Both>>);

impl Program for Corrupt {
    fn fresh(&self) -> usize {
        self.0.lock().unwrap().under[0].fresh()
    }

    fn shows(&self) -> [usize; 2] {
        self.0.lock().unwrap().under[0].shows()
    }

    fn ask(&mut self, fresh: &mut Fresh) -> Vec<Show> {
        let both = &mut *self.0.lock().unwrap();
        if both.fresh.is_empty() {
            let all: Vec<u32> = (0..both.under[0].fresh()).map(|_| fresh.take()).collect();
            both.fresh = vec![Fresh::of(all.clone()), Fresh::of(all)];
        }
        let (first, second) = (both.under[0].ask(&mut both.fresh[0]), both.under[1].ask(&mut both.fresh[1]));
        let gap: Vec<u32> = first.iter().zip(&second).map(|(a, b)| sub(b.value(), a.value())).collect();
        if gap.iter().any(|&v| v != 0) {
            both.gap = gap;
        }
        first
    }

    fn take(&mut self, outs: &[Out]) {
        self.0.lock().unwrap().under.iter_mut().for_each(|p| p.take(outs));
    }
}

fn part(to: &Relay, a: usize) -> &[u8] {
    match to {
        Relay::All(m) => m,
        Relay::Each(m) => &m[a],
    }
}

/// One batch, with the helpers bad corrupt and the honest helper odd on the matrix of its_data. It gives the batch and
/// the gaps of the corrupt helpers.
fn batch(
    keys: &Keys,
    other: &Public,
    bad: [usize; 2],
    (odd, its_data): (usize, &Public),
    (number, fit): (u8, bool),
) -> Result<(Batch, [Vec<u32>; 2]), Abort> {
    let (public, geo, task) = (&keys.public, Geometry::new(5, 2, 1).unwrap(), [number; 32]);
    let circuit = |a: usize, data: &Public| {
        Many::of((0..GROUPS).map(|_| Attempts::for_key(View::of(geo.to_points[a].clone()), data)).collect())
    };
    let (peers, kid) = (|a: usize| keys.helpers[a].peers().to_vec(), public.kid());
    let good: Vec<usize> = (0..5).filter(|a| !bad.contains(a)).collect();
    let honest = |&a: &usize| {
        let data = if a == odd { its_data } else { public };
        Helper::new(&geo, a, peers(a), kid, task, &[a as u8; 32], circuit(a, data))
    };
    let mut honest: Vec<_> = good.iter().map(honest).collect();
    let both =
        |a| Both { under: [circuit(a, public), circuit(a, other)], fresh: Vec::new(), gap: Vec::new() };
    let state = bad.map(|a| Arc::new(Mutex::new(both(a))));
    let mut corrupt = [0, 1]
        .map(|b| Helper::new(&geo, bad[b], peers(bad[b]), kid, task, &[9; 32], Corrupt(state[b].clone())));
    let mut to = Relay::All(task.to_vec());
    while honest[0].step() != Step::Final {
        let mut replies = vec![Ok(Vec::new()); 5];
        std::thread::scope(|scope| {
            let (mut h, mut c, geo, to) = (honest.iter_mut(), corrupt.iter_mut(), &geo, &to);
            for (a, reply) in replies.iter_mut().enumerate() {
                if bad.contains(&a) {
                    let helper = c.next().unwrap();
                    scope.spawn(move || *reply = helper.round(geo, part(to, a)));
                } else {
                    let helper = h.next().unwrap();
                    scope.spawn(move || *reply = helper.round(geo, part(to, a)));
                }
            }
        });
        to = relay(&geo, &replies.into_iter().collect::<Result<Vec<_>, _>>()?)?;
    }
    // The last opening: with fit, the points of the corrupt helpers move onto the polynomials through the honest ones.
    let mut r = Reader::new(part(&to, 0));
    r.number(5)?;
    let lists: Vec<Vec<u32>> = (0..5).map(|_| r.values(64)).collect::<Result<_, _>>()?;
    let through =
        weights(&Vec::from_iter(good.iter().map(|&a| point(a))), &Vec::from_iter((0..5).map(point)));
    let mut w = Writer::new();
    w.number(5);
    for a in 0..5 {
        let column = |c: usize| Vec::from_iter(good.iter().map(|&g| lists[g][c]));
        w.values(&Vec::from_iter((0..64).map(|c| dot(&through[a], &column(c)))));
    }
    let opening = if fit { w.finish() } else { part(&to, 0).to_vec() };
    let echoes: Vec<_> = honest.iter_mut().map(|h| h.round(&geo, &opening)).collect::<Result<_, _>>()?;
    // The last echo: the corrupt helpers send their MACs on the digest that takes in this opening.
    let (rid, last) = (corrupt[0].rid(), digest(b"gyre-helped/common", &[&corrupt[0].digest(), &opening]));
    let echo = |from: usize| {
        let mut w = Writer::new();
        w.bytes(&[2]);
        w.number(5);
        for a in 0..5 {
            let [f, t, stage] = [from as u32, a as u32, u32::MAX].map(u32::to_le_bytes);
            w.values(&[]);
            w.bytes(&short(b"gyre-helped/echo", &[&peers(from)[a], &rid, &f, &t, &stage, &last]));
        }
        w.finish()
    };
    let mut echoes = echoes.into_iter();
    let all: Vec<_> =
        (0..5).map(|a| if bad.contains(&a) { echo(a) } else { echoes.next().unwrap() }).collect();
    let to = relay(&geo, &all)?;
    let mut groups: Vec<Vec<_>> = (0..5).map(|_| Vec::new()).collect();
    for (h, &a) in honest.iter_mut().zip(&good) {
        h.round(&geo, part(&to, a))?;
        groups[a] = h.program_mut().unwrap().parts.iter_mut().map(|p| p.ready()).collect();
    }
    for b in 0..2 {
        groups[bad[b]] = state[b].lock().unwrap().under[0].parts.iter_mut().map(|p| p.ready()).collect();
    }
    let shown = groups[bad[0]].iter().map(shown).collect();
    Ok((Batch { rid, groups, lanes: Vec::new(), shown }, state.map(|s| s.lock().unwrap().gap.clone())))
}

/// Batches and honest attempts up to a count of passes, with the odd helper on A' if differs is set. A pass is plain
/// if it shows m' alone, as under one matrix.
fn play(bad: [usize; 2], odd: usize, (differs, fit): (bool, bool), count: usize) -> String {
    let mut keys = Keys::generate(&Committee::setting_b(3, 2, 5, 2, 1, 1).unwrap(), "one helper");
    let other = on_other_matrix(&keys.public, 5);
    let build = Build::of(if differs { &other } else { &keys.public });
    if let Err(why) = load(&mut keys, &[], &[odd], &build) {
        return why;
    }
    let (public, mut signers, s) = (&keys.public, keys.signers(), [0, 1]);
    let (a, b, m) = (&public.stock().a, &other.stock().a, formatted(b"", APPROVED).unwrap());
    // D holds the error at the weight of odd among all points. The nonce is mu times its points at bad and at odd.
    let among_all = weights(&Vec::from_iter((0..5).map(point)), &[0])[0][odd];
    let mu = &weights(&[point(bad[0]), point(bad[1]), point(odd)], &[0])[0];
    let ratio = mul(among_all, inverse(mu[2]));
    let (mut seen, mut attempts, mut signed, mut plain) = (Vec::new(), 0, 0, 0);
    for number in 0.. {
        let (mut batch, gaps) =
            match batch(&keys, &other, bad, (odd, if differs { &other } else { public }), (number, fit)) {
                Ok(done) => done,
                Err(e) => return format!("the batch is refused ({e:?})"),
            };
        let mut senders = keys.senders(&mut batch);
        for g in 0..GROUPS {
            let request = request(&mut signers, g as u32, &s, 1, &[0, 1, 2, 3, 4]);
            let handed = hand_off(public, &batch, &mut senders, &mut signers, &request).unwrap();
            let Ok((mut session, one)) = Session::open(public, &handed, 0, 0, &m) else { continue };
            attempts += 1;
            let r1 = round(&mut signers, &s, |p| p.round1_among(public, &s, &m, &one)).unwrap();
            let e = session.sum_one(&r1).unwrap();
            let two = session.claim_one(&e).unwrap();
            let r2 = round(&mut signers, &s, |p| p.round2(public, &two)).unwrap();
            let (psi, psi2) = session.sum_two(public, &r2).unwrap();
            let (three, true) = session.claim_two(public, &psi, &psi2).unwrap() else { continue };
            let r3 = round(&mut signers, &s, |p| p.round3(public, &three)).unwrap();
            signed += usize::from(session.finish(public, &r3).is_ok());
            let z = response(&psi, &session.unlock(&r3).unwrap());
            let z: Vec<u32> = z.iter().map(|&v| of_signed(v.into())).collect();
            let mut c = mldsa::sample::challenge(SET, &session.c_tilde());
            ntt(&mut c);
            // By Lemma 3 of the proof file, with A y + r (A' - A) (y - mu times the corrupt points) in place of A y.
            let (w1, ct) = (w1_of(&handed.d_low[0][0], &digits_of(&e)), public.ct(&c));
            let (az, bz) = (apply(a, &z), apply(b, &z));
            let bare = |n: usize| {
                let high = i64::from(w1[n]);
                let low = (i64::from(psi2[n]) + high) / 16 - GAMMA2 + 2 * GAMMA2 * high;
                add(sub(of_signed(low), az[n]), ct[n])
            };
            plain += usize::from((0..N2).all(|n| (-9..=8).contains(&centre(bare(n)))));
            let u = |n: usize| {
                let corrupt = add(mul(mu[0], gaps[0][g * N2 + n]), mul(mu[1], gaps[1][g * N2 + n]));
                sub(bare(n), mul(ratio, sub(sub(bz[n], az[n]), mul(corrupt, inverse(16)))))
            };
            let u: Vec<u32> = (0..N2).map(u).collect();
            let mut shown = [0, 1, 2, 3, 4, 5].map(|r| poly_of(&u, r));
            shown.iter_mut().for_each(ntt);
            seen.push(Pass { c, shown });
            if seen.len() == count {
                let w = common_factor(&seen);
                let entry = |r: usize, i: usize, p: usize| mul(ratio, sub(a.rows[r][i][p], b.rows[r][i][p]));
                let row = |(r, w): &(usize, Poly), p: usize| {
                    (0..5).map(|i| entry(*r, i, p)).chain([w[p]]).collect()
                };
                let slot = |p: usize| solve(w.iter().map(|x| row(x, p)).collect(), 5);
                let verdict = match (0..256).map(slot).collect::<Option<Vec<_>>>() {
                    Some(s) => key(
                        public.pk(),
                        &from_transform(&Vec::from_iter((0..1280).map(|n| s[n % 256][n / 256][0]))),
                    ),
                    None => "the solver finds nothing",
                };
                return format!(
                    "{count} passes in {attempts} attempts, {signed} signed, {plain} plain: {verdict}"
                );
            }
        }
    }
    unreachable!()
}

#[test]
fn one_helper_on_another_matrix_at_fitting_places() {
    report("places 1 and 2 against 3", &play([0, 1], 2, (true, true), 12), REFUSED);
}

#[test]
fn other_places_no_fit_and_one_matrix() {
    report("places 1 and 2 against 4", &play([0, 1], 3, (true, true), 12), REFUSED);
    report("places 1 and 2 against 3, no fit", &play([0, 1], 2, (true, false), 12), REFUSED);
    let plain = "4 passes in 19 attempts, 4 signed, 4 plain: the solver finds nothing";
    report("places 1 and 2, one matrix", &play([0, 1], 2, (false, true), 4), plain);
}
