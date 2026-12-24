//! Repeats and copies at all signers, with new bytes at all later calls, at 5 of 7 with three active signers. The
//! signers at the places 1 and 2 are corrupt.
//! Pools of one attempt run on the real engine. The coordinator brings back pools whose sum lay well inside the window.
use super::*;
use crate::common::Source;
use crate::common::bound::{Step, bind_as, pool_on};
use attacks_pingo::plain::whole;
use attacks_pingo::{expect, say};
use harness::Meter;
use pingo::bound::Form;
use rayon::prelude::*;

const S: Seeds = Seeds::Fixed("repeats");
const ONE: Layout = Layout { blocks: 1, attempts: 1 };

/// The scores by slot, with one of them 150 units lower.
fn lowered(scores: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let mut out = scores.to_vec();
    out[1] = (u16::from_le_bytes([out[1][0], out[1][1]]).wrapping_sub(150) & 8191).to_le_bytes().to_vec();
    out
}

/// What a release shows of the signer at place 0, beside the cheaters at the places 1 and 2.
struct Seen {
    z: Long,
    c: [i64; 256],
    o: u16,
    inside: bool,
}

/// One run of a pool in a bound form. name numbers the bytes of Name at all signers, asked those of the coordinator, and
/// later those of Commit. good gives the idle signer at place 3 a digest of its build, and a new one makes its string
/// of Name new, as new bytes do.
fn bound(keys: &[Arc<Key>], form: Form, [name, asked, later, good]: [u64; 4]) -> Option<Seen> {
    let (meter, mut bound) = (&mut Meter::new(7), bind_as(keys, form));
    bound[3] = pingo::bound::Key::dealt(keys[3].clone(), form, &S.get("build", 3, good));
    let mut run = pool_on(meter, &bound, ONE, Source::Engine, S, [name, asked], false).unwrap();
    (0..5).for_each(|p| run.at(p).source.1 = later);
    let commits = run.commits(0);
    let (mut s, each) =
        run.coordinator.reveal(run.coordinator.committed(0, &commits).unwrap(), b"", MESSAGE).unwrap();
    let sent = run.all(&Step::Reveal(Vec::new(), MESSAGE.to_vec()), &each).unwrap();
    let request = run.coordinator.revealed(&mut s, &sent).unwrap();
    let scores = run.active(0, &Step::Score, &request).unwrap();
    let inside = run.coordinator.scored_from(&mut s, &lowered(&scores), 0).unwrap().is_some();
    let each = run.coordinator.scored_from(&mut s, &scores, 0).unwrap()?.1;
    let sent = run.all(&Step::Prove, &each).unwrap();
    let each = run.coordinator.proved(&mut s, &sent).unwrap()?;
    let replies = run.all(&Step::Answer, &each).unwrap();
    let ([pid, _, tr], hash) = (run.coordinator.names(), each[0][4..4 + HASH].to_vec());
    let sd = |a: usize| request[0][2 + SD * a..2 + SD * (a + 1)].try_into().unwrap();
    let cells =
        (0..3).map(|a| cells(&commits[a], &names::bound::commit(pid, tr, 0, a, &sd(a), 1).1, 0)).collect();
    let (veils, c) = ((form == Form::Late).then(|| names::input(pid, &[0, 0])), names::challenge(&hash).1);
    let call = Call { b: 0, k: 0, view: *s.view(), hash, cells, replies, veils };
    let z = shown(keys[0].group(), keys[0].set(), &call, &[&keys[1], &keys[2]]);
    Some(Seen { z, c, o: u16::from_le_bytes([scores[0][0], scores[0][1]]), inside })
}

type Means = (Vec<Roots>, Roots, f64);

/// The mean of the sums of one pool, which is the rest times the latent over kappa, and kappa times the latent, from
/// least squares of the scores on the challenges.
fn means(seen: &[Seen]) -> Means {
    let n = seen.len() as f64;
    let mean = |l: usize| {
        roots(&std::array::from_fn(|i| seen.iter().map(|x| f64::from(x.z[l][i])).sum::<f64>() / n))
    };
    let rows: Vec<Vec<f64>> =
        seen.iter().map(|x| x.c.iter().map(|&v| v as f64).chain([1.0]).collect()).collect();
    let slope = least_squares(&rows, &Vec::from_iter(seen.iter().map(|x| moved(x.o, seen[0].o)))).unwrap();
    ((0..11).map(mean).collect(), roots(&std::array::from_fn(|i| -DELTA * slope[i])), n)
}

/// The rest from the means of several pools. The slope of the first on the second is the rest over the square of kappa.
/// Shape sets kappa so that the size of the first gives the size of the latent, and so kappa. Where latents are short,
/// the estimates are drawn toward the known part of the rest.
fn from_means(g: &Group, pools: &[Means], known: &[[f64; 256]]) -> Vec<[f64; 256]> {
    let (v, spare) = widths(g);
    let noise = 256.0 * (10.0 + spare + 6.0 * (CELL * CELL) as f64 / 12.0 / v[5]);
    let size = |r: usize| {
        let one = |p: &Means| p.2 * (0..11).map(|l| p.0[l][r].norm2() / v[l]).sum::<f64>() - noise;
        pools.iter().map(one).sum::<f64>().max(1.0) / (1.0 - spare)
    };
    let below: Vec<f64> = (0..128).map(|r| pools.iter().map(|p| p.2 * p.1[r].norm2()).sum()).collect();
    let first: [f64; 128] = std::array::from_fn(|r| (below[r] / size(r)).sqrt());
    let mut sorted = first;
    sorted.sort_by(f64::total_cmp);
    let square = joined(g, &first.map(|k| k.clamp(sorted[64] / 1.5, sorted[64] * 1.5)), known).map(|k| k * k);
    let hidden = 1.0 - energy(g, known).iter().sum::<f64>() / square.iter().sum::<f64>() / (1.0 - spare);
    let one = |l: usize| {
        let k = roots(&known[l]);
        back(&std::array::from_fn(|r| {
            let cross = pools.iter().fold(C::default(), |s, p| s + (p.0[l][r] * p.1[r].conj()).times(p.2));
            let weight = 1.0 / (below[r] + 11.0 * 256.0 * square[r] / hidden.max(0.05));
            k[r] + (cross.times(square[r]) - k[r].times(below[r])).times(weight)
        }))
    };
    (0..11).map(one).collect()
}

/// One run of a plain pool on numbered bytes of Name, of Roots, and of Commit and Score. Beside what the cheaters see, it
/// gives the masked direction, tr and the sum as a coordinator with no key sees it.
fn plain(keys: &[Arc<Key>], [name, roots, later]: [u64; 3]) -> Option<(Seen, Vec<i128>, Digest, Long)> {
    let (c, mut pools, _) = whole(keys, ONE, S, [name, roots]);
    let mut x = scored(&c, keys, &mut pools, 0, S, later);
    let inside = c.scored(&mut x.s, &lowered(&x.scores)).unwrap().is_some();
    let (call, proofs) = x.answered(&c, &keys[1], &mut pools, ONE)?;
    let (g, set) = (keys[1].group(), keys[1].set());
    let z = shown(g, set, &call, &[&keys[1], &keys[2]]);
    let seen = Seen { z, c: names::challenge(&call.hash).1, o: x.score(0, 0), inside };
    Some((seen, masked_direction(&keys[1], ONE, &proofs[0]), *c.names()[2], shown(g, set, &call, &[])))
}

fn title(form: Option<Form>) -> &'static str {
    match form {
        None => "plain form, copies of a ready pool",
        Some(Form::Bound) => "bound form, Name repeats at all",
        Some(Form::Late) => "late binding, Name repeats at all",
    }
}

/// Each of some pools comes back with its latent: in a bound form by a repeat of Name at all signers under the old
/// request, and in the plain form by copies of all signers from before Commit.
pub fn latents_return(form: Option<Form>, runs: u64, marks: &[usize]) {
    let keys = dealt(5, 7, 3);
    let run = |name: u64, later: u64| match form {
        Some(form) => bound(&keys, form, [name, 0, later, 0]),
        None => plain(&keys, [name, name, later]).map(|x| x.0),
    };
    let last = marks[marks.len() - 1];
    let chosen = each(0..8 * last as u64 + 8, |n| run(n, 0).filter(|x| x.inside).map(|_| n));
    let (g, truth, mut pools) = (keys[0].group(), rest(&keys[0], 0), Vec::new());
    let known = known(g, 0, &[1, 2]);
    say!("{}; the rest at place 0: {}", title(form), sizes(&truth, &known));
    for (count, &name) in (1..).zip(&chosen[..last]) {
        pools.push(means(&each(1..runs + 1, |j| run(name, j))));
        if marks.contains(&count) {
            let got = near(&from_means(g, &pools, &known), &truth, &known);
            let n = pools.iter().map(|p| p.2).sum::<f64>();
            let rule = rule(g, &kappa(&keys[0], 0), 1, n);
            say!("  {n} releases, pools 1 to {count}: {got}; the rule for known latents {rule:.2}");
            expect(got.error < 0.6 * got.hidden && (count < 5 || got.error < 1.5 * rule));
        }
    }
}

/// The same moves, but one honest signer sends a new string at Name, or the coordinator takes new bytes for each request.
pub fn controls(form: Form) {
    let keys = dealt(5, 7, 3);
    let (g, truth) = (keys[0].group(), rest(&keys[0], 0));
    let known = known(g, 0, &[1, 2]);
    for (good, what) in [(true, "one good signer under the old request"), (false, "new requests")] {
        let seen = each(1..1001, |j| bound(&keys, form, if good { [0, 0, j, j] } else { [0, j, j, 0] }));
        let got = near(&from_means(g, &[means(&seen)], &known), &truth, &known);
        say!("  control, {what}, {} releases: cosine {:.2} on the hidden part", seen.len(), got.cosine);
        expect(got.cosine.abs() < 0.1);
    }
}

/// The plain form. All signers repeat Name in one pool, or take new bytes in the control. Directions are new in each
/// run, but their mask returns, and the mean of the proofs takes it off. The cheaters follow the steps, so the same runs
/// also serve a coordinator that holds no key.
pub fn masks_return(repeat: bool, runs: u64, marks: &[usize]) {
    let keys = dealt(5, 7, 3);
    let name = (0..).find(|&n| plain(&keys, [n, 0, 0]).is_some_and(|x| x.0.inside)).unwrap();
    let all = each(1..runs + 1, |j| plain(&keys, [if repeat { name } else { 1000 + j }, j, j]));
    let masked: Vec<_> = all.iter().map(|x| x.1.clone()).collect();
    let bare: Vec<_> = marks.iter().map(|&n| less_mean(&masked[..n])).collect();
    let turn = |j: usize| {
        let matrix = rotation(&all[j].2, 0, 0, 0);
        bare.iter().map(|a| a.get(j).map(|a| turned(&matrix, a, RADIUS))).collect::<Vec<_>>()
    };
    let latents: Vec<_> = (0..marks[marks.len() - 1]).into_par_iter().map(turn).collect();
    let (g, truth, true_kappa) = (keys[0].group(), rest(&keys[0], 0), kappa(&keys[0], 0));
    let (known, none) = (known(g, 0, &[1, 2]), vec![[0.0; 256]; 11]);
    if repeat {
        say!("plain form, Name repeats at all; the rest at place 0: {}", sizes(&truth, &known));
    }
    for (m, &n) in marks.iter().enumerate() {
        let one = |j: usize| Scored { c: all[j].0.c, g: latents[j][m].clone().unwrap(), o: all[j].0.o };
        let (group, [mut slopes, mut keyless]) = (Vec::from_iter((0..n).map(one)), <[Slopes; 2]>::default());
        (0..n).for_each(|j| slopes.add(&head(&group[j].g), &at_roots(&all[j].0.z)));
        (0..n).for_each(|j| keyless.add(&head(&group[j].g), &at_roots(&all[j].3)));
        let found = kappa_from(&[group]);
        let got =
            near(&slopes.times(&joined(g, &found, &known)), &truth, if repeat { &known } else { &none });
        let rule = rule(g, &true_kappa, 1, n as f64);
        if repeat {
            let (alone, more) = (near(&keyless.times(&found), &truth, &none), rule * 3f64.sqrt());
            say!("  {n} releases: {got}; by the rule {rule:.2}");
            say!("    with no key, where all of the rest is hidden: {alone}; by the rule {more:.2}");
        } else {
            say!("  control, new bytes at Name, {n} releases: cosine {:.2} with the whole rest", got.cosine);
        }
        expect(if repeat { got.error < 1.3 * rule } else { got.cosine.abs() < 0.1 });
    }
}
