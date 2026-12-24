//! Nunatak on cores: among four holders with f = 1, the cheater 3 holds the string of an honest number and not its own,
//! as after swapped links or a slip in one send. The callers go from their strings to batches with no reports, no digest
//! to the owner and no trial. The other two holders and the cheater prepare, and the first of them signs beside the
//! cheater on one approved message. With the string of number 2 the sum at the nonce holds 8/9 of the term in c s1, so
//! a release shows c s1 modulo 9 at most places. Other numbers give smaller moduli. With the string of number 0 the
//! factor is a whole number, and a release shows no residue.
#![cfg(feature = "cores")]
use attacks_nunatak::cores::{Holders, OWNER, SetUp, entry, on, packed, set, strings, sum, tags, take, xor};
use attacks_nunatak::ring::{minus, scaled};
use attacks_nunatak::{judge, report};
use harness::seed::fixed;
use mldsa::{Poly, Q, ring};
use nunatak_cores::batch::Watch;
use nunatak_cores::items::{Name, Order, Seen};
use nunatak_cores::key::{GROUP_BYTES, Share};
use nunatak_cores::party::{CLOSE, START};
use nunatak_cores::profile::{Form, Profile};
use nunatak_cores::view::Limits;
use nunatak_cores::{Abort, Approval, Party, rule};
use seed_engine::k::{self, K};
use seed_engine::name::Request;
use seed_engine::{fq, hash, wire};

const CHEATER: usize = 3;

/// The preparers, of which the first and the last sign.
type Three = [usize; 3];

fn signers(who: Three) -> u32 {
    set(&[who[0], CHEATER])
}

/// The point of a line at the cheater's number is a times its value at 0 plus b times its point at number from. The
/// pair (a, b), modulo q and in the small field.
fn weights(p: &Profile, from: usize) -> ((u32, u32), (u8, u8)) {
    let (b, e) = (ring::mul(CHEATER as u32 + 1, fq::inverse(from as u32 + 1)), p.small());
    let small = e.mul(CHEATER as u8 + 1, e.inverse(from as u8 + 1));
    ((ring::sub(1, b), b), (1 ^ small, small))
}

/// The cheater's share: b times each point in the string of number from.
fn stand_in(p: &Profile, up: &SetUp, pk: &[u8], string: &[u8], from: usize) -> Share {
    let renamed = |vectors: &[u8]| {
        let mut out = [&string[..GROUP_BYTES + 65], vectors].concat();
        out[GROUP_BYTES] = CHEATER as u8;
        hash::end("nunatak-cores/string", &mut out);
        take(p, &OWNER, (up, CHEATER), pk, &out).unwrap()
    };
    let read = renamed(&string[GROUP_BYTES + 65..string.len() - 64]);
    let ((s1, s2, [keys, sigmas, own], [bit_keys, bit_own]), ((_, b), (_, small))) =
        (read.opened(), weights(p, from));
    let mut out = packed(&scaled(&[s1.as_flattened(), s2.as_flattened()].concat(), b));
    own.iter().for_each(|x| wire::put_f(&mut out, x));
    bit_own.iter().for_each(|x| x.encode(&mut out));
    keys.iter().for_each(|x| wire::put_f(&mut out, &x.scale(b)));
    bit_keys.iter().for_each(|x| x.times(&K::embed(p.small(), small)).encode(&mut out));
    sigmas.iter().for_each(|x| wire::put_f(&mut out, &x.scale(b)));
    renamed(&out)
}

/// A batch of 64 attempts on true replies.
fn batch(w: &Holders, all: &mut [Party], who: Three) -> Seen {
    let order = Order { signers: signers(who), approvers: 0, attempts: vec![vec![None; 1 + w.p.stages]; 64] };
    let salt = |(j, x): (usize, &mut Party)| x.salt(&fixed("salt 0", j as u64), &[]).unwrap();
    let salts = all.iter_mut().enumerate().map(salt).map(|s| s.try_into().unwrap()).collect();
    let (kid, setup, body) = (w.group.kid, w.key(0).name, order.encode());
    let request = Request { kid, setup, preparers: set(&who), outsiders: 0, body, salts };
    let mut watch = Watch::new(&w.group, &w.terms, &request, &order, &[], &[]).unwrap();
    let join = |(j, x): (usize, &mut Party)| x.join(&fixed("masks 0", j as u64), &request.encode());
    let mut now: Vec<_> = all.iter_mut().enumerate().map(join).map(Result::unwrap).collect();
    loop {
        let replies = watch.round(&now).unwrap();
        if let Some(seen) = watch.seen(&w.group) {
            all.iter_mut().zip(&replies).for_each(|(x, r)| x.verdict(r).unwrap());
            return seen;
        }
        now = all.iter_mut().zip(&replies).map(|(x, r)| x.step(r).unwrap()).collect();
    }
}

/// What a release shows: the challenge, the sum at the nonce, and xi modulo 8.
struct Shown(Poly, Vec<u32>, Vec<u32>);

/// Attempt k. With moved, each reply is the sum of the messages less a multiple of the cheater's own points, under
/// which the tags of the honest signer fit. None if a public test on the replies fails.
fn attempt(
    w: &Holders,
    all: &mut [Party],
    (seen, k): (&Seen, usize),
    (who, from): (Three, usize),
    moved: bool,
) -> Result<Option<Shown>, Abort> {
    let (p, limits, e) = (&w.p, Limits::new(&w.group), w.p.small());
    let ((a, _), (small, _)) = if moved { weights(p, from) } else { ((0, 1), (0, 1)) };
    let (step, bit_step) = (
        ring::mul(a, fq::lagrange(set(&who), CHEATER)),
        K::embed(e, e.mul(small, e.lagrange(set(&who), CHEATER))),
    );
    let part =
        |i| all[2].item(&Name { batch: seen.digest, index: k * (1 + p.stages) + i }).unwrap().points.clone();
    let own: Vec<Vec<u32>> = (0..=p.stages).map(|i| scaled(&part(i), step)).collect();
    let (digits, mut shift) = (&all[2].attempt(&seen.digest, k).unwrap().w, Vec::new());
    for i in 0..24 {
        k::pack(&K::powers(e), e.m, &digits[i / 6], 24, 4 * (i % 6)).times(&bit_step).encode(&mut shift);
    }
    let approval = Approval::new(&w.group, b"", b"approved").unwrap();
    let mut ask = |to: &dyn Fn(usize) -> Vec<u8>| -> Result<Vec<Vec<u8>>, Abort> {
        Ok(vec![all[0].sign(&approval, &to(0))?, all[2].sign(&approval, &to(1))?])
    };
    let mut reply = xor(&[xor(&ask(&|_| entry(START, seen, k, &[]))?), shift]);
    let (mut view, mut sent) = (w.view(seen, k, b"approved", &reply), Vec::new());
    for s in 1..=p.stages + 1 {
        sent = ask(&|_| on(seen, k, &reply))?;
        let own = &own[s % (p.stages + 1)];
        reply = packed(&minus(&sum(&sent, own.len()), own));
        if !view.take(&limits, s, &reply)? {
            return ask(&|_| entry(CLOSE, seen, k, &[])).map(|_| None);
        }
    }
    let last = ask(&|i| on(seen, k, &[reply.clone(), tags(&sent, i)].concat()))?;
    let parts: Vec<_> =
        last.iter().map(|m| wire::take_values(m, 1280, p.release_bits().unwrap()).unwrap()).collect();
    let g = &seen.g.iter().find(|x| x.0 == k * (1 + p.stages)).unwrap().1;
    let low = (0..1280).map(|l| (parts[0][l] + parts[1][l] + 8 - u32::from(g[l])) % 8).collect();
    Ok(Some(Shown(view.c, sum(&sent, 1280), low)))
}

/// The sum at the nonce is xi + factor (c s1). Equations modulo 9 on polynomial i of s1, one for each place at which
/// all values of c s1 that fit xi modulo 8 have one residue. Near 0 and q each value counts as fitting.
fn equations(x: &Shown, factor: u32, i: usize) -> Vec<Vec<u8>> {
    let row = |l: usize| {
        let fits = |v: &i32| {
            let xi = ring::sub(x.1[256 * i + l], ring::mul(factor, ring::from_signed(*v)));
            xi % 8 == x.2[256 * i + l] || xi.min(Q - xi) < 1024
        };
        let found: Vec<u8> = (-196..=196).filter(fits).map(|v| v.rem_euclid(9) as u8).collect();
        let c = |j: usize| ring::centre(x.0[(256 + l - j) % 256]) * if j <= l { 1 } else { -1 };
        let one = found.first().filter(|&r| found.iter().all(|y| y == r))?;
        Some((0..256).map(|j| c(j).rem_euclid(9) as u8).chain([*one]).collect())
    };
    (0..256).filter_map(row).collect()
}

/// The solution modulo 9, read in [-4, 4].
fn solve(mut m: Vec<Vec<u8>>) -> Option<Vec<u32>> {
    for col in 0..256 {
        let pivot = (col..m.len()).find(|&r| !m[r][col].is_multiple_of(3))?;
        m.swap(col, pivot);
        let inverse = (1..9).find(|x| x * m[col][col] % 9 == 1).unwrap();
        let top: Vec<u8> = m[col].iter().map(|x| x * inverse % 9).collect();
        for row in m.iter_mut() {
            let times = 9 - row[col];
            row.iter_mut().zip(&top).for_each(|(x, y)| *x = (*x + times * y) % 9);
        }
        m[col] = top;
    }
    Some(m[..256].iter().map(|row| ring::from_signed((i32::from(row[256]) + 4) % 9 - 4)).collect())
}

/// One batch. The cheater holds the string of number from. The outcome from one, two and all releases.
fn play(form: Form, who: Three, from: usize, moved: bool) -> String {
    let p = Profile::row(form, 1, 4, 3).unwrap();
    let up = SetUp::new(&p, "swapped");
    let (pk, dealt) = strings(&p, &up, "swapped");
    let away = (0..4).find(|j| !who.contains(j)).unwrap();
    assert_eq!(take(&p, &OWNER, (&up, away), &pk, &dealt[CHEATER]).err(), Some(Abort::Order));
    let honest = |j: usize| take(&p, &OWNER, (&up, j), &pk, &dealt[j]).unwrap();
    let shares = [honest(who[0]), honest(who[1]), stand_in(&p, &up, &pk, &dealt[from], from)];
    let w = Holders::of(&shares, &up.keys);
    let start = |(x, j): (Share, usize)| Party::new(x, w.key(j)).unwrap();
    let mut all: Vec<Party> = shares.into_iter().zip(who).map(start).collect();
    all[2].leave_out(rule::TAGS);
    let (seen, mut shown) = (batch(&w, &mut all, who), Vec::new());
    for k in (0..64).filter(|&k| !seen.attempts[k].0) {
        match attempt(&w, &mut all, (&seen, k), (who, from), moved) {
            Ok(x) => shown.extend(x),
            Err(why) => return format!("refused ({why:?}) after {} releases", shown.len()),
        }
    }
    let factor =
        ring::mul(8, ring::sub(1, ring::mul(weights(&p, from).0.0, fq::lagrange(signers(who), CHEATER))));
    let after = |count: usize| {
        let one = |i| solve(shown[..count].iter().flat_map(|x| equations(x, factor, i)).collect());
        let s1 = (0..5).map(one).collect::<Option<Vec<_>>>();
        s1.map_or("too few equations", |s1| judge::key(&pk, Some(&s1.concat())))
    };
    let count = shown.len();
    format!("{count} releases; from one: {}; from two: {}; from all: {}", after(1), after(2), after(count))
}

#[test]
fn the_string_of_another_number() {
    let (none, first) = ("too few equations", [0, 1, CHEATER]);
    let nothing = |count| format!("{count} releases; from one: {none}; from two: {none}; from all: {none}");
    for (form, name, counts) in [(Form::Exact, "exact", [6, 9, 5]), (Form::Coarse, "coarse", [9, 12, 17])] {
        report(
            &format!("{name} form, the string of number 2, moved replies"),
            &play(form, first, 2, true),
            &format!("{} releases; from one: {none}; from two: key; from all: key", counts[0]),
        );
        report(
            &format!("{name} form, the string of number 0, moved replies"),
            &play(form, [1, 2, CHEATER], 0, true),
            &nothing(counts[1]),
        );
        report(
            &format!("control, {name} form, the string of number 2, the sums as replies"),
            &play(form, first, 2, false),
            "refused (Test) after 0 releases",
        );
        report(
            &format!("control, {name} form, its own string"),
            &play(form, first, CHEATER, true),
            &nothing(counts[2]),
        );
    }
}
