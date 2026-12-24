//! A false t under the true kid (specification, section 12), in setting B at 2 of 3 with three helpers. Only the
//! coordinator is corrupt. The hosts of the signers pass them the true data up to round 2 and a false t' in round 3:
//! one fixed t', or one that the coordinator names for each attempt. The locks then open on the claim
//! psi' - 16 c (t' - t), and the test reads this claim in place of psi'. So masks open on attempts that the true test
//! refuses. All honest signers must slip, and a corrupt signer would act as one that slips. The first test counts what
//! open masks show, and only the long one, on a named t', goes on to the key. Names are those of section 1 of the
//! proof file. Key generation, hand-off and signing are real, and batches are dealt.
#[path = "support/sides.rs"]
mod sides;
#[path = "support/store.rs"]
mod store;
use attacks_gyre_helped::algebra::{from_transform, solve};
use attacks_gyre_helped::judge::{NO_KEY, key, report};
use attacks_gyre_helped::world::{Keys, copy, hand_off, request};
use gyre_helped::field::{Q, add, centre, inverse, mul, of_signed, sub};
use gyre_helped::key::{N1, N2, Public, poly_of};
use gyre_helped::keygen::Committee;
use gyre_helped::public_test::{offset, response, test};
use gyre_helped::shows::apply;
use gyre_helped::sign::Signer;
use gyre_helped::wire::Abort;
use mldsa::Poly;
use mldsa::ring::{intt, ntt, product};
use sides::{Side, fit};
use store::{Opened, nothing, two_rounds};

const GAMMA2: u32 = 261888;

/// The t that a host passes its signer in round 3.
#[derive(Clone, Copy, PartialEq)]
enum Told {
    True,
    /// t1 2^13, as a host forms it that has kept the public key alone.
    Rebuilt,
    /// The t' that the coordinator names for this attempt, which moves the claim to the centre of its range.
    Named,
}

/// Each polynomial of v times the given transform.
fn times(by: &Poly, v: &[u32]) -> Vec<u32> {
    let one = |i: usize| {
        let mut p = poly_of(v, i);
        ntt(&mut p);
        p = product(by, &p);
        intt(&mut p);
        p
    };
    (0..v.len() / 256).flat_map(one).collect()
}

fn data(public: &Public, told: Told, o: &Opened) -> Public {
    let t: Vec<u32> = match told {
        Told::True => public.t().to_vec(),
        Told::Rebuilt => public.t1().as_flattened().iter().map(|&v| mul(v, 1 << 13)).collect(),
        Told::Named => {
            let gap: Vec<u32> = o.psi2.iter().map(|&v| sub(v, 16 * GAMMA2)).collect();
            let more = times(&o.c_hat.map(|c| inverse(mul(16, c))), &gap);
            (0..N2).map(|n| add(public.t()[n], more[n])).collect()
        }
    };
    Public::new(public.rho(), &t, &public.kid(), public.shape()).unwrap()
}

/// What an open mask shows. z gives 16 m' + u, and w1 = u - X modulo 16 then tells whether psi' + 16 c s2 has left the
/// range [o, o + q) of X. Where psi' lies near an end of this range, that is a *side*: coefficient n of c s2 lies above
/// or below a known threshold between -80 and 80. A mask that has stayed shut gives values out of range, and None.
fn sides_of(public: &Public, o: &Opened, d_low: &[u32], m: &[u32]) -> Option<Vec<(usize, f64, bool)>> {
    let z: Vec<u32> = response(&o.psi, m).iter().map(|&v| of_signed(v.into())).collect();
    let (az, ct, q) = (apply(&public.stock().a, &z), public.ct(&o.c_hat), i64::from(Q));
    let low: Vec<i64> =
        (0..N2).map(|n| centre(sub(o.psi2[n], mul(16, add(sub(az[n], ct[n]), GAMMA2))))).collect();
    let side = |n: usize| {
        let above = (i64::from(o.psi2[n]) - offset(d_low[n])).rem_euclid(q);
        let left = (low[n] - i64::from(o.w1[n]) - above - offset(d_low[n])).rem_euclid(16) != 0;
        if above < 16 * 80 {
            Some((n, -(above / 16) as f64 - 0.5, !left))
        } else {
            (q - above <= 16 * 80).then_some((n, ((q - above + 15) / 16) as f64 - 0.5, left))
        }
    };
    low.iter().all(|v| (-144..144).contains(v)).then(|| (0..N2).filter_map(side).collect())
}

/// What a batch of attempts leaves: the counts of the judge, and the sides for each polynomial of s2.
#[derive(Default)]
struct Seen {
    answered: usize,
    open: usize,
    refused: usize,
    wrong: usize,
    /// Sides that c s2 = 0 does not meet.
    beyond: usize,
    sides: [Vec<Side>; 6],
}

/// Batch number b, on signers that go on from a count of nonces of their own.
fn batch(keys: &Keys, told: [Told; 2], b: usize, groups: usize) -> Result<Seen, Abort> {
    let (public, mut batch) = (&keys.public, keys.dealt_batch(&format!("false t {b}"), groups));
    let a_s1 = apply(&public.stock().a, &keys.secret());
    let s2: Vec<u32> = (0..N2).map(|n| sub(public.t()[n], a_s1[n])).collect();
    let resumed = keys.holders.iter().map(|k| Signer::resume(copy(public, k), (b * groups) as u64));
    let (mut senders, mut signers) = (keys.senders(&mut batch), Vec::from_iter(resumed));
    let mut seen = Seen::default();
    for g in 0..groups {
        let request = request(&mut signers, g as u32, &[0, 1], 1, &[0, 1, 2]);
        let handed = hand_off(public, &batch, &mut senders, &mut signers, &request)?;
        let mut o = two_rounds(public, &handed, 0, &mut signers, nothing)?;
        let (theirs, d_low) = (data(public, told[0], &o), &handed.d_low[0][0]);
        let claim = o.session.sum_two(&theirs, &o.second)?.1;
        let three = o.session.claim_two(&theirs, &o.psi, &claim)?.0;
        let second = if told[1] == told[0] { &theirs } else { public };
        let replies = [signers[0].round3(&theirs, &three), signers[1].round3(second, &three)];
        let replies = match replies.into_iter().collect::<Result<Vec<_>, _>>() {
            Err(Abort::Failed) => continue,
            other => other?,
        };
        seen.answered += 1;
        let m = o.session.unlock(&replies)?;
        let Some(sides) = sides_of(public, &o, d_low, &m) else { continue };
        // The counts are the judge's.
        let (mut c, cs2) = (o.c_hat, times(&o.c_hat, &s2));
        intt(&mut c);
        seen.open += usize::from(m == batch.lanes[g][0].m);
        seen.refused += usize::from(!test(d_low, &o.w1, &o.psi, &o.psi2, &public.ct0(&o.c_hat)));
        for (n, threshold, above) in sides {
            seen.wrong += usize::from((centre(cs2[n]) as f64 > threshold) != above);
            seen.beyond += usize::from((0.0 > threshold) != above);
            seen.sides[n / 256].push(Side::new(&c, n % 256, threshold, above));
        }
    }
    Ok(seen)
}

fn generate() -> Keys {
    Keys::generate(&Committee::setting_b(3, 2, 3, 1, 1, 1).unwrap(), "false t")
}

#[test]
fn masks_open_on_attempts_that_the_true_test_refuses() {
    let keys = generate();
    let play = |told| match batch(&keys, told, 0, 400) {
        Err(e) => format!("refused ({e:?})"),
        Ok(s) => {
            let sides: usize = s.sides.iter().map(Vec::len).sum();
            let masks = format!(
                "{} answered, {} masks open, {} of them against the true test",
                s.answered, s.open, s.refused
            );
            format!("{masks}; {sides} sides, {} false, {} not met by zero", s.wrong, s.beyond)
        }
    };
    report("both signers on a rebuilt t, 400 attempts", &play([Told::Rebuilt; 2]), "refused (Rule)");
    report("both signers on a named t, 400 attempts", &play([Told::Named; 2]), "refused (Rule)");
    report("one signer on a rebuilt t, 400 attempts", &play([Told::Rebuilt, Told::True]), "refused (Rule)");
    report(
        "true t, 400 attempts",
        &play([Told::True; 2]),
        "67 answered, 67 masks open, 0 of them against the true test; 0 sides, 0 false, 0 not met by zero",
    );
}

/// s1 from t and five polynomials of s2, for a choice of five that makes it short.
fn from_s2(public: &Public, s2: &[i64]) -> Option<Vec<u32>> {
    let rest: Vec<u32> = (0..N2).map(|n| sub(public.t()[n], of_signed(s2[n]))).collect();
    let mut rest = [0, 1, 2, 3, 4, 5].map(|r| poly_of(&rest, r));
    rest.iter_mut().for_each(ntt);
    (0..6).find_map(|left| {
        let row =
            |r: usize, p: usize| (0..5).map(|i| public.stock().a.rows[r][i][p]).chain([rest[r][p]]).collect();
        let slot = |p: usize| solve((0..6).filter(|&r| r != left).map(|r| row(r, p)).collect(), 5);
        let slots: Vec<_> = (0..256).map(slot).collect::<Option<_>>()?;
        let s1 = from_transform(&Vec::from_iter((0..N1).map(|n| slots[n % 256][n / 256][0])));
        s1.iter().all(|&v| centre(v).abs() <= 4).then_some(s1)
    })
}

/// The named t at length, four batches of 256 groups side by side. A fit of the sides gives s2, and t then gives s1.
#[test]
#[ignore = "with the change it takes about 17 core-minutes"]
fn the_sides_give_the_key() {
    let (keys, mut all, mut batches) = (generate(), [(); 6].map(|_| Vec::new()), 0);
    for count in [8, 12, 14, 16, 18, 20].map(|n| n << 14) {
        let play = format!("both signers on a named t, {count} attempts");
        while batches * 256 < count {
            let turn: Result<Vec<_>, _> = std::thread::scope(|scope| {
                let keys = &keys;
                let run = |b| scope.spawn(move || batch(keys, [Told::Named; 2], b, 256));
                Vec::from_iter((batches..batches + 4).map(run))
                    .into_iter()
                    .map(|r| r.join().unwrap())
                    .collect()
            });
            let turn = match turn {
                Ok(turn) => turn,
                Err(e) => return report(&play, &format!("refused ({e:?})"), "refused (Rule)"),
            };
            turn.into_iter().for_each(|s| all.iter_mut().zip(s.sides).for_each(|(a, b)| a.extend(b)));
            batches += 4;
        }
        let s2: Vec<i64> = all.iter().flat_map(|s| fit(s)).collect();
        let verdict = from_s2(&keys.public, &s2).map_or(NO_KEY, |s1| key(keys.public.pk(), &s1));
        let sides: usize = all.iter().map(Vec::len).sum();
        report(&play, &format!("{sides} sides: {verdict}"), "refused (Rule)");
        if verdict != NO_KEY {
            return;
        }
    }
}
