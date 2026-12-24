//! A batch that is handed off under another key than the one that made it (specification, section 9). Three hosts help
//! for two keys at 2 of 3 in setting B, and only the coordinator is corrupt. The hosts run batches under the first key,
//! with its matrix A', and build the senders on their keys for the second, whose matrix is A. Tags and locks hold, so
//! each attempt that passes the test opens m and shows m' + c (A - A') s1, with m' on [-9, 8]. Key generation, batches,
//! hand-off and signing are real. Preparer holds one key from the batch to the sender, so the hosts of this play keep
//! batches apart from keys: they run the bare engine, and join the parts by from_parts of the feature testing.
#[path = "support/passes.rs"]
mod passes;
use attacks_gyre_helped::algebra::{from_transform, solve};
use attacks_gyre_helped::dealer::{Batch, round};
use attacks_gyre_helped::judge::{NO_KEY, key, report};
use attacks_gyre_helped::lock::APPROVED;
use attacks_gyre_helped::run;
use attacks_gyre_helped::world::{Keys, hand_off, request};
use gyre_helped::circuit::Attempts;
use gyre_helped::engine::Helper;
use gyre_helped::field::{add, of_signed, sub};
use gyre_helped::finish::Session;
use gyre_helped::hand_off::{Sender, shown};
use gyre_helped::key::{HelperKey, N2, SET, poly_of};
use gyre_helped::keygen::Committee;
use gyre_helped::pack::Geometry;
use gyre_helped::public_test::{response, w1_of};
use gyre_helped::shows::{Many, View, apply};
use gyre_helped::sign::{digits_of, formatted};
use harness::Meter;
use mldsa::ring::{Poly, ntt};
use passes::{Pass, common_factor};

const GROUPS: usize = 8;
const GAMMA2: i64 = 261888;

/// A batch under the key maker, and senders for it on the keys of signer, or None if the crate builds none.
fn prepared(maker: &Keys, signer: &Keys, number: u8) -> Option<(Batch, Vec<Sender>)> {
    let (geo, task, kid) = (Geometry::new(3, 1, 1).unwrap(), [number; 32], maker.public.kid());
    let helper = |key: &HelperKey| {
        let (a, view) = (key.me(), View::of(geo.to_points[key.me()].clone()));
        let parts = (0..GROUPS).map(|_| Attempts::for_key(view.clone(), &maker.public)).collect();
        Helper::new(&geo, a, key.peers().to_vec(), kid, task, &[a as u8; 32], Many::of(parts))
    };
    let mut helpers: Vec<_> = maker.helpers.iter().map(helper).collect();
    run::batch(&mut Meter::new(3).with_long_steps(), &geo, &mut helpers, &task).unwrap();
    let (rid, shape) = (helpers[0].rid(), helpers[0].shape());
    let outputs = |h: &mut Helper<Many<Attempts>>| -> Vec<_> {
        h.program_mut().unwrap().parts.iter_mut().map(|p| p.ready()).collect()
    };
    let groups: Vec<_> = helpers.iter_mut().map(outputs).collect();
    let shown = groups[0].iter().map(shown).collect();
    let senders = groups.into_iter().zip(&signer.helpers);
    let senders = senders.map(|(g, key)| Sender::from_parts(&signer.public, key.copy(), kid, rid, shape, g));
    Some((Batch { rid, groups: Vec::new(), lanes: Vec::new(), shown }, senders.collect::<Option<_>>()?))
}

/// Honest attempts under the second key, on batches of the first key if crossed is set. From the second pass on, the
/// coordinator tries to solve after each pass. It stops at the key, or at the given count of passes.
fn play(crossed: bool, count: usize) -> String {
    let c = Committee::setting_b(3, 2, 3, 1, 1, 1).unwrap();
    let (first, keys) = (Keys::generate(&c, "first key"), Keys::generate(&c, "second key"));
    let (public, mut signers, s) = (&keys.public, keys.signers(), [0, 1]);
    let (a, b, m) = (&public.stock().a, &first.public.stock().a, formatted(b"", APPROVED).unwrap());
    let (mut seen, mut attempts, mut signed) = (Vec::new(), 0, 0);
    for number in 0.. {
        let Some((batch, mut senders)) = prepared(if crossed { &first } else { &keys }, &keys, number) else {
            return "no sender is built".into();
        };
        for g in 0..GROUPS as u32 {
            let request = request(&mut signers, g, &s, 1, &[0, 1, 2]);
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
            // By Lemma 3 of the proof file, A' y - c s2 = 2 gamma2 w1 + v - m', and z = y + c s1.
            let (w1, ct, bz) = (w1_of(&handed.d_low[0][0], &digits_of(&e)), public.ct(&c), apply(b, &z));
            let u = |n: usize| {
                let high = i64::from(w1[n]);
                let plain = (i64::from(psi2[n]) + high) / 16 - GAMMA2 + 2 * GAMMA2 * high;
                add(sub(of_signed(plain), bz[n]), ct[n])
            };
            let u: Vec<u32> = (0..N2).map(u).collect();
            let mut shown = [0, 1, 2, 3, 4, 5].map(|r| poly_of(&u, r));
            shown.iter_mut().for_each(ntt);
            seen.push(Pass { c, shown });
            if seen.len() >= 2 {
                // Five rows of w fix s1, slot by slot.
                let w = common_factor(&seen);
                let row = |(r, w): &(usize, Poly), p: usize| {
                    (0..5).map(|i| sub(a.rows[*r][i][p], b.rows[*r][i][p])).chain([w[p]]).collect()
                };
                let slot = |p: usize| solve(w.iter().map(|x| row(x, p)).collect(), 5);
                let verdict = (0..256).map(slot).collect::<Option<Vec<_>>>().map_or(NO_KEY, |s| {
                    key(
                        public.pk(),
                        &from_transform(&Vec::from_iter((0..1280).map(|n| s[n % 256][n / 256][0]))),
                    )
                });
                if verdict != NO_KEY || seen.len() == count {
                    return format!(
                        "{} passes in {attempts} attempts, {signed} signed: {verdict}",
                        seen.len()
                    );
                }
            }
        }
    }
    unreachable!()
}

#[test]
fn batches_of_another_key() {
    report("batches of the first key", &play(true, 20), "no sender is built");
}

#[test]
fn batches_of_the_own_key() {
    let run = play(false, 2);
    report("batches of the second key", run.split(':').next().unwrap(), "2 passes in 13 attempts, 2 signed");
}
