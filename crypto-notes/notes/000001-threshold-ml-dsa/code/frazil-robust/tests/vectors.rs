//! Keys, signatures and the hashes of all messages on fixed seeds, in calm and beside lies.
mod common;

use common::{Lie, World, both, in_bodies, last, once};
use frazil_robust::letter::{ACCOUNT, ANSWER, DISPUTE, LIST, NEXT, QUESTION, STEP, SUMS};
use frazil_robust::{Profile, letter};
use harness::{Meter, Vectors, seed::Seeds};
use seed_engine::firm::claims::{SIGNATURE_BYTES, Signer, Tag};
use seed_engine::hash;
use seed_engine::keys::Long;

#[test]
fn signatures() {
    let mut v = Vectors::open(
        concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/runs.txt"),
        "Runs. Long values are digests.",
    );
    for p in (1..9).filter_map(Profile::robust) {
        v.text(&format!("profile {}", p.f), &format!("{:?} {} {}", p.panels, p.digits, p.level));
    }
    for (name, f, out, long, lie) in [
        ("calm 4", 1, 0, Long::Aes, None),
        ("folds 4", 1, 1, Long::Keccak, None),
        ("folds 7", 2, 1, Long::Aes, None),
        ("coin 4", 1, 0, Long::Keccak, Some(once(1, LIST, 1, 3))),
        ("release 7", 2, 0, Long::Aes, Some(once(1, NEXT, 2, 5))),
        ("response 4", 1, 0, Long::Aes, Some(in_bodies(1, 400))),
        ("sketch 4", 1, 0, Long::Aes, Some(both(once(1, NEXT, 2, 5), once(1, DISPUTE, 1, 3)))),
        ("terms 4", 1, 0, Long::Aes, Some(above_zero(in_bodies(1, 32 + 40)))),
        ("batch 4", 1, 0, Long::Aes, Some(once(1, STEP, 9, 9))),
        ("audit 4", 1, 0, Long::Aes, Some(once(1, SUMS, 1, 700))),
    ] {
        let mut m = Meter::new(3 * f + 1).with_transcript();
        let mut w = World::made(&mut m, f, long, Seeds::Fixed("vectors")).small(5);
        w.short = name != "calm 4";
        w.choose(|c| c.preparers >>= out);
        w.lie = lie;
        v.bytes(&format!("{name} kid"), &w.parties[0].group().kid);
        for i in 0..2 {
            v.digest(&format!("{name} signature {i}"), &w.sign(&mut m, b"context", b"message").unwrap());
        }
        assert!(name != "terms 4" || w.coordinator.counts().disputes == 1);
        v.bytes(&format!("{name} active"), &w.coordinator.active().to_le_bytes());
        v.bytes(&format!("{name} transcript"), &m.transcript());
    }
    v.finish();
}

/// The same lie, in a run whose disputes stand on opened bodies.
fn above_zero(lie: Lie) -> Lie {
    both(lie, Box::new(|_, _, body, _| assert!(last(body).0 != DISPUTE || last(body).1[10] > 0)))
}

/// Holder 1 changes one bit of a step, then this bit of two bytes of its claims on a row, and of the first on a sum.
fn to_a_lane((count, at): (usize, isize), on_row: [usize; 2], bit: u8) -> Lie {
    let claims: Lie = Box::new(move |j, _, body, answer| {
        if let (1, (QUESTION, asked), Some(x)) = (j, last(body), answer) {
            match asked[0] {
                4 => on_row.iter().for_each(|&i| x[i] ^= 1 << bit),
                2 => x[0] ^= 1 << bit,
                _ => {}
            }
        }
    });
    both(once(1, STEP, count, at), claims)
}

#[test]
fn cases_on_lanes() {
    let head = "Searches that end in accounts on a lane, each in a first batch as in the run batch 4 of runs.txt. Holder 1 changes\n\
                bit 0 of one byte of a step (count and place), and then the named bit of two bytes of its claims on the row and\n\
                of the first byte on a sum. Rows hold the questions and calls for accounts to holder 0, the case, and the digest\n\
                of all messages of the batch. Then holder 0 is called for its value on the first tail alone, signed anew by its\n\
                prover: under the case, and under the case with a higher number of its wire, where another basic wire lies.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/lanes.txt"), head);
    let seeds = Seeds::Fixed("vectors");
    for (name, step, on_row, bit, origin, higher) in [
        ("drawn bit", (8, 9), [15, 16], 0, [0, 0], 4),
        ("value modulo 2^12", (2, 20_000), [1, 13], 3, [0, 12], 2),
        ("low bit", (12, 9), [2, 3], 0, [1, 17], 2),
    ] {
        let mut w = World::made(&mut Meter::new(4), 1, Long::Aes, seeds).small(5);
        (w.short, w.lie) = (true, Some(to_a_lane(step, on_row, bit)));
        let (mut m, (calls, called)) = (Meter::new(4).with_transcript(), std::sync::mpsc::channel());
        m.tamper(move |hop, b| {
            let parts = letter::open(&b).ok().filter(|_| hop.party == 0 && !hop.from_party);
            parts.unwrap_or_default().into_iter().for_each(|x| calls.send(x).unwrap());
            Some(b)
        });
        w.batch(&mut m);
        v.text(&format!("{name} lie"), &format!("step {step:?} row {on_row:?} bit {bit}"));
        let mut call = None;
        for (k, (kind, body)) in called.try_iter().filter(|x| x.0 >= ACCOUNT).enumerate() {
            if kind == ANSWER {
                call = Some(letter::split(&body[1..], body[0] as usize + 2).unwrap());
            } else {
                v.bytes(&format!("{name} part {k}, kind {kind}"), &body);
            }
        }
        let (call, group) = (call.unwrap(), w.parties[0].group().clone());
        let (case, tail) = (&call[0], &call[2][..call[2].len() - SIGNATURE_BYTES]);
        let row = case.len() - 40;
        assert!(
            case[0] == 6 && case[row] == 2 && [case[row + 9], case[row + 23]] == origin && call[1].is_empty()
        );
        v.bytes(&format!("{name} case"), case);
        v.bytes(&format!("{name} active"), &w.coordinator.active().to_le_bytes());
        v.bytes(&format!("{name} transcript"), &m.transcript());
        v.bytes(&format!("{name} tail with no signature"), tail);
        let mut ask = |case: &[u8], number| {
            let (kid, j, len) = (&group.kid, tail[0] as usize, (case.len() as u32).to_le_bytes());
            let on = hash::digest("seed-engine/firm-summary", &[kid, &len, case, tail]);
            let signer = Signer::new(&seeds.get("claims", j, 0), j, &[1; 64]).unwrap().0;
            let context = [&b"frazil-robust/claim"[..], &group.setup].concat();
            let signature = signer.under(&context).sign(kid, Tag::Summary, &on, &[]);
            let body = letter::join(&[case.to_vec(), vec![], [tail, &signature].concat()]);
            w.parties[0].answer(number, &mut None, &letter::seal(&[(ANSWER, [vec![1], body].concat())]))
        };
        v.bytes(&format!("{name} value"), &ask(case, 1 << 20).unwrap());
        let mut other = case.to_vec();
        other[row + 1] += higher;
        v.text(&format!("{name} number plus {higher}"), &format!("{:?}", ask(&other, 1 << 21).unwrap_err()));
    }
    v.finish();
}

/// A false pad, whose key opens.
#[cfg(feature = "lab")]
#[test]
fn a_pair_and_its_certificate() {
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/pair.txt"), "One run under lab.");
    let mut m = Meter::new(4).with_transcript();
    let mut w = World::made(&mut m, 1, Long::Aes, Seeds::Fixed("vectors")).small(5);
    (w.short, w.lie) = (true, Some(common::other_key(2)));
    w.choose(|c| c.certify = true);
    v.digest("signature", &w.sign(&mut m, b"context", b"message").unwrap());
    v.digest("certificate", &w.coordinator.certificates()[0].1);
    v.bytes("transcript", &m.transcript());
    v.finish();
}
