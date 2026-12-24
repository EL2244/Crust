//! Nunatak on cores, coarse form: all salts repeat, nobody is corrupt, and anyone reads the signatures.
#![cfg(feature = "cores")]
use attacks_nunatak::cores::Holders;
use attacks_nunatak::fit::Fit;
use attacks_nunatak::ring::{SET, centred, matrix_times, minus, quotient, whole_t};
use attacks_nunatak::{judge, linear, report};
use mldsa::Poly;
use mldsa::encode::sig_decode;
use mldsa::sample::challenge;
use nunatak_cores::profile::{Form, Profile};

fn holders(form: Form, f: usize, label: &str) -> Holders {
    Holders::generated(&Profile::row(form, f, 2 * f + 1, 3).unwrap(), label)
}

fn response(sig: &[u8]) -> (Vec<u32>, Poly) {
    let (mut z, mut h) = ([[0; 256]; 5], [[false; 256]; 6]);
    assert!(sig_decode(SET, sig, &mut z, &mut h));
    (z.as_flattened().to_vec(), challenge(SET, sig))
}

/// The signatures of two runs of one batch of 64 attempts, on two messages. All salts repeat, and the coordinator
/// has started again too, so it knows no earlier batch.
fn twice(w: &Holders, label: &str, new_masks: bool) -> Vec<[Option<Vec<u8>>; 2]> {
    let run = |message: &[u8], new: bool| {
        let mut asked = w.ask(64, label);
        asked.masks.iter_mut().for_each(|m| m[0] ^= u8::from(new));
        let (r, mut parties) = w.run(asked).unwrap();
        (0..64).map(|k| w.sign(&mut parties[w.p.f..], &r.seen, k, message)).collect::<Vec<_>>()
    };
    run(b"first", false).into_iter().zip(run(b"second", new_masks)).map(|(a, b)| [a, b]).collect()
}

#[test]
fn two_signatures_on_one_attempt_give_the_key_to_anyone() {
    let w = holders(Form::Coarse, 1, "public");
    let all: Vec<_> = linear::each(6, |b| twice(&w, &format!("public {b}"), false)).concat();
    let gives = |a: &[u8], b: &[u8]| {
        let ((z, c), (z2, c2)) = (response(a), response(b));
        judge::signs(w.group.pk(), &quotient(&z, &z2, 1, &c, &c2).unwrap())
    };
    let first: Vec<&Vec<u8>> = all.iter().flat_map(|x| &x[0]).collect();
    let pairs: Vec<bool> = all.iter().filter_map(|x| Some(gives(x[0].as_ref()?, x[1].as_ref()?))).collect();
    let apart = first.windows(2).take(8).filter(|x| gives(x[0], x[1])).count();
    let keys = pairs.iter().filter(|&&x| x).count();
    report(
        "all salts and masks repeat",
        &format!(
            "{} of {} attempts signed again, {keys} pairs gave the key; pairs on two attempts {apart} of 8",
            pairs.len(),
            first.len()
        ),
        "59 of 63 attempts signed again, 59 pairs gave the key; pairs on two attempts 0 of 8",
    );
}

/// With new masks z - z' is (c - c') s1 less the difference of two sums of T masks. A pair shows by its small
/// difference, and a fit over several pairs gives s1.
fn pairs_needed(f: usize, batches: usize, new_salts: bool) -> String {
    let w = holders(Form::Coarse, f, "pairs");
    let one = |b: usize| match new_salts {
        false => twice(&w, &format!("pairs {b}"), true),
        true => {
            let [x, y] = [0, 1].map(|i| twice(&w, &format!("apart {b} {i}"), true));
            x.into_iter().zip(y).map(|([a, _], [_, b])| [a, b]).collect()
        }
    };
    let all: Vec<_> = linear::each(batches, one).concat();
    let side = |i: usize| all.iter().flat_map(|x| &x[i]).map(|s| response(s)).collect::<Vec<_>>();
    let high = whole_t(w.group.pk(), &[0; 1536]);
    let (first, second, mut fit, mut count) = (side(0), side(1), Fit::new(5), 0);
    for (z, c) in &first {
        for (z2, c2) in &second {
            let gap = centred(&minus(z, z2));
            if gap.iter().all(|x| x.abs() < 1000) {
                fit.add(&centred(&minus(c, c2)), &gap.iter().map(|&x| f64::from(x)).collect::<Vec<f64>>());
                count += 1;
                let near = minus(&high, &matrix_times(w.group.matrix(), &fit.rounded()));
                if centred(&near).iter().all(|x| x.abs() <= 4100)
                    && judge::signs(w.group.pk(), &fit.rounded())
                {
                    return format!("key from {count} pairs");
                }
            }
        }
    }
    format!("no key from {count} pairs among {} and {} signatures", first.len(), second.len())
}

#[test]
fn pairs_of_signatures_with_new_masks() {
    report("salts repeat, new masks, T = 2", &pairs_needed(1, 6, false), "key from 14 pairs");
    report("new salts, T = 2", &pairs_needed(1, 1, true), "no key from 0 pairs among 9 and 10 signatures");
}

#[test]
#[ignore = "some minutes"]
fn pairs_of_signatures_with_new_masks_among_more_signers() {
    report("salts repeat, new masks, T = 3", &pairs_needed(2, 12, false), "key from 24 pairs");
    report("salts repeat, new masks, T = 5", &pairs_needed(4, 14, false), "key from 26 pairs");
}
