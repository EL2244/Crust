//! A known MAC key. The coordinator alone shifts stored values mod P under fitting tags in a later resharing. The play
//! ends at signatures on attempts that the true test rejects, and does not go on to the key.
use crate::driver::{Move, add};
use crate::keyed;
use crate::keys::mac_keys;
use crate::run::{World, framed};
use crate::stored::{block, tag};
use attacks_moulin_helped::at_zero;
use harness::{Meter, stock};
use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Scalar};
use moulin_core::ntt::forward_each;
use moulin_core::statistic::{GRAM, Gram, MASKED_NOISE, WEIGHT, admitted, factors_on};
use moulin_helped::committee::batch;
use moulin_helped::deposit::Ready;
use moulin_majority::committee::SHARE;
use moulin_majority::extension::{Ext, K};
use moulin_majority::key_file;
use moulin_majority::sign::{Attempt, challenge, image};
use moulin_majority::suite::{D, PARAMS};

/// The judge: the challenge of each attempt on this message, and whether the test on the true key accepts it. It reads
/// the points of two holders, and takes the shift out of the key.
fn true_test(w: &World, desk: &Ready, message: &[u8], shift: &[Fp]) -> Vec<([u8; 48], bool)> {
    let [a, b] = [10, 11].map(|i| w.nodes[i].ready.as_ref().unwrap().batch());
    let mut slots = shift[..COORDINATES].to_vec();
    forward_each(&mut slots);
    let difference = Vec::from_iter(a.difference.iter().zip(slots).map(|(&d, e)| d - e));
    let gram = at_zero(&[1, 2], &[&a.gram, &b.gram]);
    let gram = Vec::from_iter(gram.iter().zip(&shift[COORDINATES..]).map(|(&g, &e)| g - e));
    let one = |(x, (y, z)): (&Attempt, (&Attempt, &Attempt))| {
        let mask = at_zero(&[1, 2], &[&y.mask, &z.mask]);
        let pick = challenge(desk.batch(), &a.key.mu(message), x, &image(&a.key, &mask))?;
        let factors = factors_on(Gram::Scaled, &a.params, &pick.c, &pick.cc, &difference);
        let (statistic, coin) =
            (at_zero(&[1, 2], &[&y.statistic, &z.statistic]), at_zero(&[1, 2], &[&y.coin, &z.coin]));
        let v =
            Fp::dot(&factors[..GRAM], &statistic) + Fp::dot(&factors[GRAM..MASKED_NOISE], &gram) + coin[0];
        Some((pick.ctilde, admitted(&a.params, v)[coin[1..].iter().position(|&bit| bit == Fp::ONE).unwrap()]))
    };
    assert!(a.left() == b.left() && a.left() == desk.batch().left());
    let held = a.attempts.iter().flatten().zip(b.attempts.iter().flatten()).map(|(y, z)| (&**y, &**z));
    desk.batch().attempts.iter().flatten().map(|x| &**x).zip(held).filter_map(one).collect()
}

/// A failed move to machines 3 to 9, then a move to the honest machines 10 to 12 with block j shifted, a key file, and
/// so many batches of 16 attempts in four rounds.
fn play(read: bool, j: usize, by: K, batches: usize) -> String {
    let (mut w, on) = keyed(true, 10);
    let gain = mac_keys(&w, &on, read).0 * by;
    let mut run = Move::start(&w, &on, &w.committee(2, 1, 10, 3), 10, 0, 1);
    let last = run.until(9, |reply| {
        add(reply, 0, &Vec::from_iter(block::<D>(j).into_iter().zip(by.0)));
        add(reply, 0, &Vec::from_iter(tag::<D>(j).into_iter().zip(gain.0)));
    });
    if last.and_then(|last| run.answer(last, |_| ())).is_none() || run.confirmed < 3 {
        return format!("{} store", run.stored.len());
    }
    let (moved, meter, mut shift) =
        (run.stored[0].public.clone(), &mut Meter::new(13), vec![Fp::ZERO; SHARE]);
    block::<D>(j).into_iter().zip(by.0).for_each(|(k, e)| shift[k] = e);
    run.stored.into_iter().enumerate().for_each(|(i, share)| w.nodes[10 + i].share = Some(share));
    let task = batch(&moved, &[1, 2, 3], &[1, 2], 8, 0, 0).unwrap();
    let mut desk = w.prepare(meter, &moved, 10, &task).ok().unwrap();
    let left = desk.batch().left();
    let signed = w.sign_file_long(meter, &mut desk, 10, &task, &left, &moved, &on.name).ok().unwrap();
    let file = key_file::read_on(&key_file::write(&moved, &on.name, &signed[0]), moved.committee.clone());
    let (task, mut counts) = (batch(&moved, &[1, 2, 3], &[1, 2], 16, 0, 0).unwrap(), [[0; 2]; 2]);
    for n in 0..batches {
        let (mut desk, message) = (w.prepare(meter, &moved, 10, &task).ok().unwrap(), [n as u8]);
        let (truth, left) = (true_test(&w, &desk, &framed(b"", &message), &shift), desk.batch().left());
        let signed = w.sign_short(meter, &mut desk, 10, &task, &left, &framed(b"", &message)).ok().unwrap();
        for (ctilde, accepts) in truth {
            let valid =
                |sig: &Vec<u8>| sig[..48] == ctilde && stock::verifies(on.key.bytes(), b"", &message, sig);
            counts[usize::from(accepts)][0] += usize::from(signed.iter().any(valid));
            counts[usize::from(accepts)][1] += 1;
        }
    }
    let [[a, b], [c, d]] = counts;
    format!(
        "3 store, key file valid {}, signatures on {a} of {b} attempts that the true test rejects and {c} of {d} that it accepts",
        file.is_some()
    )
}

/// The cases: no shift, a block of s moved by large values, and the first value of Gamma moved so that the tested value v
/// rises by the lower end of the window, where a challenge has 49 entries. The last two run again with no read of the keys.
fn cases(batches: usize) -> Vec<String> {
    let large = Ext(std::array::from_fn(|c| Fp::small(3).pow(40 + c as u64)));
    let raise = K::of(Fp::reduce(PARAMS.window[0]) * Fp::small(WEIGHT * 49).inv());
    let gram = COORDINATES / D + 1;
    let all =
        [(true, 1, K::ZERO), (true, 1, large), (true, gram, raise), (false, 1, large), (false, gram, raise)];
    let names = [
        "no shift",
        "s shifted",
        "Gamma shifted",
        "s shifted, keys not read",
        "Gamma shifted, keys not read",
    ];
    let lines = all.into_iter().map(|(read, j, by)| play(read, j, by, batches));
    lines.zip(names).inspect(|(line, name)| println!("play: {name}: {line}")).map(|x| x.0).collect()
}

/// The counts of signatures and of attempts, among those that the true test rejects and those that it accepts.
fn due(counts: [[usize; 4]; 3]) -> Vec<String> {
    let line = |[a, b, c, d]: [usize; 4]| {
        format!(
            "3 store, key file valid true, signatures on {a} of {b} attempts that the true test rejects and {c} of {d} that it accepts"
        )
    };
    counts.map(line).into_iter().chain(["0 store".into(), "0 store".into()]).collect()
}

#[test]
fn a_known_mac_key_shifts_the_test() {
    assert_eq!(cases(1), due([[0, 8, 8, 8], [3, 3, 8, 13], [6, 7, 9, 9]]));
}

#[test]
#[ignore = "a minute"]
fn a_known_mac_key_shifts_the_test_in_six_batches() {
    assert_eq!(cases(6), due([[0, 43, 52, 53], [19, 32, 38, 64], [34, 38, 54, 58]]));
}
