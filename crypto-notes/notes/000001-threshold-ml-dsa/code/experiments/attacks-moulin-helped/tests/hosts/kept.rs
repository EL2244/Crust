//! What a later read of an honest machine shows (specification, sections 1 and 3).
use crate::four::{cut, over, pad, phase, plus, prepared};
use crate::run::framed;
use crate::world::World;
use crate::{layer, recorded, upto};
use attacks_moulin_helped::{at_zero, forges};
use mldsa::encode::sig_decode;
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::fips::{Challenge, LEN_L};
use moulin_core::hash::Digest;
use moulin_core::pack::{Vector, read_values};
use moulin_core::shamir::{lagrange, numbers};
use moulin_helped::committee::batch;
use moulin_helped::deposit::term_counts;
use moulin_majority::committee::{SHARE, Task};
use moulin_majority::sign::image;

/// Signers 2 to T are corrupt, and f is T - 1. The signers sign in four rounds. Then the adversary reads one vector in
/// the memory of helper T + 1, its share of a nonce. This read lies outside the bound f. It gives, for the nonce of the
/// signature and for another one, whether the helper's share of s1 and a forgery follow.
fn nonce_share([t, f, n]: [usize; 3], sealed: bool) -> [[bool; 2]; 2] {
    let w = recorded([t, f, n], sealed);
    let task = batch(&w.on, &upto(n), &upto(t), 4, 0, 0).unwrap();
    let (_, mut desk, _, mut held) = prepared(&w, &task);
    let (left, m) = (desk.ready.batch().left(), framed(b"", b"approved"));
    let mask = |ready: &moulin_helped::deposit::Ready, a: u8| {
        ready.batch().attempts[a as usize].as_ref().map(|a| a.mask[..LEN_L].to_vec())
    };
    let own =
        Vec::from_iter(held[1..t].iter().map(|ready| Vec::from_iter(left.iter().map(|&a| mask(ready, a)))));
    let run = |&a: &u8| (a, phase(&mut desk, &upto(n), &mut held[..t], &[a], &m));
    let (a, signed) = left.iter().map(run).find(|(_, phase)| !phase.signatures.is_empty()).unwrap();
    assert!(mask(&held[0], a).is_none() && left.last() != Some(&a), "a signer erases what it has spent");
    let (mut z, mut h) = ([[0; 256]; 5], [[false; 256]; 6]);
    assert!(sig_decode(mldsa::Set::MlDsa65, &signed.signatures[0], &mut z, &mut h));
    let pick = desk.pick(a, &m, &cut(1, 1, &signed.replies[0]).1).unwrap();
    // The polynomial of the response has degree f. Its value at 0 is public, and the cheaters hold f points.
    let z = Vec::from_iter(z.as_flattened().iter().map(|&x| Fq::reduce(x.into())));
    let offset = Vec::from_iter(pick.offset().into_iter().map(Fq::from_i64));
    let mut rows = vec![plus(&plus(&z, &offset, -1), &desk.public[a as usize].as_ref().unwrap()[1], -1)];
    let (c, k) = (Challenge::of(&pick.c), left.iter().position(|&x| x == a).unwrap());
    rows.extend(
        (1..t).map(|j| plus(own[j - 1][k].as_ref().unwrap(), &c.times(&w.shares[j].mod_q[..LEN_L]), 1)),
    );
    let points = Vec::from_iter([0].into_iter().chain(2..=t as u8));
    let weights = lagrange(&numbers::<Fq>(&points), Fq::from_i64(t as i64 + 1));
    let at = Vec::from_iter(
        (0..LEN_L).map(|i| rows.iter().zip(&weights).fold(Fq::ZERO, |s, (r, &x)| s + x * r[i])),
    );
    [a, *left.last().unwrap()].map(|read| {
        let share = over(&plus(&at, &mask(&held[t], read).unwrap(), -1), &pick.c);
        let rows = Vec::from_iter(w.shares[1..t].iter().map(|s| &s.mod_q[..LEN_L]).chain([&share[..]]));
        [share == w.shares[t].mod_q[..LEN_L], forges(&w.on, &at_zero(&upto(t + 1)[1..], &rows))]
    })
}

#[test]
fn a_share_of_a_spent_nonce_is_a_share_of_the_key() {
    for (shape, sealed) in [([2, 1, 3], true), ([2, 1, 3], false), ([3, 2, 5], true)] {
        let got = nonce_share(shape, sealed);
        println!(
            "play: {shape:?}, {}: share of s1 and forgery, on this nonce and another: {got:?}",
            layer(sealed)
        );
        assert_eq!(got, [[true; 2], [false; 2]]);
    }
}

#[test]
fn a_helper_keeps_its_key_share_and_pair_keys_in_the_batch() {
    let w = recorded([2, 1, 3], true);
    let held = prepared(&w, &batch(&w.on, &[1, 2, 3], &[1, 2], 4, 0, 0).unwrap()).3;
    let (kept, share) = (held[2].batch(), &w.shares[2]);
    assert!(kept.s1[..] == share.mod_q[..LEN_L] && kept.gram[..] == share.mod_p[SHARE - 128..SHARE]);
    assert!(kept.ch.pair_keys[..] == share.pair_keys[..]);
}

/// A message of the sender less the streams that the disk of one place gives: all if it is the sender's, and else one.
fn less<F: Scalar>(
    w: &World,
    task: &Task,
    [sender, disk]: [usize; 2],
    over: &[usize],
    on: &Digest,
    x: &[F],
) -> Vec<F> {
    let (pair, count) = ([sender, disk], x.len());
    if sender == disk {
        plus(x, &pad(w, task, disk, over, on, count), -1)
    } else {
        plus(x, &pad(w, task, disk, &pair, on, count), 1)
    }
}

/// At 3 of 5 no party is corrupt. The streams of one disk come off the recorded term of helper 4, and those of one disk
/// off the first message of signer 1. The share of Gamma of helper 4 then gives one coefficient of its erased share of
/// the MAC key, times its weight, and so its shares of E + r and of the cells. The control gets this share of Gamma
/// too. It gives how many values are right, of how many, and whether the message shows the share of the commitment.
fn unpadded(sealed: bool, disks: [[usize; 2]; 2]) -> [(usize, usize, bool); 2] {
    let w = recorded([3, 2, 5], sealed);
    let task = batch(&w.on, &upto(5), &[1, 2, 3], 4, 0, 0).unwrap();
    let (_, mut desk, last, mut held) = prepared(&w, &task);
    let ([count, _], all) = (term_counts(4, 3), [0, 1, 2, 3, 4]);
    let term = read_values::<Fp>(&last[3].as_ref().unwrap()[..Vector::values(count).len()]);
    let (left, m) = (desk.ready.batch().left(), framed(b"", b"approved"));
    let due = image(&w.on.key, &held[0].batch().attempts[left[0] as usize].as_ref().unwrap().mask);
    let run = phase(&mut desk, &upto(5), &mut held[..3], &left[..1], &m);
    let context = desk.contexts(&left[..1], &m, &cut(1, 1, &run.replies[0]).1)[0];
    let weight: Fq = task.group.weight(&all[..3], 0);
    disks.map(|[helper, signer]| {
        let term = less(&w, &task, [3, helper], &all, &desk.ready.deposit_context(), &term);
        // The weight of the helper cancels, since it stands in each product.
        let key = term[0] * w.shares[3].mod_p[SHARE - 128].inv();
        let (mut right, mut values) = (0, 0);
        for (a, attempt) in held[3].batch().attempts.iter().enumerate() {
            let row = &term[512 + (count - 512) / 4 * a + 256..][..121];
            let coin = attempt.iter().flat_map(|attempt| attempt.coin.iter());
            coin.zip(row)
                .for_each(|(&x, &y)| (right, values) = (right + usize::from(x * key == y), values + 1));
        }
        let bare = less(&w, &task, [0, signer], &all[..3], &context, &cut(1, 1, &run.sent[0][0]).1);
        (right, values, bare.iter().zip(due.iter()).all(|(&x, &y)| x == weight * y))
    })
}

#[test]
fn a_read_of_a_disk_removes_its_pads() {
    for sealed in [false, true] {
        let got = unpadded(sealed, [[3, 0], [4, 1]]);
        for (disk, (right, all, shows)) in ["the sender's disk", "another disk"].iter().zip(got) {
            println!(
                "play: {}, {disk}: {right} of {all} values of helper 4, signer 1's share of w: {shows}",
                layer(sealed)
            );
        }
        assert_eq!(got, [(484, 484, true), (0, 484, false)]);
    }
}
