//! Nunatak on cores, sealed form, on a generated key: bytes that repeat. Nobody is corrupt, and the coordinator plays
//! a recorded batch again at the signers.
#![cfg(feature = "cores")]
#[allow(dead_code)]
#[path = "../../../nunatak-cores/tests/common/mod.rs"]
mod common;

use attacks_nunatak::cores::{Holders, Rounds, entry, sum};
use attacks_nunatak::ring::{SET, quotient};
use attacks_nunatak::{judge, report};
use harness::{Meter, seed::Seeds};
use nunatak_cores::batch::Watch;
use nunatak_cores::items::{Order, Seen};
use nunatak_cores::party::CLOSE;
use nunatak_cores::profile::{Form, Profile};
use nunatak_cores::{Abort, Approval, Party};
use seed_engine::keys::Long;
use seed_engine::name::Request;
use seed_engine::sealed::{Process, load};

/// A sealed key with its holders, and the record of a batch on the bytes zero.
struct Played {
    w: Holders,
    parties: Vec<Party>,
    request: Vec<u8>,
    replies: Rounds,
    seen: Seen,
}

fn played(form: Form, attempts: usize) -> Played {
    let p = Profile::row(form, 2, 5, 3).unwrap().with_seals();
    let seeds = Seeds::Fixed("attacks-nunatak/cores/sealed");
    let world = common::World::generated(&mut Meter::new(5), &p, Long::Aes, seeds).unwrap();
    let (group, terms, mut parties) = (world.parties[0].group().clone(), world.terms, world.parties);
    let stored = |x: &Party| (x.secrets().0.encode().to_vec(), x.secrets().1.encode().to_vec());
    let (shares, keys) = parties.iter().map(stored).unzip();
    let w = Holders { p, terms, shares, keys, group };
    let mut parties: Vec<Party> = parties.drain(..).map(|x| restarted(&w, x.secrets().0.me())).collect();
    let order = Order { signers: 0b11100, approvers: 0, attempts: vec![vec![None; 4]; attempts] };
    let salts = parties.iter_mut().map(|x| x.salt(&[1; 64], &[]).unwrap().try_into().unwrap()).collect();
    let (kid, setup, body) = (w.group.kid, world.setup, order.encode());
    let request = Request { kid, setup, preparers: 0b11111, outsiders: 0, body, salts };
    let mut watch = Watch::new(&w.group, &terms, &request, &order, &[], &[]).unwrap();
    let mut now: Vec<_> = parties.iter_mut().map(|x| x.join(&[0; 48], &request.encode()).unwrap()).collect();
    let mut replies = vec![watch.round(&now).unwrap()];
    while !parties[0].waits_for_verdict() {
        now = parties.iter_mut().zip(replies.last().unwrap()).map(|(x, r)| x.step(r).unwrap()).collect();
        replies.push(watch.round(&now).unwrap());
    }
    parties.iter_mut().zip(replies.last().unwrap()).for_each(|(x, r)| x.verdict(r).unwrap());
    let seen = watch.seen(&w.group).unwrap();
    Played { w, parties, request: request.encode(), replies, seen }
}

/// A new process of holder j on its stores.
fn restarted(w: &Holders, j: usize) -> Party {
    let keys = load(&w.keys[j], &mut Process::new(&common::sealed::BUILD)).unwrap();
    let mut x = Party::new(w.share(j), keys).unwrap();
    x.admit_sets(&[0b11100]);
    x
}

impl Played {
    /// Holder j, which has drawn a salt, takes the recorded request and replies, on other bytes for masks.
    fn again(&self, j: usize, x: &mut Party) -> Result<(), Abort> {
        x.join(&[1; 48], &self.request)?;
        let (last, rounds) = self.replies.split_last().unwrap();
        rounds.iter().try_for_each(|r| x.step(&r[j]).map(|_| ()))?;
        x.verdict(&last[j])
    }
}

/// Each signer runs in one process, and its source is constant.
#[test]
fn a_constant_source_in_single_processes() {
    for form in [Form::Exact, Form::Coarse] {
        let mut run = played(form, 2);
        let (mut signers, w, seen) = (run.parties.split_off(2), &run.w, &run.seen);
        let k = seen.attempts.iter().position(|a| !a.0).unwrap();
        let (view, one) = w.lead(&mut signers, seen, k, b"approved", None).unwrap();
        // The coordinator closes both attempts and lists all items as spent, so that no name is left in memory.
        let approval = Approval::new(&w.group, b"", b"approved").unwrap();
        let dropped: Vec<u8> = (0..8).flat_map(|i| [&seen.digest[..8], &[i, 0]].concat()).collect();
        let again = |(x, j): (&mut Party, usize)| {
            x.sign(&approval, &[0, 1].map(|k| entry(CLOSE, seen, k, &[])).concat())?;
            x.salt(&[1; 64], &dropped)?;
            run.again(j, x)
        };
        let outcome = match signers.iter_mut().zip(2..).try_for_each(again) {
            Err(why) => format!("the old request is refused ({why:?})"),
            Ok(()) => {
                let mut top = view.top.clone();
                top[0] ^= 1;
                let (other, two) = w.lead(&mut signers, seen, k, b"approved", Some(&top)).unwrap();
                let s1 = quotient(&sum(&one[4], 1280), &sum(&two[4], 1280), 8, &view.c, &other.c);
                format!("{} after one resumption", judge::key(w.group.pk(), s1.as_deref()))
            }
        };
        report(&format!("{form:?}, 3 of 5"), &outcome, "the old request is refused (Order)");
    }
}

/// All signers restart on their old 64 bytes and sign another message. Masks follow from the own key and the name, so
/// two signatures on one attempt differ by (c - c') s1.
#[test]
fn all_signers_restart_on_the_same_bytes() {
    let mut run = played(Form::Coarse, 32);
    let mut signers = run.parties.split_off(2);
    let first: Vec<_> = (0..32).map(|k| run.w.sign(&mut signers, &run.seen, k, b"first")).collect();
    let with = |last: u8| -> Result<&str, Abort> {
        let mut signers: Vec<Party> = (2..5).map(|j| restarted(&run.w, j)).collect();
        for (x, j) in signers.iter_mut().zip(2..) {
            x.salt(&[if j == 4 { last } else { 1 }; 64], &[])?;
            run.again(j, x)?;
        }
        let both = |k: usize| Some((first[k].clone()?, run.w.sign(&mut signers, &run.seen, k, b"second")?));
        let (one, two) = (0..32).find_map(both).unwrap();
        let [(z, c), (other, d)] = [one, two].map(|sig| {
            let (mut z, mut h) = ([[0; 256]; 5], [[false; 256]; 6]);
            assert!(mldsa::encode::sig_decode(SET, &sig, &mut z, &mut h));
            (z.as_flattened().to_vec(), mldsa::sample::challenge(SET, &sig))
        });
        Ok(judge::key(run.w.group.pk(), quotient(&z, &other, 1, &c, &d).as_deref()))
    };
    let outcome = format!(
        "{} from two signatures; new bytes at one signer: refused ({:?})",
        with(1).unwrap(),
        with(2).unwrap_err()
    );
    report("Coarse, 3 of 5", &outcome, "key from two signatures; new bytes at one signer: refused (Order)");
}
