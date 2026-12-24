//! Nunatak on cores, plain form: copies and repeated salts in batches and in signing.
#![cfg(feature = "cores")]
use attacks_nunatak::cores::{Holders, count, sum, tie};
use attacks_nunatak::ring::{plus, quotient, scaled};
use attacks_nunatak::{judge, linear, report};
use harness::seed::fixed;
use mldsa::ring;
use nunatak_cores::batch::{Batch, Watch};
use nunatak_cores::profile::{Form, Profile};
use nunatak_cores::{Party, rule};
use seed_engine::fq;
use seed_engine::lab::Data;
use seed_engine::program::{Wire, members};
use seed_engine::run::Run;

fn holders(form: Form, f: usize, label: &str) -> Holders {
    Holders::generated(&Profile::row(form, f, 2 * f + 1, 3).unwrap(), label)
}

/// Each signer cheats or has a copy. The coordinator leads the signers to the nonce, and leads the copies there again
/// on another top, under the same approval.
fn two_openings(form: Form, f: usize, label: &str, new_masks: bool) -> String {
    let w = holders(form, f, label);
    let (r, mut parties) = w.batch(1, label).unwrap();
    let (view, one) = w.lead(&mut parties[f..], &r.seen, 0, b"approved", None).unwrap();
    let mut top = view.top.clone();
    top[0] ^= 1;
    let masks = |j: usize| if new_masks { fixed("new masks", j as u64) } else { r.asked.masks[j] };
    let copy = |&j: &usize| w.copy(j, &r, &r.asked.bytes[j], &masks(j)).unwrap();
    let mut copies: Vec<Party> = w.signers().iter().map(copy).collect();
    let (other, two) = w.lead(&mut copies, &r.seen, 0, b"approved", Some(&top)).unwrap();
    let s1 = quotient(&sum(&one[4], 1280), &sum(&two[4], 1280), 8, &view.c, &other.c);
    judge::key(w.group.pk(), s1.as_deref()).into()
}

#[test]
fn copies_open_a_nonce_twice() {
    let each = |form, f, new| count(&["one", "two"].map(|label| two_openings(form, f, label, new)));
    for f in [1, 2, 4] {
        let outcome = format!(
            "old masks: {}; new masks: {}",
            each(Form::Coarse, f, false),
            each(Form::Coarse, f, true)
        );
        report(
            &format!("Coarse, f = {f}"),
            &outcome,
            "old masks: key in 2 of 2 runs; new masks: key in 2 of 2 runs",
        );
    }
    report("Exact, f = 2", &each(Form::Exact, 2, false), "key in 2 of 2 runs");
}

/// Helper 0 cheats, signer 1 is good and signer 2 has a copy. The two messages of signer 2 differ by 8 (c - c') times
/// its point of s1, under its pads with signer 1, which read the view.
#[test]
fn one_good_signer_keeps_the_key() {
    for form in [Form::Coarse, Form::Exact] {
        let w = holders(form, 1, "good");
        let with = |without: u64| {
            let (r, mut parties) = w.batch(1, "good").unwrap();
            let mut copy = [w.copy(2, &r, &r.asked.bytes[2], &r.asked.masks[2]).unwrap()];
            parties.iter_mut().chain(&mut copy).for_each(|x| x.leave_out(without));
            let (view, one) = w.lead(&mut parties[1..], &r.seen, 0, b"approved", None).unwrap();
            let mut top = view.top.clone();
            top[0] ^= 1;
            let (other, two) = w.lead(&mut copy, &r.seen, 0, b"approved", Some(&top)).unwrap();
            let factor = ring::mul(8, fq::lagrange(0b110, 2));
            let point = quotient(&sum(&one[4][1..], 1280), &sum(&two[4], 1280), factor, &view.c, &other.c);
            let mut own = w.share(0).opened().0.to_vec();
            own.iter_mut().for_each(ring::intt);
            let [theirs, own] = [(&point.unwrap()[..], 2), (own.as_flattened(), 0)]
                .map(|(x, j)| scaled(x, fq::lagrange(0b101, j)));
            judge::key(w.group.pk(), Some(&plus(&theirs, &own)))
        };
        let outcome = format!("{}; with pads that read no view: {}", with(0), with(rule::PAD_VIEW));
        report(&format!("one good signer, {form:?}"), &outcome, "no key; with pads that read no view: key");
    }
}

fn enter(run: &mut Run, bits: &[Wire], values: &[u32]) {
    for (i, &w) in bits.iter().enumerate() {
        let mut plane = vec![0u64; values.len().div_ceil(64)];
        values.iter().enumerate().for_each(|(l, x)| plane[l / 64] |= u64::from(x >> i & 1) << (l % 64));
        *run.values_mut(w) = Data::Words(plane);
    }
}

/// The helpers are corrupt. With a copy of the last signer they fill the narrow panel, run ahead and open the first
/// coin. Dealer 0 then enters, in the true run, bits for other values than its summand of the core, with gaps that
/// the nine weighed sums do not see.
fn early_coin(f: usize, copy: bool) -> String {
    let w = holders(Form::Coarse, f, "early");
    let a = w.ask(1, "early");
    let (n, coin, narrow) = (w.p.n, a.plan.coins()[0], members(a.layout.roles.narrow(f)));
    let (shares, keys): (Vec<_>, Vec<_>) = (0..n).map(|j| (w.share(j), w.key(j))).unzip();
    let (mut live, joins): (Vec<Batch>, Vec<Vec<u8>>) = (0..n).map(|j| w.start(j, &a)).unzip();
    let watch = || Watch::new(&w.group, &w.terms, &a.request, &a.order, &[], &[]).unwrap();
    let mut ahead = watch();
    let joined = ahead.round(&joins).unwrap();
    let runs = |j: &usize| copy || *j < f;
    let mut twins: Vec<(usize, Batch)> =
        narrow.into_iter().filter(runs).map(|j| (j, w.start(j, &a).0)).collect();
    let mut first: Vec<Vec<u8>> = (0..n).map(|j| vec![0; a.plan.sent(1, j)]).collect();
    twins.iter_mut().for_each(|(j, b)| first[*j] = b.step(&shares[*j], &keys[*j], &joined[*j]).unwrap());
    let (replies, mut reply) = (ahead.round(&first).unwrap(), vec![0; a.plan.replied(2, 0)]);
    for (j, b) in &mut twins {
        let m = b.step(&shares[*j], &keys[*j], &replies[*j]).unwrap();
        reply[a.plan.reply_at(coin, 0)]
            .iter_mut()
            .zip(&m[a.plan.sent_at(coin, *j)])
            .for_each(|(x, y)| *x ^= y);
    }
    let mut weights = Vec::new();
    let mut look = |_, _: &_, run: &mut Run| weights = run.weights(tie(&w.terms, f)).to_vec();
    twins[0].1.step_with(&shares[0], &keys[0], &reply, &mut look).unwrap();
    let mut gap = vec![1 << 17; 1536];
    let row = |t: &Vec<u32>| {
        let rest = (9..1536).fold(0, |s, l| ring::sub(s, ring::mul(t[l], gap[l])));
        [&t[..9], &[rest]].concat()
    };
    let fitted = linear::solve(weights.iter().map(row).collect(), 9).unwrap().remove(0);
    gap[..9].copy_from_slice(&fitted);
    let (mut watch, mut now) = (watch(), joins);
    loop {
        let r = watch.round(&now).unwrap();
        if watch.seen(&w.group).is_some() {
            let ends = live.into_iter().enumerate().skip(f).map(|(j, b)| b.finish(&shares[j], &r[j]).is_ok());
            let false_ties = gap.iter().filter(|&&x| x != 0).count();
            return format!("false ties {false_ties}, signers that pass {}", ends.filter(|&x| x).count());
        }
        let step = |(j, b): (usize, &mut Batch)| {
            b.step_with(&shares[j], &keys[j], &r[j], &mut |after, l, run| {
                if j == 0 && after && run.done() == 0 {
                    let new = l.slots[0].blocks.as_ref().unwrap();
                    let x = run.known_residues(new.xi[0]).iter().zip(&gap).map(|(a, b)| ring::add(*a, *b));
                    let bits: Vec<u32> = x.map(|x| (x + x / 1023).min((1 << 23) - 1)).collect();
                    let arcs: Vec<u32> =
                        bits.iter().map(|b| ((b >> 10).wrapping_sub(*b) & 15) >> 1).collect();
                    enter(run, &new.inputs[0][..23], &bits);
                    enter(run, &new.inputs[0][23..], &arcs);
                }
            })
        };
        now = live.iter_mut().enumerate().map(|x| step(x).unwrap()).collect();
    }
}

#[test]
fn a_copy_opens_the_first_coin_early() {
    for f in [1, 2, 3] {
        let expected = format!("false ties 1536, signers that pass {}", f + 1);
        report(&format!("early coin, f = {f}"), &early_coin(f, true), &expected);
        report(&format!("no copy, f = {f}"), &early_coin(f, false), "false ties 1536, signers that pass 0");
    }
}

/// The old name replays at a party whose salt repeats, also on new bytes for its masks.
#[test]
fn an_old_name_replays_up_to_a_pass() {
    let w = holders(Form::Coarse, 2, "replay");
    let (r, _) = w.batch(1, "replay").unwrap();
    let end = |salt, masks| match w.copy(2, &r, salt, masks) {
        Ok(x) => format!("passes with {} items", x.held().0),
        Err(why) => format!("refused ({why:?})"),
    };
    let (salt, masks) = (&r.asked.bytes[2], &r.asked.masks[2]);
    let [old, new, fresh] = [end(salt, masks), end(salt, &[5; 48]), end(&[5; 64], masks)];
    report(
        "a recorded batch at a signer",
        &format!("old bytes: {old}; new masks: {new}; new salt: {fresh}"),
        "old bytes: passes with 4 items; new masks: passes with 4 items; new salt: refused (Order)",
    );
}
