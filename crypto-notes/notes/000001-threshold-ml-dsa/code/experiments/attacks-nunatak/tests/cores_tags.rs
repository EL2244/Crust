//! Nunatak on cores: the masks of the tags, in attempts that the coordinator leads to the nonce on one approval, with
//! no release.
#![cfg(feature = "cores")]
use attacks_nunatak::cores::{Holders, inverse, slots, solve, sum};
use attacks_nunatak::{judge, linear, report};
use mldsa::{Q, ring};
use nunatak_cores::profile::{Form, Profile};
use seed_engine::fq::{self, F};
use seed_engine::wire;

/// A corrupt signer v reads zeta_v + <c, sigma_v> in each attempt. If the attempts of a batch share zeta_v, each
/// difference gives eleven equations modulo q on s1, since t gives s2 from s1.
#[test]
fn differences_at_a_corrupt_signer() {
    let w = Holders::generated(&Profile::row(Form::Coarse, 1, 3, 3).unwrap(), "tags");
    let (share, mut t) = (w.share(1), *w.group.t());
    let (sigma, key) = (&share.opened().2[1][256..512], share.opened().2[2]);
    t.iter_mut().for_each(ring::ntt);
    // In slot s, K <8 s1, -16 (t - A s1)> is a constant plus one column for each of the five values of s1.
    let times_key = |s: usize, of: &dyn Fn(usize) -> u32| key[s].times(&F(std::array::from_fn(of)));
    let constant = |s: usize| times_key(s, &|i| if i < 5 { 0 } else { ring::mul(Q - 16, t[i - 5][s]) });
    let column = |at: usize| {
        let (l, s) = (at / 256, at % 256);
        times_key(s, &|i| {
            if i < 5 { 8 * u32::from(i == l) } else { ring::mul(16, w.group.matrix().rows[i - 5][l][s]) }
        })
    };
    let (constant, columns): (Vec<F>, Vec<F>) =
        ((0..256).map(constant).collect(), (0..1280).map(column).collect());
    let batch = |b: usize| {
        let (r, mut parties) = w.batch(32, &format!("tags {b}")).unwrap();
        let one = |k: usize| {
            let zeta = parties[1].attempt(&r.seen.digest, k)?.zeta[0];
            let (view, steps) = w.lead(&mut parties[1..], &r.seen, k, b"approved", None).unwrap();
            let mut c = view.c;
            ring::ntt(&mut c);
            let dot = |x: &[F]| (0..256).fold(F::ZERO, |sum, s| sum.plus(&x[s].scale(c[s])));
            let own = zeta.plus(&dot(sigma)).scale(fq::lagrange(0b110, 1));
            Some((c, own.plus(&w.toward(1, &r.seen, k, b"approved", &view, &steps)).minus(&dot(&constant))))
        };
        let seen: Vec<_> = (0..32).filter_map(one).collect();
        let rows = |(c, x): &([u32; 256], F)| {
            let (gap, side) = (|s: usize| ring::sub(c[s], seen[0].0[s]), x.minus(&seen[0].1));
            let entry = |i: usize, at: usize| ring::mul(gap(at % 256), columns[at].0[i]);
            (0..11)
                .map(|i| (0..1280).map(|at| entry(i, at)).chain([side.0[i]]).collect())
                .collect::<Vec<Vec<u32>>>()
        };
        seen[1..].iter().flat_map(rows).collect::<Vec<_>>()
    };
    let all = linear::each(4, batch);
    let from = |count: usize| match linear::solve(all[..count].concat(), 1280) {
        Some(x) => {
            let mut s1 = attacks_nunatak::ring::polys(&x[0]);
            s1.iter_mut().for_each(ring::intt);
            judge::key(w.group.pk(), Some(s1.as_flattened()))
        }
        None => "too few equations",
    };
    let outcome = format!("four batches of 32: {}; three: {}", from(4), from(3));
    report("a corrupt signer", &outcome, "four batches of 32: no key; three: too few equations");
}

/// The coordinator sees <K_v, (xi, xi')> - zeta_v in the batch, and the opened values in signing. If the attempts of a
/// batch share zeta_v, each difference is one equation over the field in the 512 elements of K_v and sigma_v.
#[test]
fn differences_at_the_coordinator_alone() {
    let w = Holders::generated(&Profile::row(Form::Coarse, 1, 3, 3).unwrap(), "tags");
    let batch = |b: usize| {
        let (r, mut parties) = w.batch(32, &format!("alone {b}")).unwrap();
        let place = r.asked.layout.tags[0].residues.0;
        let shown = &r.replies[r.asked.plan.round(place)][1][r.asked.plan.reply_at(place, 1)];
        let one = |k: usize| {
            let (view, steps) = w.lead(&mut parties[1..], &r.seen, k, b"approved", None).unwrap();
            let (low, mut c): (Vec<u32>, _) = ((1..4).flat_map(|s| sum(&steps[s], 512)).collect(), view.c);
            ring::ntt(&mut c);
            let less = c.map(|x| F::embed(ring::sub(0, x))).to_vec();
            [slots(&sum(&steps[4], 1280), &low), less, vec![wire::take_f(&shown[32 * k..][..32]).unwrap()]]
                .concat()
        };
        let seen: Vec<_> = (0..32).filter(|&k| !r.seen.attempts[k].0).map(one).collect();
        let gap = |row: &Vec<F>| row.iter().zip(&seen[0]).map(|(x, y)| x.minus(y)).collect::<Vec<F>>();
        seen[1..].iter().map(gap).collect::<Vec<_>>()
    };
    let all = linear::each(17, batch);
    let from = |count: usize| match solve(all[..count].concat(), 512) {
        Some(x) => {
            let value = |s: usize| x[256 + s].times(&inverse(&x[s])).scale(fq::inverse(8));
            let (values, mut s1): (Vec<F>, _) = ((0..256).map(value).collect(), [[0; 256]; 5]);
            (0..1280).for_each(|at| s1[at / 256][at % 256] = values[at % 256].0[at / 256]);
            s1.iter_mut().for_each(ring::intt);
            judge::key(w.group.pk(), Some(s1.as_flattened()))
        }
        None => "too few equations",
    };
    let outcome = format!("17 batches of 32: {}; 16: {}", from(17), from(16));
    report("nobody corrupt", &outcome, "17 batches of 32: no key; 16: too few equations");
}
