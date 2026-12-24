//! On generated keys and with no help from the feature lab, each signature is a pass of the standard's signer.
mod common;

use common::keys::{self, Record};
use common::standard::{End, pass};
use common::{Fail, World};
use harness::{Meter, seed::Seeds};
use mldsa::Set::MlDsa65;
use mldsa::encode::{SecretParts, sig_decode};
use mldsa::{MAX_K, MAX_L, ring};
use seed_engine::keys::Long;
use seed_engine::{fp, fq, wire};
use yedoma::key::{GROUP_BYTES, Share};
use yedoma::profile::{BETA, G, GAMMA1, KEY, Profile};

/// The key from the stored shares. Each f + 1 holders in a row give it, modulo q and in each slot modulo p.
fn opened(shares: &[Share]) -> SecretParts {
    let (g, stored) = (shares[0].group(), shares.iter().map(Share::encode).collect::<Vec<_>>());
    let (p, long) = (g.profile, wire::bytes(KEY, 23));
    let points = |j: usize, s: usize| match s {
        0 => wire::take_values(&stored[j][GROUP_BYTES + 1..][..long], KEY, 23).unwrap(),
        _ => {
            wire::take_values(&stored[j][GROUP_BYTES + 1 + long + (s - 1) * 3520..][..3520], KEY, 10).unwrap()
        }
    };
    let open = |from: usize, s: usize| {
        let (panel, mut out) = (((1 << (p.f + 1)) - 1) << from, vec![0; KEY]);
        for j in from..=from + p.f {
            for (x, y) in out.iter_mut().zip(points(j, s)) {
                *x = match s {
                    0 => ring::add(*x, ring::mul(fq::lagrange(panel, j), y)),
                    _ => fp::add(*x, fp::mul(fp::lagrange_at(panel, j, s - 1), y)),
                };
            }
        }
        out
    };
    let s = open(0, 0);
    let short: Vec<_> = s.iter().map(|&x| ring::centre(x).rem_euclid(1021) as u32).collect();
    assert!(s.iter().all(|&x| ring::centre(x).abs() <= 4));
    for from in 0..p.n - p.f {
        assert!(open(from, 0) == s && (1..=p.slots).all(|slot| open(from, slot) == short));
    }
    let (s1, s2, t0) = ([[0; 256]; MAX_L], [[0; 256]; MAX_K], [[0; 256]; MAX_K]);
    let mut key = SecretParts { rho: g.pk[..32].try_into().unwrap(), key: [0; 32], tr: g.tr, s1, s2, t0 };
    key.s1.as_flattened_mut()[..1280].copy_from_slice(&s[..1280]);
    key.s2.as_flattened_mut()[..1536].copy_from_slice(&s[1280..]);
    let mut t = [[0; 256]; 6];
    g.a.times(&key.s1[..5], &mut t);
    for i in 0..6 {
        ring::add_assign(&mut t[i], &key.s2[i]);
        key.t0[i] = ring::lifted(&mldsa::round::power2rounds(&t[i]).1);
    }
    assert_eq!(t, g.t);
    key
}

/// Whether a count lies within five deviations of its mean.
fn near(count: usize, of: usize, chance: f64) -> bool {
    (count as f64 - of as f64 * chance).abs() <= 5.0 * (of as f64 * chance * (1.0 - chance)).sqrt()
}

/// Signatures, attempts, those past the low part, and coefficients at each end of their ranges.
type Counts = ([usize; 3], [usize; 8]);

/// Signs until this many batches are used up.
fn signs(p: &Profile, meter: &dyn Fn() -> Meter, size: usize, batches: u64, seeds: Seeds) -> Counts {
    let (terms, record) = (common::terms(p, Long::Aes), Record::run(p.n, seeds));
    let keys = keys::set_up(&mut meter(), &terms, seeds).unwrap();
    let shares = keys::generate(&mut meter(), p, (&keys, &record), seeds, 0).unwrap();
    let (key, mut w) = (opened(&shares), World::of(shares, keys, seeds));
    let (mut signed, mut ends) = (0usize, [0; 8]);
    loop {
        let (message, more) = (signed.to_le_bytes(), w.batches < batches);
        let sig = match w.sign(&mut meter(), b"", &message, if more { size } else { 0 }) {
            Err(Fail::Empty) if !more => break,
            end => end.unwrap(),
        };
        let (mut z, mut h) = ([[0; 256]; 5], [[false; 256]; 6]);
        assert!(sig_decode(MlDsa65, &sig, &mut z, &mut h));
        let c = mldsa::sample::challenge(MlDsa65, &sig[..48]);
        let mut y = z;
        (0..5).for_each(|i| ring::sub_assign(&mut y[i], &ring::multiply(&c, &key.s1[i])));
        let mu = mldsa::hash::mu(&key.tr, b"", &message).unwrap();
        let x = pass(&key, &mu, y.as_flattened(), 55);
        assert!(x.end == End::Signed(sig), "signature {signed}");
        let (z, u) = (z.as_flattened().iter().map(|&z| ring::centre(z)), x.u.iter().map(|&u| u as i32));
        for (i, (v, bound)) in z.map(|z| (0, (z, GAMMA1))).chain(u.map(|u| (4, (u - G as i32 / 2, G / 2)))) {
            for (k, zone) in [512, 8192].into_iter().enumerate() {
                ends[i + 2 * k + (v > 0) as usize] += (v.unsigned_abs() >= bound - zone) as usize;
            }
        }
        signed += 1;
    }
    let (tries, kept) = (w.coordinator.counts.started as usize, w.coordinator.counts.kept as usize);
    println!("among {}: {signed} signatures, {tries} attempts, {kept} past the low part, ends {ends:?}", p.n);
    ([signed, tries, kept], ends)
}

/// The sums of these counts lie within five deviations of the standard's means.
fn as_in_the_standard(all: &[Counts]) {
    let [signed, tries, kept] = [0, 1, 2].map(|i| all.iter().map(|x| x.0[i]).sum());
    let ends: [usize; 8] = std::array::from_fn(|i| all.iter().map(|x| x.1[i]).sum());
    assert!(near(signed, tries, 0.1946) && near(kept, tries, 0.3157), "{all:?}");
    for (i, &count) in ends.iter().enumerate() {
        let ((places, bound), zone) = ([(1280, GAMMA1), (1536, G / 2)][i / 4], [512, 8192][i / 2 % 2]);
        let chance = (zone - BETA) as f64 / (2 * (bound - BETA) - 1) as f64;
        assert!(near(count, places * signed, chance), "{ends:?}");
    }
}

#[test]
fn small_groups_release_passes_of_the_standard() {
    let all = [Profile::least(1), Profile::least(4), Profile::packed(1), Profile::packed(3)];
    as_in_the_standard(&all.map(|p| signs(&p, &|| Meter::new(p.n), 32, 3, Seeds::Run(1))));
}

/// Nine slots. A batch and its runs take about five hours of processor time, and BATCHES sets their number.
#[test]
#[ignore]
fn twenty_five_holders_release_passes_of_the_standard() {
    let batches = std::env::var("BATCHES").map_or(1, |b| b.parse().unwrap());
    let meter = || Meter::new(25).with_long_steps();
    as_in_the_standard(&[signs(&Profile::packed(8), &meter, 36, batches, Seeds::Run(1))]);
}
