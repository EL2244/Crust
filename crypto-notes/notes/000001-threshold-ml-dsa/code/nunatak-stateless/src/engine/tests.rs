//! Runs of the engine among four parties in one process: the two product rounds of key generation, the check, and
//! each lie beside an honest counterpart.
use super::*;
use crate::extension::tests::inverse as inverse_in_k;
use crate::oracle::derive;

const V0: View = [7; 64];
const N: usize = 203;
const ALL: [usize; 4] = [0, 1, 2, 3];

/// A change to a run: one point of a party, or one value that the coordinator shows after the first round.
#[derive(Clone, Copy)]
enum Change {
    None,
    /// The party, the window and the place in it.
    Point(usize, usize, usize),
    /// The place in segment 0.
    Shown(usize),
}

/// What the parties and the coordinator hold after two product rounds.
struct Run {
    seeds: [Key; 4],
    windows: Vec<Window>,
    products: Vec<Vec<Product>>,
    sent: Vec<Vec<Vec<u32>>>,
    opened: Vec<Vec<u32>>,
    views: [View; 3],
    ctx: View,
    gamma: Fq16,
}

fn all_seeds(run: u32) -> [Key; 4] {
    let mut seeds = [[0; 32]; 4];
    for j in 0..4 {
        seeds[j] = derive(&[9; 32], b"test", &Code::new().number(run).number(j as u32).bytes);
    }
    seeds
}

/// The seeds that one party holds.
fn held(seeds: &[Key; 4], me: usize) -> [Key; 4] {
    let mut out = *seeds;
    out[me] = [0; 32];
    out
}

/// The value at 0 of Rand(name): the sum of the four streams.
fn clear(seeds: &[Key; 4], name: &[u8], n: usize) -> Vec<u32> {
    let mut sum = vec![0; n];
    let mut part = vec![0; n];
    for j in 0..4 {
        stream(&seeds[j], name, &mut part);
        for i in 0..n {
            sum[i] = add(sum[i], part[i]);
        }
    }
    sum
}

fn next_view(v: &View, opened: &[u32]) -> View {
    let mut code = Code::new().fixed(v);
    for i in 0..opened.len() {
        code = code.number(opened[i]);
    }
    view(b"test-view", &code.bytes)
}

impl Run {
    fn new(run: u32, n: usize, active: &[usize], change: Change) -> Run {
        let windows = windows_for(active, &[n, n]);
        let mut r = Run {
            seeds: all_seeds(run),
            sent: vec![vec![Vec::new(); windows.len()]; 4],
            windows,
            products: vec![Vec::new(), Vec::new(), Vec::new(), Vec::new()],
            opened: Vec::new(),
            views: [V0; 3],
            ctx: V0,
            gamma: Fq16::ZERO,
        };
        for me in 0..4 {
            let s = held(&r.seeds, me);
            let a = rand_share(&s, me, &label(b"a", &V0, 0), n);
            let mask = rand_share(&s, me, &label(b"mask", &V0, 0), n);
            let zero = rand_share(&s, me, &label(b"zero", &V0, 0), n);
            r.products[me].push(Product { x: a.clone(), y: a, mask, zero });
        }
        r.round(0, change);
        if let Change::Shown(at) = change {
            r.opened[0][at] = add(r.opened[0][at], 1);
        }
        r.views[1] = next_view(&V0, &r.opened[0]);
        for me in 0..4 {
            let s = held(&r.seeds, me);
            let mut square = r.products[me][0].mask.clone();
            for i in 0..n {
                square[i] = add(square[i], r.opened[0][i]);
            }
            let y = r.products[me][0].x.clone();
            let mask = rand_share(&s, me, &label(b"mask", &r.views[1], 1), n);
            let zero = rand_share(&s, me, &label(b"zero", &r.views[1], 1), n);
            r.products[me].push(Product { x: square, y, mask, zero });
        }
        r.round(1, change);
        r.views[2] = next_view(&r.views[1], &r.opened[1]);
        (r.ctx, r.gamma) = gamma(&r.views[2], &r.windows);
        r
    }

    /// One product round: each party of each window sends its points, and the coordinator opens them.
    fn round(&mut self, segment: usize, change: Change) {
        let mut o = Vec::new();
        for k in 0..self.windows.len() {
            let w = self.windows[k];
            if w.segment == segment {
                for h in w.parties {
                    self.sent[h][k] = points(&self.products[h][segment], h, w.lo, w.hi);
                    if let Change::Point(cheater, window, at) = change
                        && cheater == h
                        && window == k
                    {
                        self.sent[h][k][at] = add(self.sent[h][k][at], 5);
                    }
                }
                let [a, b, c] = w.parties;
                o.extend_from_slice(&open_window(
                    &w,
                    &[&self.sent[a][k], &self.sent[b][k], &self.sent[c][k]],
                ));
            }
        }
        self.opened.push(o);
    }

    fn provers(&self) -> Vec<usize> {
        let mut out = Vec::new();
        for h in 0..4 {
            if claims_of(&self.windows, h) > 0 {
                out.push(h);
            }
        }
        out
    }

    fn proof(&self, h: usize) -> Proof {
        prove(&held(&self.seeds, h), h, &self.ctx, &self.gamma, &self.windows, &self.products[h])
    }

    fn proofs(&self, provers: &[usize]) -> Vec<Proof> {
        let mut out = Vec::new();
        for k in 0..provers.len() {
            out.push(self.proof(provers[k]));
        }
        out
    }

    fn end(&self, me: usize, h: usize, proof: &Proof) -> Result<[Fq16; 3], Abort> {
        let s = held(&self.seeds, me);
        ends(&s, me, h, &self.ctx, &self.gamma, &self.windows, &self.products[me], proof)
    }

    /// The ends of all four parties for the given proofs.
    fn ends(&self, provers: &[usize], proofs: &[Proof]) -> [Option<Vec<u32>>; 4] {
        let mut out = [None, None, None, None];
        for me in 0..4 {
            let mut v = Vec::new();
            for k in 0..provers.len() {
                let e = self.end(me, provers[k], &proofs[k]).unwrap();
                for i in 0..3 {
                    e[i].to_values(&mut v);
                }
            }
            out[me] = Some(v);
        }
        out
    }

    fn check(&self, provers: &[usize], proofs: &[Proof], ends: &[Option<Vec<u32>>; 4]) -> Result<(), Abort> {
        // As the first party that holds ends on the line, if there is one.
        let me = match fit(ends) {
            Some((pair, _)) => pair[0],
            None => 0,
        };
        check(me, provers, proofs, ends, &self.gamma, &self.windows, &self.opened)
    }

    fn nu_of(&self, h: usize) -> Fq16 {
        nu_of(h, &self.gamma, &self.windows, &self.sent[h])
    }
}

/// The ends with one party's vector left out.
fn without(ends: &[Option<Vec<u32>>; 4], party: usize) -> [Option<Vec<u32>>; 4] {
    let mut out = ends.clone();
    out[party] = None;
    out
}

/// Checks an honest run: true products under their masks, sums that the coordinator finds, and a passed check on
/// all four vectors of ends and on each three.
fn honest(run: u32, n: usize, active: &[usize]) {
    let r = Run::new(run, n, active, Change::None);
    assert!(covers(&r.windows, &[n, n]));
    let a = clear(&r.seeds, &label(b"a", &V0, 0), n);
    let l1 = clear(&r.seeds, &label(b"mask", &V0, 0), n);
    let l2 = clear(&r.seeds, &label(b"mask", &r.views[1], 1), n);
    let mut hidden = 0;
    for i in 0..n {
        let square = mul(a[i], a[i]);
        assert_eq!(add(r.opened[0][i], l1[i]), square);
        assert_eq!(add(r.opened[1][i], l2[i]), mul(square, a[i]));
        hidden += (r.opened[0][i] != square) as usize;
    }
    assert!(hidden + 1 >= n);
    let provers = r.provers();
    let proofs = r.proofs(&provers);
    for k in 0..provers.len() {
        assert_eq!(r.nu_of(provers[k]), proofs[k].nu);
        assert_eq!(proofs[k].rounds.len(), 2 * levels(&r.windows, provers[k]) + 2);
    }
    let ends = r.ends(&provers, &proofs);
    assert_eq!(r.check(&provers, &proofs, &ends), Ok(()));
    assert_eq!(failed(&provers, &ends), Some(Vec::new()));
    assert_eq!(fit(&ends), Some(([0, 1], [true; 4])));
    for party in 0..4 {
        assert_eq!(r.check(&provers, &proofs, &without(&ends, party)), Ok(()), "without {party}");
    }
}

#[test]
fn shares_lie_on_a_line_whose_value_at_zero_is_the_sum_of_the_streams() {
    let seeds = all_seeds(1);
    let name = label(b"x", &V0, 3);
    let mut shares = [None, None, None, None];
    let mut hides = Vec::new();
    for me in 0..4 {
        shares[me] = Some(rand_share(&held(&seeds, me), me, &name, 50));
        hides.push(vanishing_share(&held(&seeds, me), me, 2, &name, 50));
        assert_eq!(weight(me, me), 0);
    }
    assert_eq!(fit(&shares), Some(([0, 1], [true; 4])));
    let (s1, s3) = (shares[1].clone().unwrap(), shares[3].clone().unwrap());
    assert_eq!(interpolate(&[1, 3], &[&s1, &s3], 0), clear(&seeds, &name, 50));
    assert_eq!(hides[2], vec![0; 50]);
    assert_eq!(interpolate(&[0, 1], &[&hides[0], &hides[1]], point(2)), vec![0; 50]);
    assert_eq!(interpolate(&[0, 1], &[&hides[0], &hides[1]], point(3)), hides[3]);
    let mut own = vec![0; 50];
    stream(&seeds[2], &name, &mut own);
    assert_eq!(interpolate(&[0, 3], &[&hides[0], &hides[3]], 0), own);
    assert_ne!(rand_share(&held(&seeds, 0), 0, &label(b"x", &V0, 4), 50), shares[0].clone().unwrap());
    assert_eq!(vanishing_share(&seeds, 0, 9, &name, 3), vec![0; 3]);
}

#[test]
fn honest_runs_pass_with_four_or_three_active_parties() {
    honest(1, N, &ALL);
    honest(2, N, &[3, 1, 0, 2]);
    honest(3, N, &[0, 1, 2]);
    honest(4, N, &[3, 0, 2]);
    honest(5, 1, &ALL);
    honest(6, 2, &[1, 2, 3]);
    honest(7, 64, &[1, 2, 3]);
}

#[test]
fn an_honest_run_at_the_size_of_key_generation_passes() {
    honest(8, 5635, &ALL);
}

#[test]
fn a_false_point_under_a_true_sum_shows_at_the_coordinator_and_fails_the_check() {
    for (cheater, window) in [(0, 0), (2, 1), (3, 7)] {
        let r = Run::new(10, N, &ALL, Change::Point(cheater, window, 3));
        let provers = r.provers();
        let proofs = r.proofs(&provers);
        let ends = r.ends(&provers, &proofs);
        for h in 0..4 {
            assert_eq!(r.nu_of(h) == proofs[h].nu, h != cheater, "party {h}");
        }
        assert_eq!(failed(&provers, &ends), Some(Vec::new()));
        assert_eq!(r.check(&provers, &proofs, &ends), Err(Abort::Proof));
    }
}

#[test]
fn a_false_point_under_a_sum_that_matches_it_fails_the_proof() {
    for (cheater, window) in [(0, 0), (2, 1), (3, 7)] {
        let r = Run::new(11, N, &ALL, Change::Point(cheater, window, 3));
        let provers = r.provers();
        let mut proofs = r.proofs(&provers);
        let s = held(&r.seeds, cheater);
        proofs[cheater] =
            prove_sum(&s, cheater, &r.ctx, &r.gamma, &r.windows, &r.products[cheater], &r.nu_of(cheater));
        let ends = r.ends(&provers, &proofs);
        assert!(sums_meet(&proofs, &r.gamma, &r.windows, &r.opened));
        assert_eq!(failed(&provers, &ends), Some(vec![cheater]));
        assert_eq!(r.check(&provers, &proofs, &ends), Err(Abort::Proof));
    }
    // The counterpart: the true sum, proved by the same call, passes.
    let r = Run::new(11, N, &ALL, Change::None);
    let mut proofs = r.proofs(&ALL);
    proofs[2] = prove_sum(&held(&r.seeds, 2), 2, &r.ctx, &r.gamma, &r.windows, &r.products[2], &r.nu_of(2));
    assert_eq!(r.check(&ALL, &proofs, &r.ends(&ALL, &proofs)), Ok(()));
}

#[test]
fn a_changed_value_of_any_level_names_the_prover() {
    let r = Run::new(12, N, &ALL, Change::None);
    let good = r.proofs(&ALL);
    assert_eq!(r.check(&ALL, &good, &r.ends(&ALL, &good)), Ok(()));
    for at in 0..good[1].rounds.len() {
        let mut proofs = good.clone();
        proofs[1].rounds[at].0[15] = add(proofs[1].rounds[at].0[15], 1);
        let ends = r.ends(&ALL, &proofs);
        assert_eq!(failed(&ALL, &ends), Some(vec![1]), "value {at}");
        assert_eq!(r.check(&ALL, &proofs, &ends), Err(Abort::Proof));
    }
}

/// A prover with a false sum mends one level for the challenge that the unmended proof gives. The chain reads the
/// mended value, so the challenge moves; at the old challenges the ends meet.
#[test]
fn a_proof_mended_for_known_challenges_fails() {
    let r = Run::new(13, N, &ALL, Change::Point(1, 0, 3));
    let s = held(&r.seeds, 1);
    let false_nu = r.nu_of(1);
    let base = prove_sum(&s, 1, &r.ctx, &r.gamma, &r.windows, &r.products[1], &false_nu);
    let error = false_nu.sub(&r.proof(1).nu);
    let old = challenges(&r.ctx, 1, &base);
    for value in 0..2 {
        let z = old[0];
        let (z1, z2) = (z.sub(&Fq16::ONE), z.sub(&Fq16::base(2)));
        // The error enters the value at 1, whose weight is -z (z - 2). The value at 2 has the weight z (z - 1) / 2,
        // and the value at 0, which also leaves the value at 1, has (z - 1)(z - 2) / 2 + z (z - 2).
        let lever =
            if value == 1 { z.mul(&z1).scale(HALF) } else { z1.mul(&z2).scale(HALF).add(&z.mul(&z2)) };
        let mut forged = base.clone();
        forged.rounds[value] = forged.rounds[value].add(&error.mul(&z).mul(&z2).mul(&inverse_in_k(&lever)));
        let mut bare = [None, None, None, None];
        for me in 0..4 {
            let claims = Claims::gather(1, &r.gamma, &r.windows, &r.products[me]);
            let mask = masks(&held(&r.seeds, me), me, 1, &r.ctx, old.len() - 1);
            let e = bare_ends(claims, &mask, &forged, &old).unwrap();
            let mut v = Vec::new();
            for i in 0..3 {
                e[i].to_values(&mut v);
            }
            bare[me] = Some(v);
        }
        assert_eq!(failed(&[1], &bare), Some(Vec::new()), "the forgery fits the old challenges");
        let mut proofs = r.proofs(&ALL);
        proofs[1] = forged;
        let ends = r.ends(&ALL, &proofs);
        assert_eq!(failed(&ALL, &ends), Some(vec![1]));
        assert_eq!(r.check(&ALL, &proofs, &ends), Err(Abort::Proof));
    }
}

#[test]
fn challenges_and_weights_read_all_their_inputs() {
    let r = Run::new(14, N, &ALL, Change::None);
    let proof = r.proof(0);
    let base = challenges(&r.ctx, 0, &proof);
    let mut other = proof.clone();
    other.nu = other.nu.add(&Fq16::ONE);
    assert_ne!(challenges(&r.ctx, 0, &other)[0], base[0]);
    assert_ne!(challenges(&r.ctx, 1, &proof)[0], base[0]);
    assert_ne!(challenges(&V0, 0, &proof)[0], base[0]);
    assert_ne!(base[0], base[1]);
    let turned = windows_for(&[1, 2, 3, 0], &[N, N]);
    assert_eq!(gamma(&r.views[2], &r.windows), (r.ctx, r.gamma));
    assert_ne!(gamma(&r.views[1], &r.windows).1, r.gamma);
    assert_ne!(gamma(&r.views[2], &turned).1, r.gamma);
    let proofs = r.proofs(&ALL);
    let d = digest(&r.ctx, &ALL, &proofs);
    let mut changed = proofs.clone();
    changed[3].rounds[5] = Fq16::ZERO;
    assert_ne!(digest(&r.ctx, &ALL, &changed), d);
    assert_ne!(digest(&r.ctx, &[0, 1, 3, 2], &proofs), d);
    assert_ne!(digest(&V0, &ALL, &proofs), d);
    let s = held(&r.seeds, 2);
    assert_ne!(masks(&s, 2, 0, &r.ctx, 3), masks(&s, 2, 1, &r.ctx, 3));
    assert_ne!(masks(&s, 2, 0, &r.ctx, 3), masks(&s, 2, 0, &V0, 3));
}

#[test]
fn the_line_must_meet_the_own_ends_of_the_party_that_checks() {
    let r = Run::new(15, N, &ALL, Change::None);
    let proofs = r.proofs(&ALL);
    let mut ends = r.ends(&ALL, &proofs);
    let at =
        |me, ends: &[Option<Vec<u32>>; 4]| check(me, &ALL, &proofs, ends, &r.gamma, &r.windows, &r.opened);
    assert_eq!(at(2, &ends), Ok(()));
    assert_eq!(at(2, &without(&ends, 2)), Err(Abort::Proof));
    assert_eq!(at(4, &ends), Err(Abort::Proof));
    if let Some(v) = &mut ends[2] {
        v[0] = add(v[0], 1);
    }
    assert_eq!((at(2, &ends), at(1, &ends)), (Err(Abort::Proof), Ok(())));
}

#[test]
fn false_ends_of_one_party_are_outlasted_by_three_and_refused_among_three() {
    let r = Run::new(15, N, &ALL, Change::None);
    let proofs = r.proofs(&ALL);
    let good = r.ends(&ALL, &proofs);
    for cheater in 0..4 {
        for at in [0, 47, 100, 191] {
            let mut ends = good.clone();
            if let Some(v) = &mut ends[cheater] {
                v[at] = add(v[at], 1);
            }
            let (pair, on) = fit(&ends).unwrap();
            assert!(pair[0] != cheater && pair[1] != cheater);
            for i in 0..4 {
                assert_eq!(on[i], i != cheater);
            }
            assert_eq!(r.check(&ALL, &proofs, &ends), Ok(()));
            let three = without(&ends, (cheater + 1) % 4);
            assert_eq!(fit(&three), None);
            assert_eq!(failed(&ALL, &three), None);
            assert_eq!(r.check(&ALL, &proofs, &three), Err(Abort::Proof));
        }
    }
    let two = without(&without(&good, 0), 1);
    assert_eq!(r.check(&ALL, &proofs, &two), Err(Abort::Proof));
}

/// A prover with a false sum sends ends that make its proof meet on the line through itself and one honest party.
#[test]
fn two_vectors_of_ends_do_not_carry_a_false_proof() {
    let r = Run::new(16, N, &ALL, Change::Point(0, 0, 3));
    let mut proofs = r.proofs(&ALL);
    proofs[0] = prove_sum(&held(&r.seeds, 0), 0, &r.ctx, &r.gamma, &r.windows, &r.products[0], &r.nu_of(0));
    let mut ends = r.ends(&ALL, &proofs);
    if let Some(v) = &mut ends[0] {
        let product = Fq16::from_values(&v[..16]).mul(&Fq16::from_values(&v[16..32]));
        v[32..48].copy_from_slice(&product.0);
    }
    let (v0, v1) = (ends[0].clone().unwrap(), ends[1].clone().unwrap());
    assert!(meets(&[0, 1], &v0, &v1, 0, 0), "the two vectors alone carry the false proof");
    assert_eq!(failed(&ALL, &ends), Some(vec![0]));
    assert_eq!(r.check(&ALL, &proofs, &ends), Err(Abort::Proof));
    assert_eq!(r.check(&ALL, &proofs, &without(&ends, 3)), Err(Abort::Proof));
}

#[test]
fn false_opened_values_fail_the_check_even_when_their_errors_cancel() {
    let mut r = Run::new(17, N, &ALL, Change::None);
    let proofs = r.proofs(&ALL);
    let ends = r.ends(&ALL, &proofs);
    assert_eq!(r.check(&ALL, &proofs, &ends), Ok(()));
    let good = r.opened.clone();
    let second = r.windows[1].lo;
    // One change; two in one window; two at one place of two windows; two at one place of the two segments.
    let cases = [((0, 0), None), ((1, N - 1), None), ((0, 1), Some((0, 2))), ((0, 1), Some((0, second + 1)))];
    for (up, down) in cases {
        r.opened = good.clone();
        r.opened[up.0][up.1] = add(r.opened[up.0][up.1], 1);
        if let Some((s, i)) = down {
            r.opened[s][i] = sub(r.opened[s][i], 1);
        }
        assert_eq!(r.check(&ALL, &proofs, &ends), Err(Abort::Proof));
    }
    r.opened = good.clone();
    r.opened[0][9] = add(r.opened[0][9], 1);
    r.opened[1][9] = sub(r.opened[1][9], 1);
    assert_eq!(r.check(&ALL, &proofs, &ends), Err(Abort::Proof));
}

#[test]
fn a_false_square_that_the_second_round_reads_fails_the_check() {
    let r = Run::new(18, N, &ALL, Change::Shown(40));
    let proofs = r.proofs(&ALL);
    let ends = r.ends(&ALL, &proofs);
    assert_eq!(failed(&ALL, &ends), Some(Vec::new()));
    assert_eq!(r.check(&ALL, &proofs, &ends), Err(Abort::Proof));
}

/// The coordinator shows, for each claim, the weighted points of the listed provers alone, with repeats.
fn partial(r: &Run, provers: &[usize]) -> Vec<Vec<u32>> {
    let mut out = vec![vec![0; N]; 2];
    for k in 0..r.windows.len() {
        let w = r.windows[k];
        for p in 0..provers.len() {
            if w.has(provers[p]) {
                let l = lagrange(&w.parties, provers[p], 0);
                for i in w.lo..w.hi {
                    out[w.segment][i] = add(out[w.segment][i], mul(l, r.sent[provers[p]][k][i - w.lo]));
                }
            }
        }
    }
    out
}

#[test]
fn a_prover_left_out_or_counted_twice_is_refused() {
    let mut r = Run::new(19, N, &ALL, Change::None);
    assert_eq!(partial(&r, &ALL), r.opened);
    let lists: [&[usize]; 3] = [&[0, 1, 2], &[0, 1, 1, 3], &[1, 0, 2, 3]];
    for provers in lists {
        r.opened = partial(&r, provers);
        let proofs = r.proofs(provers);
        let ends = r.ends(provers, &proofs);
        assert!(sums_meet(&proofs, &r.gamma, &r.windows, &r.opened));
        assert_eq!(failed(provers, &ends), Some(Vec::new()));
        assert_eq!(r.check(provers, &proofs, &ends), Err(Abort::Proof), "{provers:?}");
    }
    // A sum with no prover's ends behind it.
    r.opened = partial(&r, &ALL);
    let mut proofs = r.proofs(&ALL);
    let ends = r.ends(&ALL, &proofs);
    assert_eq!(r.check(&ALL, &proofs, &ends), Ok(()));
    r.opened[0][0] = add(r.opened[0][0], 1);
    proofs.push(Proof { nu: r.gamma, rounds: Vec::new() });
    assert!(sums_meet(&proofs, &r.gamma, &r.windows, &r.opened));
    assert_eq!(r.check(&ALL, &proofs, &ends), Err(Abort::Proof));
}

fn window(segment: usize, lo: usize, hi: usize, parties: [usize; 3]) -> Window {
    Window { segment, lo, hi, parties }
}

#[test]
fn windows_cover_each_claim_once_by_three_distinct_parties() {
    let p = [0, 1, 2];
    let good = [window(0, 0, 4, p), window(0, 4, 9, [3, 1, 0]), window(1, 0, 5, p)];
    assert!(covers(&good, &[9, 5]));
    assert!(covers(&[window(0, 0, 9, p), window(2, 0, 5, p)], &[9, 0, 5]));
    assert!(covers(&[], &[0]));
    let bad: [&[Window]; 12] = [
        &good[..2],
        &good[1..],
        &[good[0], good[2]],
        &[good[1], good[0], good[2]],
        &[good[0], good[0], good[1], good[2]],
        &[good[0], good[1], good[2], good[2]],
        &[good[0], window(0, 3, 9, p), good[2]],
        &[good[0], window(0, 4, 4, p), good[1], good[2]],
        &[good[0], window(0, 4, 10, p), good[2]],
        &[good[0], window(1, 4, 9, p), good[2]],
        &[good[0], window(0, 4, 9, [0, 1, 4]), good[2]],
        &[good[0], good[1], window(1, 0, 4, p)],
    ];
    for k in 0..bad.len() {
        assert!(!covers(bad[k], &[9, 5]), "case {k}");
    }
    for parties in [[0, 0, 1], [0, 1, 0], [1, 0, 0]] {
        assert!(!covers(&[good[0], window(0, 4, 9, parties), good[2]], &[9, 5]));
    }
    assert!(windows_for(&[0, 1], &[9]).is_empty() && windows_for(&[0, 1, 2, 3, 0], &[9]).is_empty());
    let cut = windows_for(&ALL, &[5635, 5635]);
    assert!(covers(&cut, &[5635, 5635]));
    for h in 0..4 {
        assert!(claims_of(&cut, h) <= 8454 && levels(&cut, h) == 14);
    }
}

#[test]
fn a_claim_outside_the_windows_is_refused() {
    let mut r = Run::new(20, N, &ALL, Change::None);
    let proofs = r.proofs(&ALL);
    let ends = r.ends(&ALL, &proofs);
    assert_eq!(r.check(&ALL, &proofs, &ends), Ok(()));
    // One more value is shown than the windows take.
    r.opened[1].push(1);
    assert!(sums_meet(&proofs, &r.gamma, &r.windows, &r.opened));
    assert_eq!(r.check(&ALL, &proofs, &ends), Err(Abort::Proof));
    // A party neither proves nor gives ends on windows that leave out one of its products.
    let last = r.windows.len() - 1;
    r.windows[last].hi -= 1;
    assert_eq!(r.end(0, 1, &proofs[1]), Err(Abort::Malformed));
    assert!(r.proof(1).rounds.is_empty());
    r.windows[last].hi += 2;
    assert_eq!(r.end(0, 1, &proofs[1]), Err(Abort::Malformed));
    assert!(r.proof(1).rounds.is_empty());
    let s = held(&r.seeds, 1);
    assert!(prove_sum(&s, 1, &r.ctx, &r.gamma, &r.windows, &r.products[1], &r.gamma).rounds.is_empty());
    assert!(points(&r.products[0][0], 0, 0, N + 1).is_empty());
}

#[test]
fn ends_refuse_a_proof_of_another_length_a_stranger_and_a_last_challenge_of_one() {
    let r = Run::new(21, N, &[0, 1, 2], Change::None);
    let proof = r.proof(1);
    assert!(r.end(0, 1, &proof).is_ok());
    for count in [0, 1, 2, proof.rounds.len() - 1, proof.rounds.len() + 1, proof.rounds.len() + 2] {
        let mut other = proof.clone();
        other.rounds.resize(count, Fq16::ONE);
        assert_eq!(r.end(0, 1, &other), Err(Abort::Proof), "length {count}");
    }
    assert_eq!(r.end(0, 3, &proof), Err(Abort::Malformed));
    assert_eq!(r.end(0, 9, &proof), Err(Abort::Malformed));
    let mut at = challenges(&r.ctx, 1, &proof);
    let c = at.len() - 1;
    let mask = masks(&held(&r.seeds, 0), 0, 1, &r.ctx, c);
    assert!(bare_ends(Claims::gather(1, &r.gamma, &r.windows, &r.products[0]), &mask, &proof, &at).is_ok());
    at[c] = Fq16::ONE;
    let refused = bare_ends(Claims::gather(1, &r.gamma, &r.windows, &r.products[0]), &mask, &proof, &at);
    assert_eq!(refused, Err(Abort::Proof));
}

/// A prover changes its last values alone, so that two proofs share all folds and differ in the last challenge.
/// Bare ends then give another party's folded factor; the lines that vanish at the prover hide it.
#[test]
fn two_proofs_of_one_prover_do_not_show_a_folded_share() {
    let r = Run::new(22, N, &ALL, Change::None);
    let one = r.proof(3);
    let mut two = one.clone();
    let last = two.rounds.len() - 1;
    two.rounds[last] = two.rounds[last].add(&Fq16::ONE);
    let (r1, r2) = (challenges(&r.ctx, 3, &one), challenges(&r.ctx, 3, &two));
    let c = r1.len() - 1;
    let mut folded = Claims::gather(3, &r.gamma, &r.windows, &r.products[0]);
    for k in 0..c {
        folded.fold(&r1[k]);
    }
    let (z1, z2) = (r1[c], r2[c]);
    let (y1, y2) = (Fq16::ONE.sub(&z1), Fq16::ONE.sub(&z2));
    let mask = masks(&held(&r.seeds, 0), 0, 3, &r.ctx, c);
    let b1 = bare_ends(Claims::gather(3, &r.gamma, &r.windows, &r.products[0]), &mask, &one, &r1).unwrap();
    let b2 = bare_ends(Claims::gather(3, &r.gamma, &r.windows, &r.products[0]), &mask, &two, &r2).unwrap();
    let (e1, e2) = (r.end(0, 3, &one).unwrap(), r.end(0, 3, &two).unwrap());
    let target = [folded.x[0].mul(&z1.sub(&z2)), folded.y[0].mul(&z1.sub(&z2))];
    for e in 0..2 {
        assert_eq!(b1[e].mul(&y2).sub(&b2[e].mul(&y1)), target[e]);
        assert_ne!(e1[e].mul(&y2).sub(&e2[e].mul(&y1)), target[e]);
        // The lines differ between the proofs, so their difference does not cancel either.
        assert_ne!(e1[e].sub(&e2[e]), b1[e].sub(&b2[e]));
    }
    assert_ne!(e1[2], b1[2]);
    // The prover's own ends are bare, since each line vanishes there.
    let own = masks(&held(&r.seeds, 3), 3, 3, &r.ctx, c);
    let bare = bare_ends(Claims::gather(3, &r.gamma, &r.windows, &r.products[3]), &own, &one, &r1).unwrap();
    assert_eq!(r.end(3, 3, &one).unwrap(), bare);
}

#[test]
fn a_proof_shows_its_values_and_factors_under_masks_alone() {
    let r = Run::new(23, N, &ALL, Change::None);
    let proof = r.proof(2);
    let at = challenges(&r.ctx, 2, &proof);
    let c = at.len() - 1;
    let mask = masks(&held(&r.seeds, 2), 2, 2, &r.ctx, c);
    let mut claims = Claims::gather(2, &r.gamma, &r.windows, &r.products[2]);
    for k in 0..c {
        let (at0, at2) = claims.level();
        assert_eq!(
            (proof.rounds[2 * k].add(&mask[2 * k]), proof.rounds[2 * k + 1].add(&mask[2 * k + 1])),
            (at0, at2)
        );
        assert!(proof.rounds[2 * k] != at0 && proof.rounds[2 * k + 1] != at2);
        claims.fold(&at[k]);
    }
    assert_ne!(proof.rounds[2 * c], mask[2 * c + 2].mul(&mask[2 * c + 3]));
    for a in 0..mask.len() {
        for b in a + 1..mask.len() {
            assert_ne!(mask[a], mask[b]);
        }
    }
    let own = r.end(2, 2, &proof).unwrap();
    assert!(own[0] != claims.x[0].mul(&at[c]) && own[1] != claims.y[0].mul(&at[c]));
    assert_eq!(own[0], line(&mask[2 * c + 2], &claims.x[0], &at[c]));
    assert_eq!(own[1], line(&mask[2 * c + 3], &claims.y[0], &at[c]));
}

/// The coefficient of x^2 of the polynomial through the points of parties 0, 1 and 2.
fn top(p0: u32, p1: u32, p2: u32) -> u32 {
    mul(HALF, add(sub(p0, add(p1, p1)), p2))
}

#[test]
fn the_zero_hides_the_slope_of_the_factors() {
    let mut r = Run::new(24, N, &ALL, Change::None);
    let mut shown = [0; 2];
    for pass in 0..2 {
        let p0 = points(&r.products[0][0], 0, 0, N);
        let p1 = points(&r.products[1][0], 1, 0, N);
        let p2 = points(&r.products[2][0], 2, 0, N);
        for i in 0..N {
            let slope = sub(r.products[1][0].x[i], r.products[0][0].x[i]);
            shown[pass] += (top(p0[i], p1[i], p2[i]) == mul(slope, slope)) as usize;
        }
        assert_eq!(interpolate(&[0, 1, 2], &[&p0, &p1, &p2], 0), r.opened[0]);
        for me in 0..4 {
            r.products[me][0].zero = vec![0; N];
        }
    }
    assert_eq!(shown, [0, N]);
}

#[test]
fn lists_of_windows_and_proofs_read_back_and_malformed_bytes_are_refused() {
    let r = Run::new(25, 20, &ALL, Change::None);
    let mut bytes = Vec::new();
    put_windows(&r.windows, &mut bytes);
    let mut reader = Reader::new(&bytes);
    assert_eq!(read_windows(&mut reader, 8), Ok(r.windows.clone()));
    assert!(reader.done());
    assert_eq!(read_windows(&mut Reader::new(&bytes), 7), Err(Abort::Malformed));
    for n in 0..bytes.len() {
        assert_eq!(read_windows(&mut Reader::new(&bytes[..n]), 8), Err(Abort::Malformed));
    }
    // A fifth party, a party twice, an empty window, and a count that no input can hold.
    for (at, value) in [(4 + 9, 4), (4 + 10, 0), (4 + 5, 0), (3, 255)] {
        let mut b = bytes.clone();
        b[at] = value;
        assert_eq!(read_windows(&mut Reader::new(&b), usize::MAX), Err(Abort::Malformed), "place {at}");
    }
    let proof = r.proof(0);
    let c = levels(&r.windows, 0);
    let mut bytes = Vec::new();
    proof.put(&mut bytes);
    assert_eq!(bytes.len(), 1 + Fq16::BYTES * (2 * c + 3));
    let mut reader = Reader::new(&bytes);
    assert_eq!(Proof::read(&mut reader, c), Ok(proof));
    assert!(reader.done());
    assert_eq!(Proof::read(&mut Reader::new(&bytes), c - 1), Err(Abort::Malformed));
    for n in 0..bytes.len() {
        assert_eq!(Proof::read(&mut Reader::new(&bytes[..n]), c), Err(Abort::Malformed));
    }
    let last = bytes.len() - 1;
    bytes[last] = 0xff;
    assert_eq!(Proof::read(&mut Reader::new(&bytes), c), Err(Abort::Malformed));
}

#[test]
fn vectors_of_other_lengths_fit_no_line_and_cause_no_panic() {
    let r = Run::new(26, 20, &ALL, Change::None);
    let proofs = r.proofs(&ALL);
    let good = r.ends(&ALL, &proofs);
    let mut short = good.clone();
    for i in 0..4 {
        if let Some(v) = &mut short[i] {
            v.pop();
        }
    }
    assert!(fit(&short).is_some());
    assert_eq!(failed(&ALL, &short), None);
    assert_eq!(r.check(&ALL, &proofs, &short), Err(Abort::Proof));
    let one_long = [good[0].clone(), short[1].clone(), short[2].clone(), short[3].clone()];
    assert_eq!(fit(&one_long), Some(([1, 2], [false, true, true, true])));
    let mixed = [good[0].clone(), short[1].clone(), good[2].clone(), None];
    assert_eq!(fit(&mixed), None);
    let empty = [Some(Vec::new()), good[1].clone(), good[2].clone(), None];
    assert_eq!(fit(&empty), None);
    assert_eq!(fit(&[None, None, None, None]), None);
    assert!(interpolate(&[0, 1], &[&[1, 2]], 0).is_empty() && interpolate(&[], &[], 0).is_empty());
    assert_eq!(interpolate(&[0, 1], &[&[1, 2], &[3]], 0), vec![Q - 1]);
    assert_eq!(interpolate(&[0, 1, 2], &[&[1, 2], &[1, 2], &[1]], 0), vec![1]);
    assert!(interpolate(&[0], &[&[1]], 0).is_empty());
    assert!(interpolate(&[0, 1, 2, 3], &[&[1], &[1], &[1], &[1]], 0).is_empty());
    assert_eq!(nu_of(0, &r.gamma, &r.windows, &[]), Fq16::ZERO);
    assert_eq!(check(0, &ALL, &proofs, &good, &r.gamma, &r.windows, &[]), Err(Abort::Proof));
}

#[test]
fn ends_of_unlike_lengths_give_no_verdict() {
    let verdict = |n: usize| failed_on(&[0], &[0, 1], &[0; END_VALUES], &vec![0; n]);
    assert_eq!(verdict(END_VALUES), Some(Vec::new()));
    assert_eq!((verdict(END_VALUES - 1), verdict(END_VALUES + 1)), (None, None));
}
