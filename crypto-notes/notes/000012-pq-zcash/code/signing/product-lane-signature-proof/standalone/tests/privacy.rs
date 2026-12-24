//! Theorems 4 and 5(b), the rules of Section G, and what happens without them.
mod common;
use common::*;
use standalone::{code::*, field::*, oracle::*, protocol::*, prover::*, ring, ring::E, setup::Setup, wallet, wallet::{Device, Host}, *};

#[test]
fn the_simulator_needs_no_witness() {
    for n in [0, 3] {
        let (st, mu) = (setup(n), [5; 8]);
        let (proof, oracle) = simulate(&st, &mu, coins(1)).unwrap();
        assert!(verify_with(&st, &mu, &proof, &oracle).is_ok());
        assert_eq!(oracle.programmed.len(), st.shape.t * (st.rows - 1).div_ceil(8));
        assert_eq!(verify(&st, &mu, &proof).err(), Some(Reject::Root));
    }
}

/// Two provers with different coins agree only on the witness.
#[test]
fn every_other_entry_is_drawn() {
    let st = setup(0);
    let (rel, (_, b)) = (&st.instance.relation, signed(&st, 1, 2, 3));
    let [p, q] = [1, 2].map(|n| Prover::new(&st, &b, &mut coins(n), Faults::default()));
    for (r, width) in st.widths().into_iter().enumerate() { for c in 0..width {
        let w = 128 * r + c;
        assert_eq!(p.rows[r][c] == q.rows[r][c], c < 128 && w < rel.words && !(rel.pads.at / 64..rel.linear_words).contains(&w));
    } }
}

/// Reads a proof with a prover beside it, and counts the messages that this prover would have sent otherwise.
fn replay(st: &Setup, mu: &[u64; 8], proof: (&[u8], &Oracle), p: &mut Prover, adapt: bool) -> usize {
    let mut ch = Channel::new(Source::Proof(proof.0), proof.1, st.shape.number, &st.sid);
    p.faults.adapt = adapt;
    run(st, mu, &mut ch, Some(p)).unwrap();
    ch.mismatches
}
/// Follows the blocks of the proof of Theorem 4, to find random values under which the witness gives the view of the proof.
fn explain(st: &Setup, mu: &[u64; 8], proof: (&[u8], &Oracle), witness: &[u64]) -> usize {
    let (v, rel, rows, t) = (verify_with(st, mu, proof.0, proof.1).unwrap(), &st.instance.relation, st.rows, st.shape.t);
    let mut p = Prover::new(st, witness, &mut coins(99), Faults::default());
    replay(st, mu, proof, &mut p, true); // blocks 1 and 2
    // Block 3: in each bit position, the masks whose weights add to the difference in s.
    let (e, wide) = (eq_table(&v.x), |x: F| x.0[0] as u128 | (x.0[1] as u128) << 64);
    let mut basis: Vec<Option<(u128, Vec<bool>)>> = vec![None; 128];
    let reduce = |basis: &[Option<(u128, Vec<bool>)>], mut x: u128, mut set: Vec<bool>| { while x != 0 { match &basis[x.ilog2() as usize] { Some((y, s)) => { x ^= y; for (a, b) in set.iter_mut().zip(s) { *a ^= b; } } None => break } } (x, set) };
    let masks = 128 * rows - rel.words;
    for k in 0..masks { let (x, set) = reduce(&basis, wide(e[rel.words + k]), (0..masks).map(|j| j == k).collect()); if x != 0 { basis[x.ilog2() as usize] = Some((x, set)); } }
    for i in 0..64 {
        let now: F = (0..128 * rows).filter(|&w| p.b[w] >> i & 1 == 1).map(|w| e[w]).sum();
        for (k, flip) in reduce(&basis, wide(now + v.s[i]), vec![false; masks]).1.into_iter().enumerate() { let w = rel.words + k; p.b[w] ^= (flip as u64) << i; p.rows[w / 128][w % 128] = p.b[w]; }
    }
    replay(st, mu, proof, &mut p, true); // block 4
    let ef = eq_table(&v.fold);
    let folded = |p: &Prover, c: usize| (0..rows).map(|r| ef[r].mulk(p.rows[r][c])).sum::<F>();
    let shift = |p: &mut Prover, c: usize, by: F| { // through the last two rows
        let (ratio, by) = (ef[rows - 2] * ef[rows - 1].inv(), by * ef[rows - 1].inv());
        let a = kmul(by.0[1], kinv(ratio.0[1]));
        p.rows[rows - 2][c] ^= a; p.rows[rows - 1][c] ^= by.0[0] ^ kmul(a, ratio.0[0]);
    };
    let phi: F = (0..st.kappa).map(|c| folded(&p, c) * v.omega[c]).sum();
    shift(&mut p, st.kappa - 1, (phi + v.phi) * v.omega[st.kappa - 1].inv()); // block 5
    replay(st, mu, proof, &mut p, true); // block 6
    for c in st.ip..st.zone { let by = v.f[c] + folded(&p, c) + v.lambda * p.g(st, c); shift(&mut p, c, by); } // block 7
    // Block 8: eliminate on the first t tail columns, with one right side for each row.
    let mut m: Vec<Vec<u64>> = v.points.iter().zip(&v.symbols).map(|(&x, u)| { let c = chi(x); c[128..128 + t].iter().copied().chain((0..rows).map(|r| u[r] ^ eval(&p.rows[r], &c))).collect() }).collect();
    for i in 0..t {
        let k = (i..t).find(|&k| m[k][i] != 0).unwrap(); m.swap(i, k);
        let inv = kinv(m[i][i]); m[i] = m[i].iter().map(|&x| kmul(x, inv)).collect();
        for k in (0..t).filter(|&k| k != i) { let c = m[k][i]; m[k] = m[k].iter().zip(&m[i]).map(|(&x, &y)| x ^ kmul(c, y)).collect(); }
    }
    for r in 0..rows { for i in 0..t { p.rows[r][128 + i] ^= m[i][t + r]; } }
    for c in 0..st.kappa { let g = (v.f[c] + folded(&p, c)) * v.lambda.inv(); p.set_g(st, c, g); } // block 9
    let sum = Pin(v.seed.clone()).combine(&p.rows[..rows + 2]);
    for c in 0..v.pin.len() { p.rows[rows + 2][c] = v.pin[c] ^ sum[c]; } // block 10
    replay(st, mu, proof, &mut p, false)
}
#[test]
fn any_witness_explains_a_real_or_simulated_view() {
    for n in [0, 1] {
        let st = setup(n);
        let ((mu, first), (mu2, second)) = (signed(&st, 1, 2, 3), signed(&st, 1, 2, 4));
        assert!(mu == mu2 && first != second);
        let proof = prove(&st, &mu, &first, &mut coins(1)).unwrap();
        assert_eq!(explain(&st, &mu, (&proof, &Oracle::default()), &second), 0);
        let (simulated, oracle) = simulate(&st, &mu, coins(2)).unwrap();
        assert_eq!(explain(&st, &mu, (&simulated, &oracle), &first), 0);
        let mut invalid = second.clone(); invalid[st.instance.layout.u] ^= 1;
        assert_eq!(explain(&st, &mu, (&proof, &Oracle::default()), &invalid), 1); // e_0 differs
    }
}

/// The observer's test of Section G: solve a proof for the pad p' under a candidate key.
fn pad_under(st: &Setup, v: &View, pk: &[u8]) -> E {
    let (at, mut b) = (&st.instance.layout, vec![0; st.instance.relation.words]);
    b[at.t1..at.w1].copy_from_slice(&words(&pk[32..]));
    let tau = st.instance.relation.tau(&b, v.r_e, v.s_e).iter().zip(ring::eq_table(&v.x_e)).map(|(&t, e)| t * e).sum();
    (v.tau_plus - tau) * v.scale_e.inv()
}
#[test]
fn new_challenges_on_old_pads_name_the_key() {
    let st = setup(0);
    let (signer, other) = (Device::new(&st, &[1; 32]), Device::new(&st, &[2; 32]));
    let (mu, b) = signer.witness(&st, &[2; 32], &[3; 32]);
    let attempt = |build: &[u8; 32], tip: u8, fresh: u8, n: u64, f: Faults| prove_with(&st, &mu, &b, &mut wallet::coins(&[4; 32], build, &st, &mu, &b, &[tip; 32], &[fresh; 32], n), f);
    let named = |p: &[u8], q: &[u8]| { let (v, w) = (verify(&st, &mu, p).unwrap(), verify(&st, &mu, q).unwrap()); [&signer, &other].map(|d| pad_under(&st, &v, &d.pk) == pad_under(&st, &w, &d.pk)) };
    let (build, none) = (&[8; 32], Faults::default);
    let first = attempt(build, 5, 6, 0, none()).unwrap();
    assert_eq!(first, attempt(build, 5, 6, 0, none()).unwrap()); // a repeat gives the same proof
    // One faulty node in a tree. The prover's own check passes unless an opened point lies under the node.
    let faulty: Vec<_> = (0..448).step_by(7).map(|i| attempt(build, 5, 6, 0, Faults { node: Some(i), ..none() })).collect();
    println!("of {} faulty nodes of level 8, the prover's check passes {}", faulty.len(), faulty.iter().flatten().count());
    assert!(faulty.iter().all(|r| r.as_ref().is_ok_and(|p| *p != first && named(&first, p) == [true, false]) || *r == Err(Reject::Root)));
    // Another nonce rule under a copied build digest.
    assert_eq!(named(&first, &attempt(build, 5, 6, 0, Faults { nonce: Some((40, Nonce::SecondLeast)), ..none() }).unwrap()), [true, false]);
    // A change of build digest, tip, fresh bytes or attempt number gives new pads.
    for p in [attempt(&[0; 32], 5, 6, 0, Faults { nonce: Some((40, Nonce::SecondLeast)), ..none() }), attempt(build, 7, 6, 0, none()), attempt(build, 5, 7, 0, none()), attempt(build, 5, 6, 1, none())] { assert_eq!(named(&first, &p.unwrap()), [false, false]); }
}
/// Proposition 3.
#[test]
fn salts() {
    let st = setup(2);
    let (a, b, host) = (Device::new(&st, &[1; 32]), Device::new(&st, &[2; 32]), Host { seed: [3; 32], shared: [4; 32] });
    let finish = |h: &Host, d: &Device, place: u8, tip: u8, fresh: u8| wallet::finish(&st, h, d, &[9; 32], place, &[tip; 32], [&[fresh; 32], &[0; 32]]).unwrap();
    let first = finish(&host, &a, 0, 0, 0);
    assert!(verify(&st, &first.0, &first.1).is_ok());
    assert_eq!(first, finish(&host, &a, 0, 0, 0));
    let second_host = finish(&Host { seed: [5; 32], shared: [4; 32] }, &a, 0, 0, 0);
    assert!(first.0 == second_host.0 && first.1 != second_host.1);
    for f in [finish(&host, &b, 0, 0, 0), finish(&host, &a, 1, 0, 0), finish(&host, &a, 0, 1, 0), finish(&host, &a, 0, 0, 1)] { assert_ne!(first.0, f.0); }
}
