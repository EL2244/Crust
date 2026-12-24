//! The circuit in the clear.
mod common;
use common::*;
use gyre::circuit::{Form, KEY_VALUES, attempt_values};
use mldsa::ring::Q;

#[test]
fn counts() {
    let values = (attempt_values(Form::Short), attempt_values(Form::Wide), KEY_VALUES);
    assert_eq!(values, (137_077, 155_759, 11_544));
}

#[test]
fn keys_are_short_and_use_every_value() {
    let (_, s1, s2) = keygen(tape("key", 0, KEY_VALUES), &mut Vec::new()).unwrap();
    let mut seen = [0; 9];
    for &x in s1.iter().chain(&s2) {
        seen[(signed(x) + 4) as usize] += 1;
    }
    // 2,816 draws on nine values have mean 313 and deviation 17.
    assert!(seen.iter().all(|&n| (230..400).contains(&n)), "{seen:?}");
}

#[test]
fn prepared_values_lie_in_their_ranges() {
    let (key, ..) = keygen(tape("key", 1, KEY_VALUES), &mut Vec::new()).unwrap();
    let ready = prepare(&key, tape("attempt", 0, ATTEMPT_VALUES), &mut Vec::new()).unwrap();
    let m: Vec<_> = ready.m.0.iter().map(|&x| signed(x)).collect();
    assert!(m.iter().all(|x| (-288..288).contains(x)));
    assert!(m.iter().any(|&x| x < -256) && m.iter().any(|&x| x > 256));
    assert!(ready.e.0.iter().all(|e| (1..=16).contains(e)));
    // E - D mod 16 is u less the lift of x into [o, o + q), and u is not kept. So E - D + lift must be a digit u for
    // which x - u is 16 times (A (y - m) + SHIFT + m') with m' on [-9, 8].
    let y: Vec<u32> =
        (0..1280).map(|c| (ready.xi.0[c] as i64 / 8 - 523_776 - m[c]).rem_euclid(Q as i64) as u32).collect();
    let w = gyre::circuit::apply(&key.stock().a, &y);
    let mut seen = [false; 18];
    for c in 0..1536 {
        let (d, x, q) = (ready.d[c] as i64, ready.x.0[c] as i64, Q as i64);
        let o = d + 256 * ((q - d) / 256) - q;
        let lift = o + (x - o).rem_euclid(q);
        let u = (ready.e.0[c] as i64 - d + lift).rem_euclid(16);
        let fits = |m2: &i64| (16 * (w.0[c] as i64 + 261_880 + m2) + u - x).rem_euclid(q) == 0;
        let m2 = (-9..9).find(fits).expect("the digit fits a mask");
        seen[(m2 + 9) as usize] = true;
    }
    assert!(seen.iter().all(|&s| s));
}

#[test]
fn accepted_attempts_verify_at_the_expected_rate() {
    let (mut made, mut passed) = (0, 0);
    for k in 0..3 {
        let (key, s1, _) = keygen(tape("key", 10 + k, KEY_VALUES), &mut Vec::new()).unwrap();
        for i in 0..100 {
            let ready =
                prepare(&key, tape("attempt", 1000 * k + i, ATTEMPT_VALUES), &mut Vec::new()).unwrap();
            made += 1;
            if let Some(sig) = sign(&key, &s1, &ready, &i.to_le_bytes(), &mut Vec::new()) {
                harness::stock::assert_verifies(key.encoded(), b"", &i.to_le_bytes(), &sig);
                harness::stock::assert_refused(key.encoded(), b"", b"another", &sig);
                passed += 1;
            }
        }
    }
    // The mean is 0.1855 times 300, or 56, with deviation 7.
    assert!((35..80).contains(&passed), "{passed} of {made}");
}

#[test]
fn false_openings_void_an_attempt() {
    use gyre::circuit::Attempt;
    use gyre::field::Shares;
    let (key, ..) = keygen(tape("key", 2, KEY_VALUES), &mut Vec::new()).unwrap();
    let start = || Attempt::new(Form::Short, Shares(tape("attempt", 5, ATTEMPT_VALUES)));
    let good = open(&start().ask());
    assert!(start().take(&key.stock().a, &good));
    let mut no_square = good.clone();
    no_square[7] = 10;
    assert!(!start().take(&key.stock().a, &no_square));
    let mut three_zeros = good.clone();
    three_zeros[..3].fill(0);
    assert!(start().take(&key.stock().a, &three_zeros));
    three_zeros[3] = 0;
    assert!(!start().take(&key.stock().a, &three_zeros));
}

#[test]
fn the_mask_fills_its_range() {
    let (key, ..) = keygen(tape("key", 3, KEY_VALUES), &mut Vec::new()).unwrap();
    let masks = |i| prepare(&key, tape("range", i, ATTEMPT_VALUES), &mut Vec::new()).unwrap().m.0.clone();
    let all: Vec<_> = (0..8).flat_map(masks).map(signed).collect();
    assert_eq!((all.iter().min(), all.iter().max()), (Some(&-288), Some(&287)));
}

#[test]
fn the_public_test_has_its_edges() {
    use gyre::finish::{Key, accepts, challenge};
    use mldsa::{Set, hash, sample};
    // Each element of t is the constant 4000, so c t0 is 4000 c. Digits of 15 and D = 0 give w1 = 0.
    let t: Vec<u32> = (0..1536).map(|c| if c % 256 == 0 { 4000 } else { 0 }).collect();
    let (key, mu) = (Key::new(&[0; 32], &t).unwrap(), [1; 64]);
    let ours = challenge(&mu, &[0; 1536], &[(1 << 20) - 1; 308]);
    let c = sample::challenge(Set::MlDsa65, &hash::commitment_hash(Set::MlDsa65, &mu, &[[0; 256]; 6]));
    let places = |value: u32| (0..1536).filter(move |k| c[k % 256] == value).map(|k| 1280 + k);
    let test = |changes: &[(usize, i64)]| {
        let mut opened = [vec![Q / 2; 1280], vec![16 * 261_880; 1536]].concat();
        for &(at, v) in changes {
            opened[at] = if at < 1280 { v as u32 } else { (16 * (v + 261_880) + 7) as u32 };
        }
        accepts(&key, &ours, &opened)
    };
    let (q, flat) = (Q as i64, places(0).next().unwrap());
    for (at, inside, outside) in
        [(0, 1568, 1567), (1279, q - 1569, q - 1568), (flat, -261_683, -261_684), (flat, 261_682, 261_683)]
    {
        assert!(test(&[(at, inside)]) && !test(&[(at, outside)]), "{at} {inside}");
    }
    // 55 coordinates may take a hint, and one more stands at an edge: v + 4000 + 9 above gamma2, or v - 4000 - 8 at
    // or below -gamma2.
    let full: Vec<_> = places(1).take(55).map(|at| (at, 261_000)).collect();
    let (up, down) = (places(1).nth(55).unwrap(), places(Q - 1).next().unwrap());
    assert!(test(&full));
    for (at, inside, outside) in [(up, 257_879, 257_880), (down, -257_879, -257_880)] {
        assert!(
            test(&[&full[..], &[(at, inside)]].concat()) && !test(&[&full[..], &[(at, outside)]].concat())
        );
    }
}

#[test]
fn spares_of_trits_and_slots_run_out_at_their_counts() {
    use gyre::circuit::Attempt;
    use gyre::field::Shares;
    let (key, ..) = keygen(tape("key", 2, KEY_VALUES), &mut Vec::new()).unwrap();
    // Whether the attempt lives after a change to the opened values of this round.
    let lives = |round: usize, change: &dyn Fn(&mut Vec<u32>)| {
        let mut run = Attempt::new(Form::Short, Shares(tape("attempt", 5, ATTEMPT_VALUES)));
        (0..=round).all(|taken| {
            let mut opened = open(&run.ask());
            if taken == round {
                change(&mut opened);
            }
            run.take(&key.stock().a, &opened)
        })
    };
    // Cubes follow the 5,660 factors of slots. 10 is no cube, and 10 is no square.
    assert!(lives(1, &|o| o[5660..5663].fill(0)) && !lives(1, &|o| o[5660..5664].fill(0)));
    assert!(lives(1, &|o| o[5660] = 1000) && !lives(1, &|o| o[5660] = 10));
    let dropped = |count: usize| {
        move |o: &mut Vec<u32>| (0..o.len()).for_each(|s| o[s] = if s < count { 1 } else { 10 })
    };
    assert!(lives(2, &dropped(14)) && !lives(2, &dropped(15)));
}
