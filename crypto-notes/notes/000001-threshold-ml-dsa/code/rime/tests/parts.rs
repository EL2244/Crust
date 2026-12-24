//! The calls for sibling crates, on the row of ML-DSA-65 at 2 of 2.
use gauss::Shape;
use rime::parts::*;

const V: u64 = 222_800_000;

#[test]
fn the_key_check_passes_zero_and_refuses_a_coefficient_out_of_range() {
    let check = |x: &Vector| key_check(65, 5, 18_950_000, 32, -32_711_544_669, x);
    let mut x = Vector::zero(65);
    assert!(check(&x));
    x.parts().0[0][0] = 32;
    assert!(!check(&x));
}

#[test]
fn the_test_accepts_at_the_rate_of_the_row_on_a_zero_share() {
    let (shape, table, ln_mz) = (Shape::new((32 * V, 1), (V, 1), 5, 6), trials(64 * V), 6_652_000_000);
    let (y, good) = gaussian(65, &shape, &[1; 32], 2, &[2; 64]);
    let w = times(65, &[0; 256], &y);
    let e = exponent(1, ln_mz, &y, &w, energy(&w));
    assert!(good && y.one().len() == 5 && y.two().len() == 6 && e == ln_mz as i64);
    let word = |n: u64, j: usize| u64::from_le_bytes(harness::seed::fixed(&format!("parts {j}"), n));
    let passed = (0..2000).filter(|&n| accept(&table, e, &std::array::from_fn(|j| word(n, j)))).count();
    // 1 / M is 0.627.
    assert!((1180..1330).contains(&passed), "{passed}");
}

#[test]
fn the_hashes_and_packing_meet_their_definitions() {
    let (mut blocks, mut words, mut want) = ([[0; 136]; 64], [0; 64], [0; 136]);
    f(&[1; 32], 5, 0, &[2; 64], &mut blocks);
    coins(&[1; 32], &[2; 64], &mut words);
    let input = [&[5, 63, 0, 0, 0][..], &[2; 64]].concat();
    mldsa::Xof::kmac256(&[1; 32], b"rime").with(&input).finish_kmac_xof().squeeze(&mut want);
    assert!(blocks[63] == want && words[63].to_le_bytes() == want[..8] && blocks[62] != want);
    let mut tr = [0; 64];
    shake256(b"key", &mut tr);
    assert!(tr == key_hash(b"key") && tr == mldsa::hash::tr(b"key"));
    assert_eq!(message_hash(&tr, b"c", b"m"), mldsa::hash::mu(&tr, b"c", b"m"));
    let (mut bytes, mut sum) = (Vec::new(), vec![[1000; 256]]);
    put(&mut bytes, &[[-1; 256]], 10);
    add_wrapped(&take(&bytes, 10, 1), 10, &mut sum);
    assert!(bytes == [255; 320] && sum == [[999; 256]]);
}

#[test]
fn the_message_hash_refuses_a_context_of_over_255_bytes() {
    let tr = key_hash(b"key");
    let full = message_hash(&tr, &[7; 255], b"m");
    assert!(full.is_some() && full == mldsa::hash::mu(&tr, &[7; 255], b"m"), "the twin");
    for len in [256, 257, 511, 512] {
        assert_eq!(message_hash(&tr, &vec![7; len], b"m"), None);
    }
}

/// One signer alone: the response to a pick, with the offset, gives a signature that a stock verifier accepts.
#[test]
fn a_piece_a_nonce_and_a_pick_make_a_signature() {
    let set = mldsa::Set::MlDsa65;
    let (a, (s, good)) = (expand_a(65, &[3; 32]), bounded(65, &[4; 32], &[5; 64]));
    let mut t = vec![[0; 256]; 6];
    image(&a, &s, &mut t);
    let mut low: Vec<_> = t.iter().map(|p| p.map(|x| x as u32)).collect();
    let mut pk = vec![0; set.pk_len()];
    mldsa::sign::split_public(set, &[3; 32], &mut low, &mut pk);
    let t0: Vec<_> = low.iter().map(mldsa::ring::centred).collect();
    let (table, share) = (steering(&a, &t0), scaled(65, &s));
    assert!(good && share.one() == s.one() && share.two()[5][9] == 4 * s.two()[5][9]);
    let (shape, mu) =
        (Shape::new((32 * V, 1), (V, 1), 5, 6), message_hash(&key_hash(&pk), b"", b"m").unwrap());
    let key = mldsa::PublicKey::expand(set, &pk).unwrap();
    let made = (0..8).filter_map(|n| {
        let (y, mut w) = (gaussian(65, &shape, &[6; 32], 2, &[n; 64]).0, vec![[0; 256]; 6]);
        image(&a, &y, &mut w);
        let p = steer(65, &table, 21_372, &mu, &w)?;
        let (u, cs) = (offset(65, p.shift), times(65, &p.c, &share));
        let sum = |l: usize| {
            std::array::from_fn(|i| mldsa::ring::from_signed(y.one()[l][i] + cs.one()[l][i] + u[l][i]))
        };
        let w1: Vec<_> = p.w1.iter().map(|x| x.map(|v| v as u32)).collect();
        let mut sig = vec![0; set.sig_len()];
        key.assemble(&p.ctilde, &[sum(0), sum(1), sum(2), sum(3), sum(4)], &w1, &mut sig).then_some(sig)
    });
    let all: Vec<_> = made.collect();
    assert!(all.len() >= 4);
    all.iter().for_each(|sig| harness::stock::assert_verifies(&pk, b"", b"m", sig));
}
