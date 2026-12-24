use super::*;

/// sigDecode with HintBitUnpack (Algorithms 27, 19 and 21), step by step as FIPS 204 writes them.
fn decoded(signature: &[u8]) -> Option<(&[u8], Vec<i64>, Vec<usize>)> {
    let (c, z, y) = (&signature[..48], &signature[48..3_248], &signature[3_248..]);
    let bit = |at: usize| (z[at / 8] >> (at % 8) & 1) as i64;
    let z = (0..LEN_L).map(|k| GAMMA1 - (0..20).map(|i| bit(20 * k + i) << i).sum::<i64>()).collect();
    let (mut hints, mut index) = (Vec::new(), 0);
    for i in 0..K {
        let end = y[OMEGA + i] as usize;
        (index <= end && end <= OMEGA).then_some(())?;
        let first = index;
        while index < end {
            (index == first || y[index - 1] < y[index]).then_some(())?;
            hints.push(N * i + y[index] as usize);
            index += 1;
        }
    }
    y[index..OMEGA].iter().all(|&byte| byte == 0).then_some((c, z, hints))
}

#[test]
fn a_signature_decodes_to_the_values_that_the_coordinator_tested() {
    let (key, mu, most) =
        (PublicKey::new(Matrix::expand(&[0; 32]), vec![Fq::ZERO; LEN_K]), [1; 64], GAMMA1 - BETA - 1);
    let ends = |k: usize| [most, -most, 0, 1, -1][k % 5];
    let places: [Vec<usize>; 6] = [
        vec![],
        (0..OMEGA).collect(),
        (LEN_K - OMEGA..LEN_K).collect(),
        (0..OMEGA).map(|i| 27 * i + 40).collect(),
        (1..=K).flat_map(|i| [N * (i - 1), N * i - 1]).collect(),
        vec![N - 1, N, 3 * N],
    ];
    for (shift, hints) in places.into_iter().enumerate() {
        let z: Vec<i64> = (0..LEN_L).map(|k| ends(k + shift)).collect();
        let az = key.matrix().apply(&z.iter().map(|&z| Fq::from_i64(z)).collect::<Vec<_>>());
        let w1: Vec<i64> = (0..LEN_K).map(|k| use_hint(hints.contains(&k), az[k])).collect();
        let c = ctilde(&mu, &w1);
        let signature = key.signature(&mu, &c, &z, &w1).unwrap();
        assert!(signature.len() == 3_309 && decoded(&signature) == Some((&c[..], z, hints)), "case {shift}");
        // Control: the decoder refuses a count past 55.
        assert_eq!(decoded(&[&signature[..3_308], &[56]].concat()), None);
    }
}

mod verifies;
