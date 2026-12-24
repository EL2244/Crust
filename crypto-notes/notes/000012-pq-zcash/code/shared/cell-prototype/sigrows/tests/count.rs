#[test] fn calls() { for t in [23, 24] { let mut c = prover::circuit::Cx::native(); let d = c.cd(&[0; 4]); sigrows::one_call::verify_in(&mut c, t, &d, &d, &[]); let (k, n) = ([3; 4], 40); let s: Vec<_> = (0..n).map(|i| sigrows::one_call::prove(t, &k, &sigrows::one_call::akey(&k), &[i; 4], &[9; 4], Default::default())).collect();
    println!("AP t {t}: {} calls to verify, {} B, signer's mean {} calls a pass", c.n.hash, 8 * s[0].0.len(), s.iter().map(|x| x.1).sum::<u64>() / n); } }
/// equal inputs give equal bytes; prints how many words stay equal when the fresh bytes or the message change
#[test] fn coins() { for n in ["ap", "line"] { let r = sigrows::Rows::new(n); let k = r.gen(&[1; 4]); let s = |m, z| r.sign(&k, &[m; 4], &[z; 4]).0; let eq = |a: Vec<u64>, b: Vec<u64>| a.iter().zip(&b).filter(|x| x.0 == x.1 && *x.0 > 1 << 20).count();
    assert_eq!(s(1, 1), s(1, 1)); println!("{n}: {} words, equal {} {}", s(1, 1).len(), eq(s(1, 1), s(1, 2)), eq(s(1, 1), s(2, 1))); } }
