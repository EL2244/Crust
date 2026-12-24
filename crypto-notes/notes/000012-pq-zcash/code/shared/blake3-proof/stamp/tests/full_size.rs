use stamp::*;
// Every full-size shape must reach a round error of 2^-132, the registry design's target.
#[test] fn six_classes_at_full_security() { let c = |s, k| demo_circuit(s, k).0; let t = Tower::new(vec![(0..4).map(|k| c(LEAF_799, k)).collect(), vec![c(LEAF_1471, 4)], vec![c(LEAF_2527, 5)]], Profile::Throughput);
    for s in [LEAF_703, LEAF_959, LEAF_1151, LEAF_1247, LEAF_1343, LEAF_1535, LEAF_1631, LEAF_1983, LEAF_2175, LEAF_2303, LEAF_2751, LEAF_2943, LEAF_4031].into_iter().chain(GEO_S).chain(GEO_L) { assert!(prover::circuit::Shape::parse(s).bits() >= 132.); }
    assert!(t.r.c.iter().flatten().all(|c| c.sh.bits() >= 132.)); let a = t.aggregate((0..6).map(|k| demo_leaf(&t, k, 1)).collect()).unwrap();
    let s = t.cover_range(&[t.finalize(&a, true).unwrap()]).unwrap(); for s in [a, s] { assert!(s.active().len() == 6 && t.verify_bytes(&s.encode(), &s.active())); } }
