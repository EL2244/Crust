use prover::product::*;
#[test] #[should_panic] fn selector_must_be_constant() { let mut x = Xl::new(); let mut g = [[Leaf::Z; 9]; 10]; g[0][8] = Leaf::D(x.class(1, (0..64).map(|l| (0, l, 2)).collect()), [[1, 0]; 4]); x.rows.push(g); x.finish(4); }
