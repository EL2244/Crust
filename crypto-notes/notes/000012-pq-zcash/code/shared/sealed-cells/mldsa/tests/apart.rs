//! The bit constraints of check j read only its own words and word 0, and are those of check 0, shifted.
use prover::region::Node;
use sc_mldsa::*;

#[test]
fn checks_are_shifted_copies() {
    let (q, span) = (MlDsa::new(Ring::Product, 3, SHAPES[2]).region, Ring::Product.single().span as u32);
    // for each node, the set of checks that it reads, and a sum of digests of its leaves
    let leaf = |w: u32, (mask, turn): (u64, u8)| {
        let (check, own) = if w == 0 { (0, 0) } else { (1 << (w - 1) / span, 1 + (w - 1) % span) };
        (check, prover::hash::plain(&[own as u64, mask, turn as u64])[0])
    };
    let join = |a: (u32, u64), b: (u32, u64)| (a.0 | b.0, a.1 ^ b.1);
    let mut n = vec![];
    for x in &q.nodes {
        n.push(match *x {
            Node::Id(w) => leaf(w, (!0, 0)),
            Node::Sum(a, b) => q.lf[a as usize..b as usize].iter().fold((0, 0), |s, l| join(s, leaf(l.0, q.tau[l.1 as usize]))),
            Node::Xor(a, b) => join(n[a as usize], n[b as usize]),
        });
    }
    let each = q.rows.len() / 3;
    for (i, r) in q.rows.iter().enumerate() {
        let (own, first) = (r.map(|x| n[x as usize]), q.rows[i % each].map(|x| n[x as usize]));
        assert!((0..3).all(|k| own[k].0 & !(1 << i / each) == 0 && own[k].1 == first[k].1), "row {i}");
    }
}
