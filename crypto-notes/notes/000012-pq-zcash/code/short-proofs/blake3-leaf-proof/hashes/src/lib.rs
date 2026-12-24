pub mod field; pub mod hash; pub mod block; pub mod circuit; pub mod pcs; pub mod verify; pub mod prove; pub mod recursion;

/// Benchmark circuit: full-arity Merkle steps with private positions, comparisons and sums.
pub fn demo(c: &mut circuit::Cx, n: usize, s: u64) { use hash::*; let mut acc = c.digest(&[s; DW]); let mut tot = c.word(5);
    for i in 0..n { let p = (acc[0].v() % AR as u64) as usize; let e: Vec<circuit::Kv> = (1..AR).map(|j| c.bit(p == j)).collect();
        for j in 1..AR - 1 { let u = e[..j].iter().fold(circuit::Kv::default(), |a, b| a.xor(b)); c.enforce(u.f(), e[j].f(), &Default::default()); }
        let t = c.ck(tweak(T_APP, 0, 0, i as u64)); let nx = c.node(&t, &acc, &e.iter().collect::<Vec<_>>(), &[[i as u64; DW], [s; DW], [9; DW]]);
        if i % 24 == 0 { let l = c.less(&acc, &nx); tot = c.alu(&tot, &nx[1], &l).0; } acc = nx; }
    acc[0] = acc[0].xor(&tot); for i in 0..DW { c.public(1 + i, &acc[i]); } }
