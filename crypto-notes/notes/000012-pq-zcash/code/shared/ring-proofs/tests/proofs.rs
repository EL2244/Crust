//! Ring proofs inside recursive steps: sizes, changed proofs, forced proofs of false statements, and what finds a lie.
use prover::{cx::*, node::*};
use ring_proofs::{cheat::*, demo::*, leaves::*};

#[test]
fn sizes_and_changes() {
    let d = Demo::new(true, false);
    let pay: Vec<_> = (0..16).map(|i| d.payment(i)).collect();
    let a = d.step(5, &[], &[1; 4]).unwrap();
    let l = d.prove_link(&Data::links(&d.link, &[&pay[0].0[0], &pay[0].0[1]])).unwrap();
    let mut last = d.step(LINK_STEP, &[&a, &l], &[]).unwrap();
    let one = (Data::links(&d.link, &[&pay[1].0[0]]), Data::rows(&d.row, &[&pay[1].1[0]]));
    let mut leaves = vec![l, d.prove_link(&one.0).unwrap(), d.prove_rows(&one.1).unwrap()];
    for (n, _, id) in ROWS {
        leaves.push(d.prove_rows(&Data::rows(&d.row, &pay.iter().flat_map(|p| &p.1).take(n).collect::<Vec<_>>())).unwrap());
        let s = d.step(id, &[&last, &leaves[leaves.len() - 1]][(n == 32) as usize..], &[]).unwrap();
        last = d.step(6, &[&last, &s], &[]).unwrap();
    }
    let w = d.step(16, &(0..64).map(|i| [&a, &last][i % 2]).collect::<Vec<_>>(), &[]).unwrap();
    let r = d.step(11, &[&d.step(19, &[&d.step(18, &[&w], &[]).unwrap()], &[]).unwrap()], &[]).unwrap();
    let seal = d.step(65, &[&r], &[]).unwrap();
    assert_eq!((last.bytes().len(), seal.bytes().len()), (80_912, 59_888));
    assert!(d.sys.check(&seal) && d.sys.check(&last));
    for i in [164, 165, 170] {
        let mut x = last.clone();
        x.acc[i] ^= 1;
        assert!(!d.sys.check(&x));
    }
    for a in &leaves {
        assert!(verify(&d.sys, a) && !d.sys.check(a), "a ring proof is accepted only inside a step");
        for i in (0..a.proof.len()).step_by(41) {
            let mut x = a.clone();
            x.proof[i] ^= 1 << (i % 64);
            assert!(!verify(&d.sys, &x), "word {i}");
        }
        let mut x = a.clone();
        x.out[3] ^= 1;
        assert!(!verify(&d.sys, &x));
    }
    // rows out of order, or of two payments
    let rows = |s: [&Signed; 2]| d.prove_rows(&Data::rows(&d.row, &s));
    assert!(rows([&pay[0].1[1], &pay[0].1[0]]).is_err() && rows([&pay[0].1[0], &pay[1].1[1]]).is_err());
}

#[test]
fn lies_are_found() {
    for split in [false, true] {
        let mut d = Demo::new(false, split);
        let (pay, a) = (d.payment(1), d.step(5, &[], &[1; 4]).unwrap());
        let good = Data::links(&d.link, &[&pay.0[0], &pay.0[1]]);
        let l = d.prove_link(&good).unwrap();
        // false ring statements: a product equation fails in one copy, or a bit constraint
        let mut k = pay.0[1].clone();
        k.e[2][5] ^= 1;
        let mut bit = good.clone();
        bit.words[1][d.link.g.r.io.len() / 2] ^= 4;
        let (mut row, mut hash) = (pay.1[0].clone(), pay.1.clone());
        row.s.u[7][255] ^= 1;
        hash.iter_mut().for_each(|s| s.phi = [9; 32]);
        let bad = [
            (Data::links(&d.link, &[&pay.0[0], &k]), Hint::Lane),
            (bit, Hint::Bits),
            (Data::rows(&d.row, &[&row, &pay.1[1]]), Hint::Bits),
            (Data::rows(&d.row, &[&hash[0], &hash[1]]), Hint::Lane),
            (Data::links(&d.link, &[&k, &k]), Hint::Glue),
        ];
        let prove = |d: &Demo, x: &Data| if x.salts.is_empty() { d.prove_rows(x) } else { d.prove_link(x) };
        assert!(bad.iter().all(|x| prove(&d, &x.0).is_err()));
        force(&mut d.sys, true);
        let forged: Vec<Object> = bad.iter().map(|x| prove(&d, &x.0).unwrap()).collect();
        // a false main statement: the proof of a payment whose output is not the hash of its data
        let inp = Inputs { key: d.sys.key, children: &[], root: [9; 4], trapdoor: None, coins: &[] };
        let (mut c, ports, mut mint) = d.sys.frames.witness(5, &inp, &mut *d.sys.oracle());
        Gadget { code: &code, data: &[1; 4] }.fill(&mut c, &ports);
        assert!(!c.ok && c.mode == Mode::Witness);
        let coins = prover::prove::Coins::from_key(&d.sys.frames.spec(5).shape, &[3; 8]);
        mint.proof = d.sys.prove(5, c.finish(5).0, Some(coins), 0).unwrap();
        force(&mut d.sys, false);
        let app = Gadget { code: &code, data: &[] };
        let master = |x: &Object| d.sys.frames.check_master(&d.sys.key, x, &mut *d.sys.oracle());
        for (x, (_, hint)) in forged.iter().zip(&bad) {
            let id = x.id + 1;
            assert!(!verify(&d.sys, x) && d.step(id, &[&a, x], &[]).is_err());
            // a lie in a hint carries the proof through the step; Check finds it, and without the ring tables does not
            let cheat = Cheat::new(&d.sys);
            cheat.cover(x, *hint);
            let s = cheat.step(id, &[&a, x], &app).unwrap();
            assert!(!d.sys.check(&s) && master(&s));
            assert!(d.step(7, &[&s], &[]).is_err(), "an honest prover cannot fold the lie away");
        }
        // a lie on the master table can be moved to a ring table, unless the fold is split
        assert!(!d.sys.check(&mint));
        let cheat = Cheat::new(&d.sys);
        cheat.cover(&mint, Hint::Glue);
        match cheat.step(LINK_STEP, &[&mint, &l], &app) {
            Ok(s) => assert!(!split && !d.sys.check(&s) && master(&s)),
            Err(e) => assert!(split && e == Failure::Circuit),
        }
    }
}
