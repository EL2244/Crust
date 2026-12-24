//! Each check of the seal's checker refuses an attack that wins when the check is left out.
//! The kernels keep global state, so everything runs in one test.
use base::{failed, without, Dg};
use prover::field::F;
use sc_seal::{
    accumulate::{self, Lie},
    field::*,
    format::*,
    glue, layers, levels,
    oracle::*,
    program::Place,
    sample::*,
    seal::*,
    sealer::*,
};

const SMALL: &str = "0,1,1,4:(1,48,16,12)(4,3,16,10)(3,4,16,10)";
fn facts(v: &[&Ready]) -> Vec<Dg> {
    v.iter().map(|x| x.fact).collect()
}
/// The residual of the wallet verifier's last equation.
fn closing(r: &Rules, l: usize, x: &Ready) -> F {
    let p = &r.lanes[l].program;
    let v = p.values(&x.slot.words);
    let at = p.closing();
    assert!(v.iter().enumerate().all(|(i, x)| *x == 0 || at.contains(&(i as u32))));
    F(at.map(|i| v[i as usize]))
}
/// A false proof whose error hint k cancels.
fn cancelled(r: &Rules, l: usize, p: &Proof, k: usize) -> Ready {
    let with = |d: F| {
        let mut s = [F::ZERO; 4];
        s[k] = d;
        ready_with(r, l, &p.0, &p.1, s)
    };
    let (a, b) = (closing(r, l, &with(F::ZERO)), closing(r, l, &with(F::ONE)));
    let x = with(a * (a + b).inv());
    assert!(!a.is_zero() && closing(r, l, &x).is_zero());
    x
}

#[test]
fn attacks() {
    let w = World::standard(1);
    let r = Rules::new(w.reg.reg, 1, 1, w.lanes(), &[(Format::parse(SMALL), 256)]);
    assert!(r.start());
    let pay = w.payments(3);
    let good = [0, 1].map(|l| pay[l].iter().map(|p| ready(&r, l, &p.0, &p.1)).collect::<Vec<_>>());
    let (gp, ga): (Vec<&Ready>, Vec<&Ready>) = (good[0].iter().collect(), good[1].iter().collect());
    let forged = [w.forged(0), w.forged(1)];
    for l in 0..2 {
        assert!(!w.reg.check_bytes(&[&[8 + l as u8, 0, 0][..], &base::bytes(&forged[l].1)].concat(), &forged[l].0));
    }
    let mut s = Sealer::new(&r, 0);
    let honest = s.seal([&gp, &ga], &[1; 32]);
    let lists = [facts(&gp), facts(&ga)];
    assert!(r.check(&honest, [&lists[0], &lists[1]]));
    let verdict = |name: &'static str, seal: &[u8], l: [&[Dg]; 2]| {
        failed();
        assert!(!r.check(seal, l) && failed() == [name], "{name} intact");
        assert!(without(&[name], || r.check(seal, l)), "{name} deleted: {:?}", failed());
        println!("{name}: refused; accepted without the check");
    };
    let mut attack = |name: &'static str, p: &[&Ready], a: &[&Ready], ch: Cheat| {
        verdict(name, &s.seal_with([p, a], &[2; 32], ch), [&facts(p), &facts(a)])
    };
    let lie = |lie| Cheat { lie, ..Default::default() };
    for b in [3, 8, 17, 30] {
        attack("seal.layer.gates", &gp, &ga, Cheat { call: Some(b), ..Default::default() });
    }
    attack("seal.layer.handover", &gp, &ga, Cheat { call: Some(3), mend: true, ..Default::default() });
    attack("seal.switch", &gp, &ga, Cheat { other: Some(true), ..Default::default() });
    attack("seal.tail", &gp, &ga, Cheat { other: Some(false), ..Default::default() });
    let plain = [0, 1].map(|l| ready(&r, l, &forged[l].0, &forged[l].1));
    attack("seal.batch", &[gp[0], &plain[0]], &ga, Cheat::default());
    attack("seal.batch", &gp, &[&plain[1]], Cheat::default());
    let (p1, a1, a3, a4) = (
        cancelled(&r, 0, &forged[0], 0),
        cancelled(&r, 1, &forged[1], 0),
        cancelled(&r, 1, &forged[1], 1),
        cancelled(&r, 1, &forged[1], 2),
    );
    attack("seal.acc.slots", &[&p1, gp[1]], &ga, Cheat::default());
    attack("seal.acc.matrix", &[&p1, gp[1]], &ga, lie(Lie::Matrix));
    attack("seal.acc.matrix", &gp, &[ga[0], &a1], lie(Lie::Matrix));
    attack("seal.glue.added", &[&p1, gp[1]], &ga, lie(Lie::Factor));
    let p2 = cancelled(&r, 0, &forged[0], 3);
    attack("seal.acc.slots", &[gp[0], &p2], &ga, Cheat::default());
    for a in [&a3, &a4] {
        attack("seal.acc.slots", &gp, &[ga[0], a], Cheat::default());
        attack("seal.acc.region", &gp, &[ga[0], a], lie(Lie::Region));
        attack("seal.glue.added", &gp, &[a], lie(Lie::Factor));
    }
    let lazy = s.seal_with([&gp, &ga], &[2; 32], Cheat { lazy: true, ..Default::default() });
    assert!(
        !r.check(&lazy, [&lists[0], &lists[1]]) && without(&["seal.grind"], || r.check(&lazy, [&lists[0], &lists[1]]))
    );
    println!("seal.grind: refused; accepted without the check");
    let l = [&lists[0][..], &lists[1]];
    verdict("seal.length", &[&honest[..], &[0]].concat(), l);
    let tail = 32 * (r.formats[0].levels.lv.last().unwrap().log + 4);
    let mut node = honest.clone();
    node[honest.len() - tail - 1] ^= 1;
    verdict("seal.paths", &node, l);
    // other lists, another salt, changed bytes; the tail has no second form
    assert!(
        !r.check(&honest, [&lists[0][..2], &lists[1]])
            && !r.check(&honest, [&lists[1], &lists[0]])
            && !r.check(&honest, [&[lists[0][1], lists[0][0], lists[0][2]], &lists[1]])
    );
    assert!(
        !r.check(&honest, [&[base::Z], &lists[1]])
            && !r.check(&honest, [&vec![lists[0][0]; 9], &lists[1]])
            && !r.check(&honest[..honest.len() - 1], l)
            && !r.check(&[], l)
    );
    use rayon::prelude::*;
    let at: Vec<usize> = (0..honest.len()).step_by(53).chain(honest.len() - tail..honest.len()).collect();
    assert!(at.par_iter().all(|i| {
        let mut x = honest.clone();
        x[*i] ^= 1 << (i % 8);
        !r.check(&x, l)
    }));
    println!("{} seals with a flipped bit: all refused", at.len());
    let tight = Rules::new(w.reg.reg, 1, 1, w.lanes(), &[(Format::parse(SMALL), 64)]);
    let big = Sealer::new(&tight, 0).seal([&gp, &ga], &[1; 32]);
    assert!(!tight.check(&big, l) && without(&["seal.size"], || tight.check(&big, l)));
    println!("seal.size: refused; accepted without the check");
    for (net, branch) in [(2, 1), (1, 2)] {
        assert!(!Rules::new(w.reg.reg, net, branch, w.lanes(), &[(Format::parse(SMALL), 256)]).check(&honest, l));
    }

    // A program without the verifier's last equation seals a forged proof. Only the program test notices.
    for l in 0..2 {
        let lanes = w.lanes().map(|x| {
            if x.matrices.circuit().id == 8 + l as u64 {
                let p = x.program.blank(&x.program.closing());
                x.with(p)
            } else {
                x
            }
        });
        let bad = Rules::new(w.reg.reg, 1, 1, lanes, &[(Format::parse(SMALL), 256)]);
        let mut x = [gp.clone(), ga.clone()];
        x[l][1] = &plain[l];
        let seal = Sealer::new(&bad, 0).seal([&x[0], &x[1]], &[3; 32]);
        assert!(bad.check(&seal, [&facts(&x[0]), &facts(&x[1])]) && !bad.start() && bad.head() != r.head());
        println!("lane {l}: with the last equation blank, a forged proof is sealed, and the program test refuses the program");
    }

    // The checker's loader against the interpreter, on junk words. One changed value is noticed.
    for lane in &r.lanes {
        let text = lane.program.encode();
        let (q, mut g) = (program_test::Program::parse(&text).unwrap(), program_test::stream(1));
        let x: Vec<u64> = (0..q.words()).map(|_| g()).collect();
        let (mut v, mut e): (_, Vec<F>) = (q.values(&x), q.exports(&x).iter().map(|x| F(x.0)).collect());
        let mut loads = |v: &[u64], e: &[F]| glue::loads(&lane.program, &lane.plan, &x, v, e, &mut g);
        assert!(loads(&v, &e));
        *v.last_mut().unwrap() ^= 1;
        assert!(!loads(&v, &e));
        *v.last_mut().unwrap() ^= 1;
        *e.last_mut().unwrap() += F::ONE;
        assert!(!loads(&v, &e));
    }
    // Two programs that agree with the second verifier on every run, and leave the sealer three free words:
    // the last equation also reads words that only pad the table, or reads a hint other than the one that is exported.
    for split in [false, true] {
        let lanes = w.lanes().map(|x| {
            let mut p = x.program.clone();
            if x.matrices.circuit().id == 8 {
                for j in 0..3 {
                    let (word, at) = ((p.first_aux() + p.aux + j) as u32, p.closing()[j]);
                    if split {
                        p.exports[p.reads.v][j] = vec![(word, 1)];
                        p.places.push(Place::Hint { word, index: j as u32 });
                    } else {
                        p.linear[at as usize].push((word, 1));
                    }
                }
                p.aux += 3 * split as usize;
            }
            x.with(p)
        });
        let bad = Rules::new(w.reg.reg, 1, 1, lanes, &[(Format::parse(SMALL), 256)]);
        let (p, mut x) = (&r.lanes[0].program, ready(&r, 0, &forged[0].0, &forged[0].1));
        let free = if split { x.slot.exports[p.reads.v] } else { closing(&r, 0, &x) };
        if split {
            x.slot.words = p1.slot.words.clone();
        }
        x.slot.words[p.first_aux() + p.aux..][..3].copy_from_slice(&free.0);
        let mut y = ready(&r, 0, &pay[0][0].0, &pay[0][0].1);
        if split {
            y.slot.words[p.first_aux() + p.aux..][..3].copy_from_slice(&y.slot.exports[p.reads.v].0);
        }
        let seal = Sealer::new(&bad, 0).seal([&[&y, &x], &ga], &[3; 32]);
        assert!(bad.check(&seal, [&[y.fact, x.fact], &lists[1]]));
        assert!(!bad.start());
        println!(
            "with {}, a forged proof is sealed, and the program test refuses the program",
            if split { "a hint in two words" } else { "a constraint on padding words" }
        );
    }

    // Without the statement in the transcript, false facts can be chosen so that their effects on the glue's claim cancel.
    let wide =
        Rules::new(w.reg.reg, 1, 1, w.lanes(), &[(Format::parse("0,17,0,4:(1,48,16,12)(4,3,16,10)(4,4,16,10)"), 256)]);
    let list: Vec<&Ready> = (0..136).map(|i| gp[i % 3]).collect();
    let (f, lane, mut named) = (&wide.formats[0], &wide.lanes[0], facts(&list));
    let seal = without(&["seal.statement"], || Sealer::new(&wide, 0).seal([&list, &[]], &[4; 32]));
    let g = Oracle::new(&f.head, &[4; 32]);
    let t = &mut Reader::new(&g, &seal[32..], 4);
    levels::commitment(t, &f.levels, 0, 0);
    layers::check(t, &f.layout, &wide.constants).unwrap();
    let added = accumulate::check(t, &lane.program, &lane.matrices, 8).unwrap();
    let claim = |d: &[Dg]| {
        glue::check(
            &mut t.clone(),
            &lane.program,
            &lane.plan,
            &f.layout,
            0,
            &added,
            &d.iter().map(|x| wide.public(0, x)).collect::<Vec<_>>(),
        )
        .unwrap()
        .v
    };
    let (v, mut basis) = (claim(&named), Vec::<(u128, [bool; 136])>::new());
    for i in 0..136 {
        let mut d = named.clone();
        d[i] = [i as u64 + 1; 4];
        let (mut x, mut set) = ((claim(&d) + v).0, std::array::from_fn(|j| j == i));
        for b in &basis {
            if x ^ b.0 < x {
                x ^= b.0;
                for j in 0..136 {
                    set[j] ^= b.1[j];
                }
            }
        }
        if x == 0 {
            for j in 0..136 {
                if set[j] {
                    named[j] = [j as u64 + 1; 4];
                }
            }
            break;
        }
        basis.push((x, set));
        basis.sort_by(|a, b| b.0.cmp(&a.0));
    }
    assert!(named != facts(&list) && claim(&named) == v && K::ZERO != v);
    assert!(without(&["seal.statement"], || wide.check(&seal, [&named, &[]])));
    let seal = Sealer::new(&wide, 0).seal([&list, &[]], &[4; 32]);
    assert!(wide.check(&seal, [&facts(&list), &[]]) && !wide.check(&seal, [&named, &[]]));
    println!("seal.statement: refused; accepted without the check");

    // An accumulator that a wallet proof carries is one more hint.
    let w = World::sealed();
    let r = Rules::new(w.reg.reg, 1, 1, w.lanes(), &[(Format::parse(SMALL), 256)]);
    let (p, a) = (w.payments(1)[0][0].clone(), w.forged(1));
    let (p, a) = (ready(&r, 0, &p.0, &p.1), ready(&r, 1, &a.0, &a.1));
    let seal = Sealer::new(&r, 0).seal([&[&p], &[&a]], &[5; 32]);
    failed();
    assert!(!r.check(&seal, [&[p.fact], &[a.fact]]) && failed() == ["seal.acc.slots"]);
    println!("a false accumulator: refused by seal.acc.slots");
}
