//! Each planted fault stops start-up, at the test that is named.
use prover::field::F;
use sc_ledger::{backend::*, one_layer::OneLayer, setups::untested, start::*, world::*};
use std::sync::Arc;

fn faults(name: &str, checks: &[&str]) -> (Setup, Release) {
    let (mut s, x) = (untested(name, 1, BRANCH), Release::stored(name, BRANCH).unwrap());
    let t = std::time::Instant::now();
    assert_eq!(start(&s, &x), Ok(()));
    eprintln!("{name}: start-up took {:.1} s", t.elapsed().as_secs_f64());
    let stops = |s: &Setup, x: &Release, fault: &str, at: &'static str| {
        assert_eq!(start(s, x), Err(vec![at]), "{fault}");
        println!("> {name}: {fault}: stopped at {at}");
    };
    stops(&s, &Release { reg: [1; 4], ..x.clone() }, "another reg", "start.reg");
    stops(&s, &Release { kd: [1; 4], ..x.clone() }, "another key digest", "start.key");
    let mut y = x.clone();
    y.objects[1].2[100] ^= 1;
    stops(&s, &y, "a stored object that Check refuses", "start.vectors");
    for c in checks { stops(&base::without(&[c], || untested(name, 1, BRANCH)), &x, &format!("Check without {c}"), "start.reg"); }
    // each stored false seal fails one test of Check alone, so a build that lacks the test accepts it
    for o in &x.refused {
        base::failed();
        assert!(!s.proofs.r.check_bytes(&o.1, &o.0));
        let (f, good) = (base::failed(), x.objects[2].clone());
        assert!(f.len() == 1);
        println!("> {name}: a stored seal is refused by {} alone", f[0]);
        stops(&s, &Release { refused: vec![(good.1, good.2)], ..x.clone() }, "a seal to be refused that Check accepts", "start.decide");
    }
    for id in [s.proofs.layout.p, s.proofs.layout.a] {
        let flip = |s: &mut Setup| {
            let c = Arc::get_mut(&mut s.proofs).unwrap().r.c[id].as_mut().unwrap();
            c.top.iter_mut().find(|m| !m.ent.is_empty()).unwrap().ent[0].1 += F::ONE;
        };
        flip(&mut s);
        stops(&s, &x, &format!("tables that differ from the matrices of id {id}"), "start.tables");
        flip(&mut s);
    }
    (s, x)
}

#[test]
fn sealed() { faults("sealed", &["check.proof", "check.decide"]); }
#[test]
fn form_t() { faults("standard-T", &["check.proof", "check.decide", "check.decide.second"]); }
#[test]
fn form_1() {
    let (mut s, x) = faults("standard-1", &["check.proof"]);
    assert_eq!(start(&s, &Release { head: [1; 4], ..x.clone() }), Err(vec!["start.head"]));
    assert_eq!(start(&s, &Release { lists: [x.lists[0], [1; 4]], ..x.clone() }), Err(vec!["start.seal.accept"]));
    println!("> standard-1: another format head, a seal on another list: stopped at start.head, start.seal.accept");
    for l in 0..2 {
        let p = Arc::get_mut(&mut s.proofs).unwrap();
        let mut o = OneLayer::new(&p.r, BRANCH);
        let [a, b] = o.rules.lanes;
        let blank = |x: seal::seal::Lane, on| if on { let q = x.program.blank(&x.program.closing()); x.with(q) } else { x };
        o.rules.lanes = [blank(a, l == 0), blank(b, l == 1)];
        p.sealer = Sealer::Lists(Box::new(o));
        assert_eq!(start(&s, &x), Err(vec!["start.programs"]));
        println!("> standard-1: the program of lane {l} without its last equation: stopped at start.programs");
    }
}
#[test]
fn the_others_start() {
    for (name, branch) in [("sealed19", BRANCH), ("standard-0", BRANCH), ("standard-1", BRANCH + 1), ("variant4-T", BRANCH), ("variant8-T", BRANCH), ("variant16-T", BRANCH)] {
        assert_eq!(start(&untested(name, 1, branch), &Release::stored(name, branch).unwrap()), Ok(()), "{name}");
    }
    assert!(Release::stored("standard-1", BRANCH + 2).is_none());
}
