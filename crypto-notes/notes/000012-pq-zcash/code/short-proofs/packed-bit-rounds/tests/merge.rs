//! Merging, and what deciding the accumulator catches.
use prover::{circuit::*, field::*, recursion::*};
use skew::{demo::*, merge::*, prove::*, verify::*, Front};

fn wallet_proof(s: &System, valid: bool) -> Agg {
    let ci = s.r.c[1].as_ref().unwrap();
    let mut w = wallet_witness(&ci.sh, 5);
    w.x[1] ^= !valid as u64;
    Agg {
        stmt: w.x[1..5].try_into().unwrap(),
        proof: prove_unchecked(s.fe, ci, &s.fe.key(&ci.vk), w, &[1; 4], &mut Trace::default()).unwrap(),
        acc: vec![],
        id: 1,
        height: 0,
    }
}
fn merge(s: &System, id: usize, ch: &[&Agg], f: Forge) -> Option<Agg> {
    s.merge(id, ch, f, &mut Trace::default())
}
fn system(fe: Front) -> System {
    System::new(fe, vec![(1, wallet_circuit(&wallet_shape()))], binary_tree(&shape(0, (52, 400))))
}

#[test]
fn honest_trees_verify_and_changed_ones_do_not() {
    for fe in [Front::Skew, Front::Control] {
        let (s, h) = (system(fe), Forge::default());
        let a = wallet_proof(&s, true);
        let b = merge(&s, 2, &[&a, &a], h).unwrap();
        let c = merge(&s, 3, &[&b, &b], h).unwrap();
        let d = merge(&s, 3, &[&c, &b], h).unwrap();
        for p in [&b, &c, &d] {
            assert!(s.verify(p, 8));
            assert!(!s.verify(p, p.height - 1));
            let mut x = p.clone();
            x.stmt[0] ^= 1;
            assert!(!s.verify(&x, 8));
            for i in (0..p.acc.len()).step_by(3) {
                let mut x = p.clone();
                x.acc[i] ^= 1;
                assert_eq!(s.verify_parts(&x, 8), (false, false));
            }
        }
        let mut x = a.clone();
        x.proof[300] ^= 1;
        assert!(merge(&s, 2, &[&x, &a], h).is_none());
        assert!(merge(&s, 2, &[&wallet_proof(&s, false), &a], h).is_none());
        assert!(merge(&s, 2, &[&a, &a], Forge { hint: Some(F::ONE), solve: true, ..h }).is_none());
    }
}

#[test]
fn unknown_circuits_and_accumulators_of_another_length_are_refused() {
    let s = system(Front::Skew);
    let a = wallet_proof(&s, true);
    let b = merge(&s, 2, &[&a, &a], Forge::default()).unwrap();
    let d = s.r.node[2].as_ref().unwrap().1;
    assert!(skew::accumulate::decide(&s.r, d, &b.acc));
    assert!(!skew::accumulate::decide(&s.r, d, &b.acc[1..]));
    assert!(!skew::accumulate::decide(&s.r, d, &[&b.acc[..], &[0; 3]].concat()));
    let s = Any::New(s);
    assert!(s.verify(&a) && s.verify(&b));
    for id in [0, 4, 16, usize::MAX] {
        assert!(!s.verify(&Agg { id, ..b.clone() }));
    }
}

/// A false wallet proof with the hint that makes V' accept it. The merges above it verify, and their accumulators are
/// false.
#[test]
fn a_false_hint_is_caught_only_by_deciding() {
    let s = system(Front::Skew);
    let (good, bad) = (wallet_proof(&s, true), wallet_proof(&s, false));
    let ci = s.r.c[1].as_ref().unwrap();
    let run = |h| {
        let mut c = Cx::native();
        let (k, x) = (c.cd(&s.fe.key(&ci.vk)), std::array::from_fn(|i| c.ck(*bad.stmt.get(i).unwrap_or(&0))));
        let r = verify_in(s.fe, &mut c, ci, k, &x, &bad.proof, h).residual;
        (c.ok, r)
    };
    let (r0, r1) = (run(Some(F::ZERO)).1, run(Some(F::ONE)).1);
    let hint = Some(r0 * (r0 + r1).inv());
    assert!(!run(None).0 && run(hint).0);
    assert!(merge(&s, 2, &[&bad, &good], Forge { hint, ..Forge::default() }).is_none());
    let b = merge(&s, 2, &[&bad, &good], Forge { hint, solve: true, ..Forge::default() }).unwrap();
    assert_eq!(s.verify_parts(&b, 8), (true, false));
    assert!(merge(&s, 3, &[&b, &b], Forge::default()).is_none());
    assert!(!s.verify_parts(&merge(&s, 3, &[&b, &b], Forge { insist: true, ..Forge::default() }).unwrap(), 8).0);
    let c = merge(&s, 3, &[&b, &b], Forge { solve: true, ..Forge::default() }).unwrap();
    assert_eq!(s.verify_parts(&c, 8), (true, false));
}

/// Each forgery breaks one check of the merge circuit. The prover refuses the witness, and V refuses a proof made from
/// it anyway.
#[test]
fn each_check_of_a_merge_is_a_constraint() {
    let (s, h) = (system(Front::Skew), Forge::default());
    let a = wallet_proof(&s, true);
    let b = merge(&s, 2, &[&a, &a], h).unwrap();
    let refused = |id, ch: &[&Agg], f: Forge| {
        assert!(merge(&s, id, ch, f).is_none());
        assert!(!s.verify_parts(&merge(&s, id, ch, Forge { insist: true, ..f }).unwrap(), 8).0);
    };
    assert!(s.verify(&merge(&s, 3, &[&b, &b], Forge { insist: true, height: Some(7), ..h }).unwrap(), 8));
    refused(3, &[&b, &b], Forge { height: Some(1), ..h });
    refused(3, &[&b, &b], Forge { power: true, solve: true, ..h });
    refused(3, &[&b, &b], Forge { root: true, solve: true, ..h });
    refused(2, &[&wallet_proof(&s, false), &a], h);
    let mut x = a.clone();
    let i = x.proof.len() - 6 * 9 - 1;
    x.proof[i] ^= 1;
    refused(2, &[&a, &x], h); // the last word of a path
    let ci = s.r.c[1].as_ref().unwrap();
    let mut x = a.clone();
    x.proof = prove_unchecked(
        s.fe,
        ci,
        &s.fe.key(&ci.vk),
        wallet_witness(&ci.sh, 5),
        &[1; 4],
        &mut Trace { idle: Some(1), ..Default::default() },
    )
    .unwrap();
    refused(2, &[&a, &x], h);
    let mut x = b.clone();
    *x.acc.last_mut().unwrap() ^= 1;
    refused(3, &[&x, &b], Forge { solve: true, ..h });
    // a child whose circuit ran under another key, proved under the registry key
    let mut t = system(Front::Skew);
    t.r.key[0] ^= 1;
    let k = t.merge_under(&s.r.key, 2, &[&a, &a], h, &mut Trace::default()).unwrap();
    assert!(!s.verify_parts(&k, 8).0);
    refused(3, &[&k, &k], Forge { key: Some(t.r.key), solve: true, ..h });
}

/// Lemma 5: an accumulator for 11 block variables and one bit of id enters a registry with 12 and two.
#[test]
fn the_registry_grows() {
    let wrap = |sh: &str, child, ib| Node { sh: Shape::parse(sh), k: 1, child, two: false, ib };
    let s = System::new(
        Front::Skew,
        vec![(1, wallet_circuit(&wallet_shape()))],
        vec![
            (2, wrap("11,52,1,0,0,0,400,6,12,44,18,4,12,27,18@6", 1, 1)),
            (3, wrap("12,52,1,0,0,0,256,6,14,39,19,5,13,24,21@2", 2, 2)),
        ],
    );
    let b = merge(&s, 2, &[&wallet_proof(&s, true)], Forge::default()).unwrap();
    let c = merge(&s, 3, &[&b], Forge::default()).unwrap();
    assert_eq!((b.acc.len() / 3, c.acc.len() / 3), (2 * 11 + 36 + 1, 2 * 12 + 36 + 2));
    assert!(s.verify(&b, 8) && s.verify(&c, 8));
}
