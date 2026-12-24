//! Small towers with parameters that give no security: honest proofs, flipped bits, false statements and cheating provers.
use tower::{blake2s::*, layer::Fault, rounds::LayeredFront, tower::*};

const POLY0: &str = "layer test=poly L=20 D=5 k=60 r=32 eta=2 e=20 s0=30 g1=2 q=3 draw=subsets trees=5x3,4x1 nodes=15 s=100 frob=10,10 folds=6,6 tail=9 kfrob=10,10 vs=2";
const PIN0: &str = "layer test=pin L=20 D=5 k1=10 k2=6 r=32 eta=2 t=101 a=90 g1=2 gproj=2 q=3 draw=strata trees=5x3 nodes=15 s=96 frob=10,10 folds=6,6 tail=9 kfrob=10,10 vs=2";
const POLY1: &str = "layer test=poly L=21 D=4 k=400 r=64 eta=2 e=20 s0=30 g1=2 q=3 draw=subsets trees=5x4 nodes=14 s=90 sched=1,2x8 inv=22 frob=10,9 folds=8,8,8 tail=9 kfrob=12,7 vs=2";
const POLY2: &str = "layer test=poly L=25 D=4 k=200 r=45 eta=2 e=20 s0=30 g1=2 q=4 draw=subsets trees=12x3 nodes=0 s=90 sched=4,8x2 inv=35 frob=2 folds=2 tail=5 kfrob=2 vs=2";
const PIN2: &str = "layer test=pin L=25 D=4 k1=20 k2=10 r=45 eta=2 t=101 a=300 g1=2 gproj=2 q=4 draw=subsets trees=12x3 nodes=36 s=90 sched=4,8x2 inv=22 frob=2 folds=2 tail=5 kfrob=2 vs=2";

fn run(head: &str, layers: &[&str]) {
    let t = Tower::new(&format!("tower lam=20 {head}\n{}", layers.join("\n")));
    let msg = [7u8; 128];
    let e = t.fields[0].as_ref().unwrap();
    let with = |x: [u8; 32], f: &dyn Fn(&LayeredFront<Blake2s>, &Blake2s)| {
        let rel = Blake2s::new(2, x);
        let batch = |mut c: tower::stream::Stream| {
            let mut v = 0;
            let a = rel.claim(e, &c.els(e, rel.equations().div_ceil(e.s as usize)), &mut v);
            (a, v)
        };
        f(
            &LayeredFront {
                rel: &rel,
                e,
                plan: plan(&t.layers[0].p),
                equations: rel.equations(),
                describe: x.to_vec(),
                batch: Box::new(batch),
            },
            &rel,
        );
    };
    let x = blake2s(&msg);
    with(x, &|front, rel| {
        let (proof, _) = t.prove(&x, front, &rel.wires(&msg), Fault::default());
        assert!(t.verify(&x, front, &proof));
        for b in (0..8 * proof.len()).step_by(8 * proof.len() / 150 | 1) {
            let mut p = proof.clone();
            p[b / 8] ^= 1 << (b % 8);
            assert!(!t.verify(&x, front, &p), "bit {b}");
        }
        assert!(!t.verify(&x, front, &proof[..proof.len() - 1]) && !t.verify(&x, front, &[&proof[..], &[0]].concat()));
        // one message of one layer altered before it is hashed, the rest honest
        for l in 0..layers.len() {
            let n = if l == 0 { t.layers[0].info(front).len() } else { 12 };
            for i in 1..n {
                let (p, _) = t.prove(&x, front, &rel.wires(&msg), Fault { flip: Some((l as u8, i, 37 * i + 5)) });
                assert!(!t.verify(&x, front, &p) || p == proof, "layer {l} message {i}");
            }
        }
    });
    let mut y = x;
    y[3] ^= 1;
    with(y, &|front, rel| assert!(!t.verify(&y, front, &t.prove(&y, front, &rel.wires(&msg), Fault::default()).0)));
}
#[test]
fn poly_poly() {
    run("keccak=24 chain=0", &[POLY0, POLY2]);
}
#[test]
fn pin_pin_chain() {
    run("keccak=24 chain=1", &[PIN0, PIN2]);
}
#[test]
fn three_layers() {
    run("keccak=24 chain=1", &[PIN0, POLY1, POLY2]);
}
#[test]
fn seeded() {
    let sig = |n: usize| format!(" gseed={} sigma={}", vec!["3"; n].join(","), vec!["77"; n].join(","));
    run(
        "keccak=12 chain=1 seeds=1",
        &[&(PIN0.to_string() + &sig(12)), &(POLY1.replace("x8", "x4") + &sig(17)), &PIN2.replace("4,8x2", "2,4x2").replace("r=45", "r=60")],
    );
}
#[test]
fn sorted() {
    let levels = (0..13).map(|j| if j < 4 { "220/3/2" } else { "230/1/0" }).collect::<Vec<_>>().join(",");
    run("keccak=24 chain=1 sorted=1", &[POLY0, &format!("{POLY2} blocks=2 levels={levels}")]);
}
#[test]
fn arity_one_is_no_round() {
    use tower::rounds::{fold_plan, frob_plan};
    assert_eq!((fold_plan(9, &[2, 1], 5), frob_plan(90, &[10, 1, 9])), (vec![(2, 5)], vec![(90, 9), (9, 1)]));
}
#[test]
fn id_names_the_base_circuit() {
    let text = format!("tower lam=20 keccak=24\n{}", PIN2.replace("r=45", "r=9"));
    assert!(Tower::over(&text, &[1; 32]).id != Tower::over(&text, &[2; 32]).id);
}
#[test]
#[should_panic]
fn six_last_trees() {
    Tower::new(&format!("tower lam=20 keccak=24\n{}", POLY2.replace("12x3", "12x6")));
}
#[test]
fn one_layer() {
    run("keccak=24 chain=0", &[&PIN2.replace("r=45", "r=9")]);
}
