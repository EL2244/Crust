//! The argument of the tossed form, on the same witnesses. It has one level.
use super::*;
use glaze_joined::form::{TOSSED_BLOCK as T, WIDE};
use glaze_joined::relation::tossed::{self, FIRST, Fixed, SECOND};
use glaze_joined::tossed::{coefficients, positions};

fn gamma(w: &World, n: u8) -> Vec<Vec<Fp>> {
    coefficients(&[n; 64], &w.context)
}

fn places(n: u8) -> [usize; 10] {
    positions(&[n; 64], 0, &[1; 64], &[2; 32], 0).expect("ten words")
}

/// The root, what List binds, and the first part of an honest prover.
fn honest(w: &World) -> ([u8; 64], Opened, Fixed) {
    let (root, cap) = tossed::root(&w.block());
    let block = tossed::digest(&w.block(), &root, &gamma(w, 0));
    let leaf = relation::leaves(&w.block(), w.attempt, std::slice::from_ref(&w.pre))[0];
    let fixed = tossed::fix(&w.statement(), &w.block(), &cap, &gamma(w, 0), &w.pre, w.radius, &[7; 32]);
    (root, Opened { block, leaf }, fixed.expect("a first part"))
}

/// Whether the cheater's proof holds for what it listed and fixed.
fn passes(w: &World, witness: &[Fp], cheat: &Cheat) -> bool {
    let (root, listed, fixed) = tossed::lab::fix(&w.statement(), &w.block(), &gamma(w, 0), witness, cheat);
    let string = fixed.string;
    let proof = fixed.open(&places(0));
    tossed::verify(&w.statement(), &root, &gamma(w, 0), &places(0), &proof) == Some((listed, string))
}

#[test]
fn honest_proofs_pass_on_their_own_coins_alone() {
    let mut bytes = 0;
    for n in 0..8 {
        let w = world(n);
        let (root, listed, fixed) = honest(&w);
        let (string, st, proof) = (fixed.string, w.statement(), fixed.open(&places(n as u8)));
        let holds = |r: &[u8; 64], g: u8, p: u8, x: &[u8]| {
            tossed::verify(&st, r, &gamma(&w, g), &places(p), x) == Some((listed, string))
        };
        assert!(holds(&root, 0, n as u8, &proof) && (proof.len() - FIRST - SECOND).is_multiple_of(48));
        assert!(!holds(&root, 1, n as u8, &proof) && !holds(&root, 0, 99, &proof));
        assert!(!holds(&[0; 64], 0, n as u8, &proof) && !holds(&root, 0, n as u8, &proof[..FIRST - 1]));
        assert!(!holds(&root, 0, n as u8, &[&proof[..], &[0]].concat()));
        let edges = [FIRST - 1, FIRST, proof.len() - 1];
        for at in (n as usize..proof.len()).step_by(811).chain(edges) {
            let mut bad = proof.clone();
            bad[at] ^= if edges.contains(&at) { 128 } else { 1 << (at % 8) };
            assert!(!holds(&root, 0, n as u8, &bad), "{at}");
        }
        // The unused bit of the first part, and the string as the specification forms it.
        let mut bad = proof.clone();
        bad[FIRST - 1] ^= 128;
        assert!(tossed::verify(&st, &root, &gamma(&w, 0), &places(n as u8), &bad).is_none());
        let (mut x, mut due) = (mldsa::keccak::Xof::labelled(b"glaze-tossed/first"), [0; 64]);
        x.absorb_string(&w.context);
        x.absorb(&[&listed.block[..48], &w.binding, &proof[..FIRST]].concat());
        x.finish().squeeze(&mut due[..48]);
        assert_eq!(string, due);
        bytes += proof.len();
    }
    assert!((16_000..16_702).contains(&(bytes / 8)));
    // The string reads context, digest, binding and first part, and other inputs are refused.
    let (w, mut other) = (world(1), world(1));
    other.binding[0] ^= 1;
    assert!(honest(&w).2.string != honest(&other).2.string);
    let (cap, g) = (tossed::root(&w.block()).1, gamma(&w, 0));
    let fix =
        |cap: &[u8], radius| tossed::fix(&w.statement(), &w.block(), cap, &g, &w.pre, radius, &[7; 32]).err();
    assert_eq!((fix(&cap[1..], w.radius), fix(&cap, w.radius + 99)), (Some(Fail::Form), Some(Fail::Witness)));
    // A statement out of range, or on the wide layout, is refused on both sides.
    let (root, _, fixed) = honest(&w);
    let proof = fixed.open(&places(0));
    for change in [|x: &mut World| x.shifts[0] += 32, |x: &mut World| x.numbers.layout = WIDE] {
        let mut x = world(1);
        change(&mut x);
        assert!(tossed::verify(&x.statement(), &root, &g, &places(0), &proof).is_none());
        let made = tossed::fix(&x.statement(), &x.block(), &cap, &g, &x.pre, x.radius, &[7; 32]);
        assert_eq!(made.err(), Some(Fail::Form));
    }
    let wide = Block { layout: WIDE, ..w.block() };
    assert_eq!(tossed::fix(&w.statement(), &wide, &cap, &g, &w.pre, w.radius, &[7; 32]).err(), Some(Fail::Form));
    assert_eq!((FIRST, SECOND), (7358, 4736));
    other.context[0] ^= 1;
    let foreign = tossed::fix(&other.statement(), &w.block(), &cap, &g, &w.pre, w.radius, &[7; 32]);
    assert_eq!(foreign.err(), Some(Fail::Form));
}

/// Each of the 434 constraints gives one value on both layouts, on uniform entries.
#[test]
fn each_constraint_keeps_its_value_on_the_new_places() {
    let (w, mut d) = (world(2), Draw::new("glaze-tossed/test", &[]));
    let entries: Vec<Fp> = (0..833).map(|_| Fp::new(d.below(P))).collect();
    for k in 0..434 {
        let (wide, narrow) = tossed::lab::misses(&w.statement(), &entries, k);
        assert!(wide == narrow && wide != Fp::ZERO, "{k}");
    }
}

#[test]
fn false_statements_and_masks_are_refused() {
    let mut w = world(3);
    let witness = w.witness();
    assert!(passes(&w, &witness, &Cheat::default()));
    let bits = relation::bits_at(&L);
    for place in [bits, bits + 100, bits + 214] {
        let two = |v: &mut [Fp]| v[place] = f(2);
        assert!(!passes(&w, &witness, &Cheat { mask: Some(&two), ..Default::default() }), "{place}");
    }
    for place in [at::PAD, at::RADIUS, at::PHI + 127, at::E + 3, at::TOP, at::FIRST, at::A + 256, at::MU] {
        let more = |v: &mut [Fp]| v[place] += Fp::ONE;
        assert!(!passes(&w, &witness, &Cheat { witness: Some(&more), ..Default::default() }), "{place}");
    }
    let kappa = |v: &mut [Fp]| v[at::KAPPA + 5] += Fp::ONE;
    assert!(!passes(&w, &witness, &Cheat { mask: Some(&kappa), ..Default::default() }));
    assert!(!passes(&w, &witness, &Cheat { shift: 1, ..Default::default() }));
    assert!(!passes(&w, &witness, &Cheat { long: true, ..Default::default() }));
    w.score += f(1 << 33);
    assert!(!passes(&w, &witness, &Cheat::default()));
}

/// The errors of proofs/glaze-tossed-proof.md, Table 1, from the layout.
#[test]
fn the_errors_are_those_of_the_proof() {
    let (leaves, degree) = (1u64 << T.log_leaves, T.test_length() as u64 - 1);
    let test = log2_binom(leaves, degree + 2) - T.tests as f64 * LOG_P;
    let opened = log2_binom(degree, T.positions as u64) - log2_binom(leaves, T.positions as u64);
    let points = log2_binom(T.degree() as u64, 5) - log2_binom(P - (1 << 20), 5) - T.work[0] as f64;
    assert!(test < -112.9 && opened < -84.55 && points < -199.3 && T.points == 5 && T.combinations == 5);
    assert!(test > -113.0 && opened > -84.6 && T.width as f64 * LOG_P > 658.0);
}
