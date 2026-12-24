//! Tests of the steps from which circuits are written. Each lie is a witness that meets all rows but those of
//! one step, judged by the plain definition of a witness (aggregate-proof-system.md, section 5).
use super::context::{Circuit, Ctx, Shape, Wit, WitRecord};
use super::field::E;
use super::keccak::p12;
use super::layout::{ANDS, COLS, Layout};
use super::place::{Goal, place_fit};
use super::transcript::Verifier;
use super::{terms, tile};
use std::sync::Arc;

/// Items 1, 2, 3 and 6 of the definition, and item 5 without the state after six rounds.
fn holds(c: &Circuit, w: &[u64]) -> bool {
    let lay = c.lay;
    let mut v = vec![[E::ZERO; 4]; 1 << lay.m()];
    for (sel, x, y, e) in terms::entries(c) {
        v[x as usize][sel as usize] += e * E::from_k(w[lay.phys(y as usize)])
    }
    let gap = |r: &[E; 4]| r[0] * r[1] + r[2];
    let rows = v.chunks(16).enumerate().all(|(g, rows)| {
        let products = if g % 2 == 0 {
            rows.iter().all(|r| gap(r).is_zero())
        } else {
            rows.iter().map(gap).sum::<E>().is_zero()
        };
        products && rows.iter().all(|r| r[3].is_zero())
    });
    let calls = (0..lay.calls()).all(|n| {
        let out = p12(core::array::from_fn(|l| if l == 16 { 0 } else { w[lay.at(n, Layout::col_in(l))] }));
        (0..7).chain(17..25).all(|l| w[lay.at(n, Layout::col_out(l))] == out[l])
    });
    let mut ands =
        (lay.nb << lay.lu..(lay.nb + lay.na) << lay.lu).flat_map(|n| (0..ANDS).map(move |y| (n, y)));
    rows && calls && ands.all(|(n, y)| w[lay.at(n, 16 + y)] == w[lay.at(n, y)] & w[lay.at(n, 8 + y)])
}
/// A circuit placed from a run on Shape, and the witness of a run on values.
macro_rules! placed {
    ($c:ident, $lie:ident, $run:expr) => {{
        let (mut shape, $lie) = (Shape::new(), false);
        let $c = &mut shape;
        $run;
        let circuit = Arc::new(place_fit(shape, &Goal { lu: (4, 4), sl: 6, k0: None }));
        let held = circuit.clone();
        let witness = move |$lie: bool| {
            // SAFETY: the run is the code that recorded the circuit, and it has no parallel loop.
            let mut wit = unsafe { Wit::new(&held) };
            let $c = &mut wit;
            $run;
            wit.finish().w.to_vec()
        };
        assert!(holds(&circuit, &witness(false)));
        (circuit, witness)
    }};
}
/// Whether the honest witness still holds with these free words changed.
fn changed(c: &Circuit, mut w: Vec<u64>, flips: &[(usize, u64)]) -> bool {
    flips.iter().for_each(|&(word, by)| w[c.plan.wire[word] as usize] ^= by);
    holds(c, &w)
}

#[test]
fn bits_are_bits_and_give_their_word() {
    let (c, w) = placed!(c, _lie, {
        let x = c.stmt_word(1, 0x1234);
        c.bits(&x)
    });
    // The sum stays, since 2 times 1 and 1 times 2 cancel.
    assert!(!changed(&c, w(false), &[(0, 2), (1, 1)]));
    assert!(!changed(&c, w(false), &[(63, 1)]))
}
#[test]
fn hints_are_tied_to_their_values() {
    let (c, w) = placed!(c, _lie, {
        let (x, y) = (c.stmt_word(1, 5), c.stmt_word(2, 9));
        let (i, p) = (c.inv(&x), c.mul(&x, &y));
        let sum = c.add(&i, &p);
        c.fix(&sum);
        c.mul_kk(&x, &y);
        let both = [x, y];
        c.dot(&both, &both)
    });
    // The inverse and the product each move with the sum that reads them.
    let d = super::field::ED;
    for flips in
        [&[(0, 1), (2 * d, 1)][..], &[(d, 1), (2 * d, 1)], &[(2 * d, 1)], &[(3 * d, 1)], &[(3 * d + 1, 1)]]
    {
        assert!(!changed(&c, w(false), flips), "{flips:?}")
    }
}
#[test]
fn an_and_reads_both_operands() {
    let (c, w) = placed!(c, _lie, {
        let (x, y) = (c.stmt_word(1, 12), c.stmt_word(2, 10));
        c.and(&x, &y)
    });
    let at = |k: usize| c.plan.and[0] as usize + ((k * ANDS) << c.lay.lu);
    for (operand, bit) in [(0, 2), (1, 4)] {
        let mut lie = w(false);
        (lie[at(operand)], lie[at(2)]) = (lie[at(operand)] ^ bit, lie[at(2)] ^ bit);
        assert!(!holds(&c, &lie), "operand {operand}")
    }
}
#[test]
fn lanes_that_a_call_leaves_unset_are_zero() {
    let (c, w) = placed!(c, lie, {
        let (id, seven) = (c.open_call(), c.ck(7));
        (17..25).for_each(|l| c.slot_fix(id, l, &seven));
        c.slot_free(id, 0, 3);
        if lie {
            c.slot_free(id, 15, 1);
        }
        c.run_call(id)
    });
    assert!(!holds(&c, &w(true)))
}
#[test]
fn a_short_nonce_has_no_witness() {
    let passes = |nonce: u64| {
        let mut c = super::context::Native::new();
        Verifier::new_const(&mut c, &[nonce], 1).grind(&mut c, 5);
        c.result().is_ok()
    };
    let (good, bad) = ((0..999).find(|n| passes(*n)).unwrap(), (0..999).find(|n| !passes(*n)).unwrap());
    let (c, w) = placed!(c, lie, {
        let proof = [if lie { bad } else { good }];
        Verifier::new_const(c, &proof, 1).grind(c, 5)
    });
    assert!(!holds(&c, &w(true)))
}
/// Four equal iterations between other rows.
fn looped<C: Ctx>(c: &mut C, lie: usize) {
    let x = c.stmt_word(1, 6);
    let first = c.mul(&x, &x);
    let parts = c.each("loop", 4, |c, j| {
        let (id, h) = (c.open_call(), c.hint_k(j as u64));
        (17..25).for_each(|l| c.slot_fix(id, l, &h));
        let out = c.run_call(id).o[0].clone();
        let and = c.and(&out, &x);
        let square = c.hint_e(c.val(&and).sq() + E::from_k((lie == j).into()));
        c.assert_mul(&and, &and, &square, "square");
        c.dot(&[square, h], &[first.clone(), out])
    });
    let sum = c.sum(&parts);
    c.fix(&sum);
}
#[test]
fn tiled_iterations_state_the_same_relation() {
    let record = || {
        let mut shape = Shape::new();
        looped(&mut shape, 9);
        shape
    };
    assert!(
        tile::solve(&mut record(), "loop", 3, 4, 6).is_none()
            && tile::solve(&mut record(), "other", 4, 4, 6).is_none()
    );
    let (lay, at) = tile::solve(&mut record(), "loop", 4, 4, 6).unwrap();
    assert!(at.call.windows(2).all(|n| n[1] == n[0] + 1) && at.call[0] % 4 == 0);
    assert!((0..3).all(|j| at.wire[4 + 9 * (j + 1)] == at.wire[4 + 9 * j] + COLS as u32));
    assert!(tile::finish(record(), "loop", 4, Layout { mi: lay.mi + 1, ..lay }, 6).is_none());
    let c = Arc::new(tile::finish(record(), "loop", 4, lay, 6).unwrap());
    for lie in [9, 0, 3] {
        // SAFETY: the run is the code that recorded the circuit, and it has no parallel loop.
        let mut wit = unsafe { Wit::new(&c) };
        looped(&mut wit, lie);
        assert_eq!(holds(&c, &wit.finish().w), lie == 9)
    }
}
