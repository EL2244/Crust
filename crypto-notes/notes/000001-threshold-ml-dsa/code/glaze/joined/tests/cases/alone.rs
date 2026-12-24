//! Each row of the test of shortness and each bit of the key block refuses alone.
use super::*;

/// A true witness, with one entry of z moved by one. The verifier that skips the bound on z refuses it too.
#[test]
fn each_row_of_the_test_refuses_alone() {
    let w = world(26);
    let (truth, unbounded) = (w.witness(), Cheat { long: true, ..Cheat::default() });
    let play = |row: usize, shift: i64| {
        let (listed, proof) =
            lab::prove(&w.statement(), &w.block(), &truth, &Cheat { shift, row, ..Cheat::default() });
        [relation::verify(&w.statement(), &proof), lab::verify(&w.statement(), &proof, &unbounded)]
            .map(|seen| seen == Some(listed))
    };
    assert_eq!(play(L.test.rows - 1, 0), [true; 2]);
    for row in 0..L.test.rows {
        assert_eq!(play(row, 1), [false; 2], "{row}");
    }
}

/// All bits are zero in this key. A digit of 2 with its tie fails at each place, and random bits with their tie pass.
#[test]
fn each_bit_of_the_key_block_refuses_alone() {
    let mut w = world(62);
    w.kappa = [-364; 128];
    w.kappa[0] = -29_524;
    let places =
        Vec::from_iter((0..128).flat_map(|t| (0..if t == 0 { 16 } else { 10 }).map(move |i| (t, i))));
    assert_eq!(places.len(), 1286);
    let play = |digits: &[i64]| {
        let mut kappa = w.kappa;
        for (&(t, i), digit) in places.iter().zip(digits) {
            kappa[t] += (digit * range::weight(2 * -w.kappa[t] as u64, i) as i64) as i32;
        }
        let tie = keyblock::tie(&kappa, &w.nu, &w.upsilon);
        let change = |v: &mut [Fp]| v[4..].iter_mut().zip(digits).for_each(|(x, &digit)| *x = f(digit));
        let (d, p) = keyblock::lab::changed(&w.block(), &change, &w.binding, &w.upsilon, &tie);
        keyblock::verify(&L, &w.context, &d, &w.binding, &w.upsilon, &tie, &p)
    };
    let mut d = Draw::new("glaze-joined/test", &[b"bits"]);
    assert!((0..16).all(|_| play(&Vec::from_iter(places.iter().map(|_| d.below(2) as i64)))));
    std::thread::scope(|scope| {
        for first in 0..4 {
            let (play, count) = (&play, places.len());
            scope.spawn(move || {
                for place in (first..count).step_by(4) {
                    let digits = Vec::from_iter((0..count).map(|p| 2 * (p == place) as i64));
                    assert!(!play(&digits), "{place}");
                }
            });
        }
    });
}
