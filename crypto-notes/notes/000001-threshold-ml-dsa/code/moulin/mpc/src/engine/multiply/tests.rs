use super::super::sample::{big, near};
use super::super::stated::PM;
use super::*;
use crate::engine::tests::fifths;
use crate::layout::Layout;
use crate::testing::tape;

/// The product mask hardly shows in the bits that leave, so it is read where it is added: the sum with ow lies within
/// P/2 of the draw pm of this pair, and is ow + hm mod P.
#[test]
fn a_product_is_masked_by_the_draw_of_its_pair() {
    let draws = Draws::fresh(tape("masks"));
    let own = Vec::from_iter((0..N as i128).map(|i| (i - 9_000) << 100));
    let hm = Vec::from_iter((0..N as i64).map(|i| (i - 5_000) << 29));
    for p in [0, 1, 64, 191] {
        let (mut x, pm) = (Residues::zero(Modulus::Q1, N), big(&draws, "pm", p, fifths(PM), N));
        mask(&mut x, &own, &hm, &draws, p);
        for i in 0..N {
            let near = x.centred(i).add(I192::from_i128(own[i]));
            assert!(near.sub(pm[i]).above(I192::from_i64(P as i64 / 2)) == 0);
            assert_eq!(FIELD.of_big(x.centred(i)), FIELD.of(hm[i]));
        }
    }
}

/// On chosen ciphertexts the sent value lies at the edge of its rounding, two steps above or below it, just if send adds
/// the mask of each pair. Ciphertext 0 is 1, and the secrets and phases are 0.
#[test]
fn send_adds_the_mask_of_each_pair() {
    let (draws, layout, mut crs) =
        (Draws::fresh(tape("edge")), Layout::new(3, &[[0, 1], [0, 2]], &[], 3, 4), Crs::new());
    crs.expand_for(None, &[1, 2], &layout);
    let (edge, mut ct) = (Modulus::Q1.value().shr(form(2).bits + 1), vec![Residues::zero(Modulus::Q1, N); 3]);
    (0..4).for_each(|g| ct[0].row_mut(g)[0] = 1);
    for p in 0..2 {
        let (hm, pm) = (from_slots(&uniform(&draws, "hm", p, N)), big(&draws, "pm", p, fifths(PM), N));
        for (g, i) in (0..4).flat_map(|g| (0..N).map(move |i| (g, i))) {
            let (prime, step) = (PRIMES[g], I192::from_i64(if i % 3 == 0 { 2 } else { -2 }));
            let at = prime.mul(prime.of_big(edge.add(step)), prime.of(P as i64));
            ct[1 + p].row_mut(g)[i] = prime.sub(at, prime.of_big(near(pm[i], Fp::from_i64(hm[i]))));
        }
    }
    let setting = Setting { seed: None, layout, parties: vec![1, 2], place: 0 };
    let (field, _) =
        send(&setting, &crs, &draws, &ct, &vec![0; 3 * N], Pairs::new(0, &vec![0; N], &vec![0; N]));
    let sent = Vector { count: 2 * N, ..form(2) }.read_words(&field);
    assert!((0..2 * N).all(|i| sent[i] == (i % N).is_multiple_of(3) as u64));
}
