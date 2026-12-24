//! The words of the wide slots against ExpandA and the places of specs/unregistered-keys.md, section 4.
use super::*;
use crate::boolean::tests::words;

#[test]
fn slots_hold_their_records_and_matrices() {
    let (wide, n, first) = (Wide::build(), 7, 5);
    let rows: Vec<Row> = words(1, 55 * ROW).as_chunks().0.to_vec();
    let mut sig = Witness::new(n, SL + 5);
    sig.data.copy_from_slice(&words(2, 1 << (n + SL + 5)));
    sig.active = first + rows.len();
    // The pool hands out the memory of this buffer again, so words that are not written show.
    Buf::<u64>::pooled(1 << (n + TL + 5)).fill(!0);
    let w = Blocks::new(&wide, n, &rows, first).unwrap().with(&sig);
    assert!((0..32 << SL).all(|j| w.col(sig_word(j)) == sig.col(j)));
    let plane = |p: &[u32; 256], y: usize, e: usize| {
        (0..64).fold(0, |x, i| x | u64::from(p[64 * y + i] >> e & 1) << i)
    };
    for slot in [0, first - 1, first, 31, 32, sig.active - 1] {
        let row = slot.checked_sub(first).map(|i| rows[i]);
        let rho: Vec<u8> = (0..4).flat_map(|x| row.map_or(0, |r| r[x]).to_le_bytes()).collect();
        for x in 0..ROW - 8 {
            assert!(
                places(x).iter().all(|a| w.get(word_at(*a), slot) == row.map_or(0, |r| r[x])),
                "{slot} {x}"
            );
        }
        for b in 0..POLYS {
            let (r, c) = if row.is_some() { poly(b) } else { (0, 0) };
            let entry = mldsa::sample::expand_a_entry(rho[..].try_into().unwrap(), r, c);
            assert_eq!(w.get(word_at((b << BL) + D_AT), slot), (c + 256 * r) as u64);
            for (y, e) in (0..4).flat_map(|y| (0..PLANES).map(move |e| (y, e))) {
                let at = block_word(b, expand::OUT + y + 4 * e);
                assert_eq!(w.get(at, slot), plane(&entry, y, e), "{slot} {b}");
            }
        }
    }
    assert!(copies().all(|(to, from)| w.col(word_at(to)) == w.col(word_at(from))));
    let signature: std::collections::HashSet<usize> = (0..32 << SL).map(sig_word).collect();
    let idle = |j: usize| w.col(j)[sig.active..].iter().all(|x| *x == 0);
    assert!((0..32 << TL).filter(|j| !signature.contains(j)).all(idle));
}
