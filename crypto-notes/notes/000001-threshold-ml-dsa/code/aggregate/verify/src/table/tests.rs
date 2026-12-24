//! The tie of each term list to the pieces that its key hashes, and lists spoilt for the tests of loading.
use crate::field::E;
use crate::pins::pin::Pin;
use crate::pins::*;
use crate::table::decode::decode;
use crate::table::terms::{Terms, term_key};
use alloc::vec::Vec;

/// The list with the coefficients of some tables multiplied by one constant.
pub(crate) fn spoilt(t: &Terms<4>, tables: impl Fn(u32) -> bool) -> Terms<4> {
    let mut bad = t.clone();
    bad.terms.iter_mut().filter(|x| tables(x.ty)).for_each(|x| x.coef = x.coef * E([2, 0, 0, 0]));
    bad.terms.sort_unstable_by_key(term_key);
    bad
}

/// The words of the matrices of one table, as outer proof, section 6, writes them.
fn matrix_words(t: &Terms<4>, table: u32) -> Vec<u64> {
    let mut entries = Vec::new();
    for x in t.terms.iter().filter(|x| x.ty == table) {
        let template = &t.templates[x.tpl as usize];
        for &(sel, r, c, v) in &template.entries {
            entries.extend((0..x.run.len).map(|i| {
                let row = ((x.run.r0 + x.run.sr * i) << template.rb) + u64::from(r);
                let column = ((x.run.c0 + x.run.sc * i) << 6) + u64::from(c);
                ((u64::from(sel), row, column), x.coef * v)
            }))
        }
    }
    entries.sort_unstable_by_key(|e| e.0);
    let mut out = Vec::new();
    for same in entries.chunk_by(|a, b| a.0 == b.0) {
        let ((sel, row, column), w) = (same[0].0, same.iter().fold(E::ZERO, |s, e| s + e.1).0);
        let code = match w {
            [0, 0, 0, 0] => continue,
            [1, 0, 0, 0] => 0,
            [_, 0, 0, 0] => 1,
            [0, 1, 0, 0] => 3,
            [0, 0, 1, 0] => 4,
            [0, 0, 0, 1] => 5,
            _ => 2,
        };
        out.push(sel + 4 * row + (code << 32) + (column << 35));
        out.extend(&w[..[0, 1, 4, 0, 0, 0][code as usize]])
    }
    out
}
fn pieces(t: &Terms<4>) -> Vec<u64> {
    let mut out = Vec::new();
    for table in 0..1 << t.lty {
        let words = matrix_words(t, table);
        out.push(words.len() as u64);
        for run in words.chunks(1 << 16) {
            out.extend(crate::inner_hash::hash::<4>(run, 0x20, 0).unwrap().words())
        }
    }
    out
}

#[test]
fn each_list_gives_its_pieces() {
    let outer = [&TWO_LAYER[..], &RING, &TREE_OUTER, &LEVEL3_PINS, &ANY_KEYS];
    let all: Vec<&Pin> = outer.into_iter().flatten().map(|p| &p.pin).chain(&TREE_MIDDLE).collect();
    let mut seen = Vec::new();
    for p in &all {
        if !seen.contains(&(p.terms(), p.pieces())) {
            seen.push((p.terms(), p.pieces()));
            let list = decode::<4>(p.terms()).unwrap();
            assert!(pieces(&list) == crate::words(p.pieces()).unwrap(), "label {:x}", p.label)
        }
    }
    assert_eq!((all.len(), seen.len()), (59, 31));
    let mut short = decode::<4>(all[0].terms()).unwrap();
    short.terms.remove(0);
    assert!(pieces(&short) != crate::words(all[0].pieces()).unwrap())
}

#[test]
fn a_damaged_file_does_not_decode() {
    let good = TWO_LAYER[0].pin.terms();
    let flipped = |at: usize| [&good[..at], &[good[at] ^ 1], &good[at + 1..]].concat();
    let count = 4 + good[4..].iter().position(|b| b & 128 == 0).unwrap();
    for bad in [&flipped(0), &flipped(3), &flipped(4), &flipped(count + 1), &good[..3], &good[..count + 4]] {
        assert!(decode::<4>(bad).is_err())
    }
    for at in (count + 2..good.len() - 8).step_by(good.len() / 24) {
        assert!(decode::<4>(&flipped(at)).ok() != decode::<4>(good).ok(), "byte {at}")
    }
}
