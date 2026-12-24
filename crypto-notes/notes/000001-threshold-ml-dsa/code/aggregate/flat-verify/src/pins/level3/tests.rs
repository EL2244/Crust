//! Tests of the limits that the pins of category 3 keep, and of their largest counts of rounds.

use super::*;
use crate::pins::Few;
use crate::pins::Level;

/// Each limit holds at its edge and fails one step past it, and each pin's largest count of rounds is fixed.
#[test]
fn each_limit_has_its_edge() {
    fn levels(q: &mut Pin, list: &[Level]) {
        let s = &mut q.opening;
        (s.levels, s.grinding) = (Few::of(list), Few::of(&[1; 4][..list.len() + 1]))
    }
    fn shape(q: &mut Pin, n: usize, r: usize, [lo, kw, nc]: [usize; 3]) {
        let s = &mut q.opening;
        (q.n, q.row_bits) = (n, r);
        (s.row_slot_bits, s.column_word_bits, s.word_blocks) = (lo, kw, nc)
    }
    let edges: [fn(&mut Pin, usize); 25] = [
        |q, x| q.opening.grinding = Few::of(&[1, 1][..1 + x]),
        |q, x| shape(q, 6, 5, [6 + x, 3, 7]),
        |q, x| shape(q, 6, 5, [5 + x, 10 + x, 1]),
        |q, x| shape(q, 6, 5, [2, 3, 1 - x]),
        |q, x| shape(q, 6, 5, [3, 3, 8 + x]),
        |q, x| shape(q, 6, 4 - x, [2, 3, 7]),
        |q, x| shape(q, 6, 10 + x, [2, 3, 7]),
        |q, x| shape(q, 16 + x, 12 + x, [9 + x, 3, 1]),
        |q, x| shape(q, 6, 5, [6, 8, 128 + x]),
        |q, x| shape(q, 6 + x, 5, [2, 3, 8]),
        |q, x| shape(q, 10, 6 - x, [6, 3, 7]),
        |q, x| q.opening.log_inv_rate = 15 + x,
        |q, x| q.opening.log_inv_rate = 1 - x,
        |q, x| q.opening.queries = 1 - x,
        |q, x| q.opening.queries = 512 + x,
        |q, x| q.opening.grinding = Few::of(&[63 + x as u32]),
        |q, x| q.grind_first = 63 + x as u32,
        |q, x| q.grind_roots = 63 + x as u32,
        |q, x| {
            levels(q, &[level(0, 1, 1); 3]);
            let s = &mut q.opening;
            (s.levels.len, s.grinding.len) = (3 + x, 4 + x)
        },
        |q, x| levels(q, &[level(2, 1, 1), level(4 + x, 2, 1)]),
        |q, x| levels(q, &[level(6 + 4 * x, 1, 1)]),
        |q, x| levels(q, &[level(2, 2, 1), level(2, 1 - x, 1)]),
        |q, x| levels(q, &[level(2, 2, 1), level(2, 3, 128 + x)]),
        |q, x| levels(q, &[level(0, 1 + 59 * x, 1)]),
        |q, x| {
            q.opening.log_inv_rate = 15;
            levels(q, &[level(0, 15, 1), level(6, 1, 1)][..1 + x])
        },
    ];
    for (i, change) in edges.into_iter().enumerate() {
        let keeps = |x: usize| {
            let mut q = PINS[4];
            (q.opening.log_inv_rate, q.opening.queries) = (1, 9);
            change(&mut q, x);
            q.keeps_limits()
        };
        assert_eq!((keeps(0), keeps(1)), (true, false), "edge {i}")
    }
    let rounds = [409, 467, 501, 501, 400, 458, 492, 492];
    assert_eq!(PINS.each_ref().map(Pin::most_rounds), rounds);
}
