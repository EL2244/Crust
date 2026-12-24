//! The fold of the witness against the sum over its stored words.
use super::*;
use crate::boolean::opening::kernels::tests::*;
use crate::boolean::opening::kernels::to_scalars;
use crate::boolean::tail::Tail;
use crate::boolean::tests::words;
use crate::boolean::witness::fill_units;

/// Three units of three rounds in lanes of 512 steps. The first takes a public word of each slot. Each lane uses
/// its first 200 steps and the rounds of the last unit, and lane 27 holds free words at the steps of units.
fn circuit(last: usize) -> Circuit {
    let unit = |(p, t0): (usize, usize)| Unit {
        t0,
        rc: keccak::RC[21..].to_vec(),
        input: core::array::from_fn(|l| WordExpr::word((l << 9) + 6 + p).xor(&WordExpr::constant(l as u64))),
    };
    let lanes = (0..25).chain([27]).map(|l| l << 9);
    let used = lanes.flat_map(|at| [(at, at + 200), (at + last, at + last + 3)]).collect();
    Circuit {
        tl: 9,
        units: [0, 130, last].into_iter().enumerate().map(unit).collect(),
        gen_rows: vec![],
        used,
    }
}

#[test]
fn the_fold_is_the_weighted_sum_of_the_used_words() {
    // Slots, active slots and the first slot of a run of equal ones; rows of the table; the start of the last unit.
    let shapes = [(6, 64, 64), (8, 256, 70), (8, 70, 256), (8, 128, 256), (7, 1, 128)];
    for ((n, active, run), (a, last)) in
        shapes.into_iter().zip([(9, 300), (8, 382), (8, 300), (0, 300), (3, 254)])
    {
        let c = circuit(last);
        let mut w = Witness::new(n, c.log_words());
        let drawn_words = words(1, 1 << (n + 8));
        for j in 0..1 << c.log_words() {
            // Words outside the used ranges are not zero, and add nothing.
            for i in 0..active {
                w.data[(j << n) + i] = drawn_words[((j % 256) << n) + i.min(run)].rotate_left(j as u32 >> 8)
            }
        }
        let public: Vec<[u64; 1]> = (0..active).map(|i| [drawn_words[i.min(run)]]).collect();
        (w.active, w.by_slot) = (active, BySlot::new(n, &[(0, 4)], &public));
        fill_units(&c, 0..3, &mut w);
        let eqc = drawn(2, 1 << (c.log_words() - a));
        let mut plain = vec![E::ZERO; 1 << (n + a)];
        for j in c.used.iter().flat_map(|r| r.0..r.1) {
            for i in 0..1 << n {
                plain[((j % (1 << a)) << n) + i] += eqc[j >> a] * K(w.get(j, i))
            }
        }
        let found = Tail::of(&w, &c.used);
        assert_eq!((found.tail() < 1 << n, found.zero_tail()), (n > 6, active < 1 << n));
        for t in [Tail::none(n), found] {
            on_pools(|| assert!(to_scalars(&fold_witness(&c, &w, &t, a, &eqc)) == plain, "{n} {active} {a}"))
        }
    }
}
