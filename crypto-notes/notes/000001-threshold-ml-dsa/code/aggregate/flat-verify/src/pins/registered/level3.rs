//! The registered form's parameters at category 3 (round target 203 bits).
//!
//! The numbers follow moraine-flat-registered.md, section 4 (the table for category 3), and the system bytes
//! follow moraine-flat.md, section 1.
use super::Folds;
use super::RegisteredPin;
use super::row_bits_over_fp;
use crate::pins::Form;
use crate::pins::Pin;
use crate::pins::Rounding;
use crate::pins::Schedule;
use crate::pins::level;
use crate::pins::one;
use crate::pins::three;
use crate::pins::two;
use crate::registered::LOG_PLACES;

/// Returns the registered form's parameters at category 3 for the class of `2^n` indices and the given digest.
pub(super) const fn registered_class(digest: Rounding, n: usize) -> RegisteredPin {
    // Each arm holds (tq, gr), C1's (lo, rate, queries), C2's (m1, rate, queries), the levels and `pow_l`.
    let (tree, c1, c2, (levels, grinding)) = match n {
        6 => ((17, 17), (0, 7, 53), (10, 10, 37), one(level(5, 10, 37), [19, 19])),
        8 => ((21, 15), (2, 6, 61), (13, 8, 46), two(level(4, 8, 46), level(4, 12, 31), [21, 20, 18])),
        10 => ((26, 22), (3, 7, 52), (14, 8, 46), two(level(5, 10, 37), level(4, 13, 28), [22, 19, 22])),
        12 => (
            (36, 24),
            (6, 5, 72),
            (16, 8, 45),
            three(level(5, 8, 45), level(4, 12, 30), level(3, 15, 24), [24, 24, 24, 24]),
        ),
        _ => (
            (60, 24),
            (8, 5, 72),
            (18, 7, 52),
            three(level(5, 8, 45), level(4, 11, 33), level(4, 15, 24), [24, 24, 23, 24]),
        ),
    };
    // The row bits r are 4, 5, 6 and 7 for n from 6 to 12, and 9 at n = 14.
    let r = if n == 14 { 9 } else { n / 2 + 1 };
    // The first argument is e = n + 6 - r, and `top` leaves room for the unreduced exponents of the bases.
    let top = row_bits_over_fp(n + LOG_PLACES - r, r);
    RegisteredPin {
        base: Pin {
            // The system bytes are 214 to 222 when rounded and 246 to 254 when unrounded.
            byte: 208 + n as u8 + 32 * digest as u8,
            form: Form::Whole,
            digest,
            n,
            row_bits: r,
            // Step 2 grinds 11 bits at category 3, and step 9 grinds top - 52.
            grind_first: 11,
            grind_roots: top as u32 - 52,
            // Tree 1 has kw = 0 and nc = 1.
            opening: Schedule {
                row_slot_bits: c1.0,
                column_word_bits: 0,
                word_blocks: 1,
                log_inv_rate: c1.1,
                queries: c1.2,
                levels,
                grinding,
            },
        },
        queries: tree.0,
        grind_queries: tree.1,
        folds: Folds { log_rows: c2.0, log_inv_rate: c2.1, queries: c2.2 },
        top,
    }
}
