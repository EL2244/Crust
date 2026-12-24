//! The parameters of the registered form at category 1, whose rounds meet the target of 142 bits.
//! They follow moraine-flat-registered.md, section 4, and the grinding of moraine-flat.md, section 9.
use super::Folds;
use super::RegisteredPin;
use super::row_bits_over_fp;
use crate::pins::Form;
use crate::pins::Pin;
use crate::pins::Rounding;
use crate::pins::Schedule;
use crate::pins::level;
use crate::pins::three;
use crate::pins::two;
use crate::registered::LOG_PLACES;

/// The grinding in the rounds of step 3, which is none for the registered form.
pub const GRIND_ROUNDS: u32 = 0;
/// The list parameters at which the analysis of round errors reads C1's code and C2's, for 2^n slots.
///
/// No check reads them.
pub const fn lists(n: usize) -> (u64, u64) {
    match n {
        6 | 8 => (64, 64),
        10 => (64, 35),
        12 => (56, 56),
        _ => (45, 45),
    }
}
/// Returns the parameter set of the registered form at category 1 for a class of 2^n slots.
pub(super) const fn registered_class(digest: Rounding, n: usize) -> RegisteredPin {
    // Each arm holds tree 0's queries and grinding (tq, gr), C1's lo, rate and queries, C2's m1, rate and
    // queries, the levels of the opening, and pow_l at each of its boundaries.
    let (tree, c1, c2, (levels, grinding)) = match n {
        6 => ((11, 22), (0, 7, 35), (11, 9, 27), two(level(4, 9, 27), level(3, 12, 21), [21, 21, 17])),
        8 => ((14, 17), (2, 6, 40), (13, 8, 30), two(level(4, 9, 27), level(4, 12, 21), [23, 21, 17])),
        10 => (
            (17, 24),
            (4, 6, 40),
            (15, 9, 27),
            three(level(4, 9, 27), level(4, 12, 20), level(3, 14, 18), [23, 21, 23, 17]),
        ),
        12 => (
            (24, 23),
            (6, 6, 39),
            (17, 7, 34),
            three(level(5, 8, 30), level(4, 12, 20), level(4, 14, 17), [26, 23, 23, 24]),
        ),
        _ => (
            (39, 26),
            (7, 6, 39),
            (18, 7, 34),
            three(level(5, 9, 26), level(4, 12, 20), level(4, 15, 16), [26, 26, 23, 24]),
        ),
    };
    // The count r of row bits is n / 2 + 1, and 9 at n = 14.
    let r = if n == 14 { 9 } else { n / 2 + 1 };
    // With e = n + 6 - r, top leaves room in the words of Vc_y for the exponents, which are not reduced.
    let top = row_bits_over_fp(n + LOG_PLACES - r, r);
    RegisteredPin {
        base: Pin {
            // System bytes 140 to 148 for a rounded digest and 172 to 180 for an unrounded one.
            byte: 134 + n as u8 + 32 * digest as u8,
            form: Form::Whole,
            digest,
            n,
            row_bits: r,
            // Step 2 grinds no bits at category 1.
            grind_first: 0,
            // Step 9 grinds top - 49 bits at category 1.
            grind_roots: top as u32 - 49,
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
