//! What the registered form adds to the closing tests. Its slots hold tr, and its circuit hashes words(M') to mu.
//! It follows moraine-flat.md, section 5 (the Boolean half), and moraine-flat-registered.md, section 3, step 13.
use super::Message;
use super::fixed::*;
use super::forms::subset;
use super::table;
use crate::e::E;
use crate::e::eq_at;
use crate::e::eq_eval;
use crate::e::eq_table;

/// The part of the message words that are inputs of units 0 and 1.
fn on_units(message: &Message, bits: &[E], index: &[E]) -> E {
    let mut sum = E::ZERO;
    for i in 0..MESSAGE_WORDS - 1 {
        sum += subset(bits, message[i]) * eq_at(index, public_lane(i))
    }
    sum
}
/// Evaluates the one row words(M') of the message table at the row point (bit, c, index), before the factor sel.
/// With no message it is zero.
pub(super) fn value(message: Option<&Message>, row: &[E]) -> E {
    let Some(message) = message else { return E::ZERO };
    let (bits, c, index) = (eq_table(&row[..6]), row[6], &row[7..]);
    // The last word is the constant of generic row 0 (c = 0); the others are inputs of units (c = 1).
    let long = subset(&bits, message[MESSAGE_WORDS - 1]) * eq_at(index, PUBLIC_LONG);
    c * on_units(message, &bits, index) + c.plus_one() * long
}

// Both word numbers end in three zero bits, so their low three bits equal l.
const _: () = assert!(MU_AT.is_multiple_of(8) && COMPUTED_MU_AT.is_multiple_of(8));
/// Evaluates the registered form's `T` and `Kc` at the row and column points, weighted by `lambda`.
///
/// The registered form's `T` differs from the whole form's in unit `MU_UNIT` alone. Its input `l < 8` reads
/// word `COMPUTED_MU_AT + l` in place of `MU_AT + l`, bit by bit. Adding the entries at both words swaps them.
fn registered_at(row: &[E], column: &[E], lambda: E) -> E {
    let (bit, c, index) = (&row[..6], row[6], &row[7..]);
    let (word, source) = (&column[..LOG_WORDS], &column[LOG_WORDS..]);
    // Unit inputs have index 32 u + l, so index >> 3 = 4 u selects the inputs l < 8 of unit u.
    let inputs = c * eq_at(&index[3..], 4 * MU_UNIT) * eq_eval(&index[..3], &word[..3]);
    let words = eq_at(&word[3..], MU_AT / 8) + eq_at(&word[3..], COMPUTED_MU_AT / 8);
    // The change touches T alone, which carries the weight 1 + lambda; Kc is the same in both forms.
    table::at(row, column, lambda) + lambda.plus_one() * inputs * words * eq_eval(bit, source)
}

/// The right side of the test on `T` and `Kc`, in the registered form or in the whole forms.
pub(super) fn pinned(registered: bool, row: &[E], column: &[E], lambda: E) -> E {
    if registered { registered_at(row, column, lambda) } else { table::at(row, column, lambda) }
}

#[cfg(test)]
mod tests;
