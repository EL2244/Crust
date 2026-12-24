//! The attack by the coordinator and party 2 on the pad between parties 1 and 3.
//!
//! Its functions take only what these two see, so none of them reads an honest secret.
use crate::receive::Form;
use crate::refresh::{DEALERS, Line};
use crate::{HALF, P, Q, add, mul, sub};

/// The attack makes a run pass exactly when the honest pad is at least this value.
pub const THRESHOLD: u64 = HALF;

/// For the faulty form and the late refusal, the largest difference of word and pads that the form still treats as it
/// treats an honest one. For the repair, which refuses on the word alone, the largest word that it accepts.
pub fn edge(form: Form) -> u64 {
    match form {
        Form::Faulty => P / 2,
        Form::LateRefusal | Form::Fixed => DEALERS as u64 * Q - 1,
    }
}

/// The word that the coordinator delivers to party 3. Less the pads, it passes the edge if the honest pad is small.
pub fn aimed_word(edge: u64, own_pad: u64) -> u64 {
    THRESHOLD + own_pad + edge
}

/// The line that party 2 deals once it has seen party 1's word. It makes the aimed word equal to the honest sum
/// modulo q, so that only the edge can spoil the point.
pub fn rushing_line(edge: u64, honest_word: u64, slope: u64) -> Line {
    let at_three = sub(THRESHOLD + edge, honest_word);
    Line { constant: sub(at_three, mul(slope, 3)), slope }
}

/// The value b with pad = b + s/2 modulo q, from party 1's word for party 3, its point for party 2, its offset and
/// party 2's old share.
pub fn pad_less_half_key(honest_word: u64, point_at_two: u64, offset: u64, own_share: u64) -> u64 {
    let kappa = mul(HALF, add(sub(mul(3, point_at_two), own_share), offset));
    sub(honest_word, kappa)
}

/// The guess after a pass. The pad is in the upper half, and s/2 is near 0 for even s and near q/2 for odd s.
pub fn guess_is_even(pad_less_half_key: u64) -> bool {
    pad_less_half_key >= THRESHOLD
}
