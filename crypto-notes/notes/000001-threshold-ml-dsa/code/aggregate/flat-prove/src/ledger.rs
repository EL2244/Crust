//! The round errors of each class at its parameter set, given in bits as -log2 of the error.
//! A line sums all draws of one hash call, and it bounds every round of the steps that it names.
//! The least lines meet the targets of moraine-flat.md, section 9, and moraine-flat-registered.md, section 4.
use flat_verify::fp;
use flat_verify::fq;
use flat_verify::matrix;
#[cfg(not(feature = "gf192"))]
use flat_verify::pins::Form;
use flat_verify::pins::GRIND_ROUNDS;
use flat_verify::pins::Pin;
use flat_verify::pins::RegisteredPin;
use flat_verify::registered::COSETS;
use flat_verify::registered::LOG_COSET;
use flat_verify::registered::LOG_ENTRY_WORDS;

/// The largest chance of one value, for `degree` coordinates that are each an integer of `bits` bits reduced modulo `m`.
fn top_chance(m: u64, bits: i32, degree: usize) -> f64 {
    let range = 2f64.powi(bits);
    ((range / m as f64).ceil() / range).powi(degree as i32)
}
/// The largest chance of one drawn value of F, and of F'.
fn top_chances() -> (f64, f64) {
    (top_chance(fq::Q.into(), 46, fq::DEGREE), top_chance(fp::P, 64, fp::DEGREE))
}
/// The bits of a line whose error is the given count of values over the field E.
fn over_e(charge: f64) -> f64 {
    flat_verify::e::E::BITS as f64 - charge.log2()
}
/// The bits of a line after a nonce of `bits` bits, for its error before the nonce.
fn ground(bits: u32, error: f64) -> f64 {
    f64::from(bits) - error.log2()
}
/// The count of unordered pairs in a list of the given size.
fn pairs(list: f64) -> f64 {
    list * (list - 1.0) / 2.0
}
/// The lines that all forms share, for C1's list and row words of the given number of bits.
/// The names are those of the flat forms.
fn shared(pin: &Pin, list: f64, row_word_bits: i32) -> Vec<(&'static str, f64)> {
    let n = pin.n as f64;
    let sample = pairs(list) * (n + pin.form.log_words() as f64 + 6.0);
    let (eps_f, eps_p) = top_chances();
    let first = (n + 8.0) * eps_f + (matrix::DEGREE - 1) as f64 * eps_p;
    // The charge lies a little above this power of two, by less than a float shows.
    // So the line steps down once to stay below the true value.
    let roots = (f64::from(pin.grind_roots) + over_e(2f64.powi(row_word_bits))).next_down();
    vec![
        ("the sample's point", over_e(sample)),
        ("tf, rho and rho'", ground(pin.grind_first, first)),
        ("a round over F and F'", ground(GRIND_ROUNDS, 2.0 * eps_f + 2.0 * eps_p)),
        ("eta and tau", roots),
        ("a round of the tree or the table, the last with u", over_e(4.0 * list)),
    ]
}
/// The line of the Boolean half's rounds, for C1's list.
fn boolean_half(list: f64) -> (&'static str, f64) {
    ("a round of the Boolean half, z with ub and lambda with u", over_e(127.0 * list))
}
/// The given lines and the opening's lines.
fn with_opening(lines: Vec<(&str, f64)>, opening: Vec<(String, f64)>) -> Vec<(String, f64)> {
    let named = lines.into_iter().map(|(name, bits)| (name.to_string(), bits));
    named.chain(opening).collect()
}
/// The size of C1's list, and all lines of a class of the whole or half form.
#[cfg(not(feature = "gf192"))]
pub fn lines(pin: &Pin) -> (f64, Vec<(String, f64)>) {
    let opening = crate::opening::errors(pin);
    let list = opening.log_list.exp2();
    let mut lines = shared(pin, list, 64);
    if pin.form == Form::Whole {
        lines.push(("the table's last round, with cs and cw", over_e((pin.n as f64 + 6.0) * list)));
        lines.push(boolean_half(list))
    }
    (list, with_opening(lines, opening.lines))
}
/// The sizes of C1's list and of C2's, and all lines of a class of the registered form.
pub fn registered_lines(pin: &RegisteredPin) -> ([f64; 2], Vec<(String, f64)>) {
    let opening = crate::registered::opening::errors(pin);
    let lists = opening.log_lists.map(f64::exp2);
    let (eps_f, eps_p) = top_chances();
    let variables = (pin.log_entries() + LOG_ENTRY_WORDS) as f64;
    // A drawn word names one position with at most this chance.
    // A false fold agrees with the true one at fewer points than it has entries.
    let position = (2f64.powi(64 - LOG_COSET as i32) / COSETS as f64).ceil() / 2f64.powi(64);
    let agree = (2f64.powi(pin.log_entries() as i32) - 1.0) * position;
    // The claims cv and cv' take one more power of ga and of ga' than the queries do.
    let queries = agree.powi(pin.queries as i32) + (pin.queries + 1) as f64 * (eps_f + eps_p);
    let mut lines = shared(&pin.base, lists[0], pin.top as i32);
    lines.extend([
        ("phi", ground(0, eps_f)),
        ("sg", over_e(2.0)),
        ("lt", over_e(22.0)),
        ("the twist's rounds", over_e(2.0)),
        ("the second tree's rounds and its table", over_e(4.0)),
        ("C2's sample point", over_e(pairs(lists[1]) * variables)),
        ("the queries to tree 0, ga and ga'", ground(pin.grind_queries, queries)),
        boolean_half(lists[0]),
    ]);
    (lists, with_opening(lines, opening.lines))
}
/// The weakest line of a class of the registered form, in bits.
pub fn registered_weakest(pin: &RegisteredPin) -> f64 {
    let lines = registered_lines(pin).1;
    lines.iter().map(|l| l.1).fold(f64::INFINITY, f64::min)
}
/// The weakest line of a class of the whole or half form, in bits.
#[cfg(not(feature = "gf192"))]
pub fn weakest(pin: &Pin) -> f64 {
    lines(pin).1.iter().map(|l| l.1).fold(f64::INFINITY, f64::min)
}
