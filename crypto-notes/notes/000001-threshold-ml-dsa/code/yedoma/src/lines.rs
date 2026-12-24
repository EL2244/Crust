//! Lines, and the circuits that start from them: nonces, the rounding, digits, masks and the steps of key generation.
//!
//! A circuit takes the words of its code, each as digits, lowest first. With leaders these are the f numbers and then
//! that of their set, and a lane is a line. With a circulant code they are x_1, x_2 and x_3, where lane i groups + g
//! holds the number of dealer i in group g, and in all results line i of group g. Each word holds the bits of a residue.
use crate::deal::Secret;
use crate::gates::Bit;
use crate::gates::Gates;
use crate::gates::Top;
use crate::gates::add;
use crate::gates::equal;
use crate::gates::mul;
use crate::gates::no;
use crate::gates::place;
use crate::gates::wire;
use crate::gates::wires;
use crate::gates::xor;
use crate::profile::Circulant;
use crate::profile::Code;
use crate::profile::Kind;
use mldsa::Q;
use seed_engine::fp;

#[cfg(test)]
mod tests;

/// 2^23 - q.
const GAP: u32 = 8191;

/// x less the modulus, if this is not negative.
#[inline(always)]
fn once(x: u32, modulus: u32) -> u32 {
    let y = x.wrapping_sub(modulus);
    y.wrapping_add(modulus & (y >> 31).wrapping_neg())
}

/// Adds or subtracts x turned by some lanes: lane l takes lane l - by of x, in a circle.
fn add_turned(to: &mut [u32], x: &[u32], by: usize, minus: bool, modulus: u32) {
    let n = to.len();
    for l in 0..n {
        let other = x[if l < by { l + n - by } else { l - by }];
        let term = if minus { modulus.wrapping_sub(other) } else { other };
        to[l] = once(to[l].wrapping_add(term), modulus);
    }
}

/// The sum of the words of each line modulo m, from points or values of the residues under the words, in the same form.
pub fn mix(code: &Code, words: &[Secret<u32>], modulus: u32) -> Vec<u32> {
    match code {
        Code::Leaders(_) => summed(words, modulus),
        Code::Circulant(code) => circulated(code, words, modulus),
    }
}

/// With leaders, all words add up.
fn summed(words: &[Secret<u32>], modulus: u32) -> Vec<u32> {
    let mut out = words[0].to_vec();
    for i in 1..words.len() {
        add_turned(&mut out, &words[i], 0, false, modulus);
    }
    out
}

/// The lines of a circulant code.
fn circulated(code: &Circulant, words: &[Secret<u32>], modulus: u32) -> Vec<u32> {
    let (mut out, mut u) = (words[0].to_vec(), Secret::new(words[1].to_vec()));
    let groups = out.len() / code.size;
    if let Some(r) = code.third {
        add_turned(&mut u, &words[2], r * groups, false, modulus);
    }
    for i in 0..code.count {
        let before = Secret::new(u.to_vec());
        add_turned(&mut u, &before, code.factors[i].0 * groups, code.factors[i].1, modulus);
    }
    add_turned(&mut out, &u, code.shift * groups, false, modulus);
    out
}

/// The digits that a number takes.
fn length(top: u64) -> usize {
    64 - top.leading_zeros() as usize
}

/// What the complements of the chain add to a line on words of width digits.
fn offset(code: &Code, width: usize) -> u64 {
    let Code::Circulant(code) = code else { return 0 };
    let (mut top, mut off) = (((1u64 << width) - 1) << code.third.is_some() as usize, 0);
    for i in 0..code.count {
        let full = (1 << length(top)) - 1;
        (top, off) = if code.factors[i].1 { (top + full, full) } else { (2 * top, 2 * off) };
    }
    off
}

/// A number by its digits, with its greatest value.
struct Word<W> {
    digits: Vec<Bit<W>>,
    top: u64,
}

fn word<W: Copy>(digits: &[W], top: u64) -> Word<W> {
    let mut out = Vec::with_capacity(digits.len());
    for i in 0..digits.len() {
        out.push(Bit::Is(digits[i]));
    }
    Word { digits: out, top }
}

/// Line i takes the digit of line i - by among size lines.
fn moved<C: Gates>(c: &mut C, digit: Bit<C::Wire>, size: usize, by: usize) -> Bit<C::Wire> {
    match digit {
        Bit::Is(w) if !by.is_multiple_of(size) => {
            let count = c.count(w);
            let moved = count / size * (by % size);
            Bit::Is(c.concat(&[(w, count - moved, moved), (w, 0, count - moved)]))
        }
        _ => digit,
    }
}

/// The digit, or its complement if minus is set.
fn signed<C: Gates>(c: &mut C, digit: Bit<C::Wire>, minus: bool) -> Bit<C::Wire> {
    if minus { no(c, digit) } else { digit }
}

/// Both for all digits of a number.
fn turned<C: Gates>(c: &mut C, x: &Word<C::Wire>, size: usize, by: usize, minus: bool) -> Word<C::Wire> {
    let mut digits = Vec::with_capacity(x.digits.len());
    for i in 0..x.digits.len() {
        let digit = moved(c, x.digits[i], size, by);
        digits.push(signed(c, digit, minus));
    }
    let top = if minus { (1 << digits.len()) - 1 } else { x.top };
    Word { top, digits }
}

/// Digit i of each number that has one.
fn column<W: Copy>(words: &[Word<W>], i: usize) -> Vec<Bit<W>> {
    let mut out = Vec::new();
    for k in 0..words.len() {
        if i < words[k].digits.len() {
            out.push(words[k].digits[i]);
        }
    }
    out
}

/// Columns from to end of some numbers.
fn columns<W: Copy>(words: &[Word<W>], from: usize, end: usize) -> Vec<Vec<Bit<W>>> {
    let mut out = Vec::with_capacity(end - from);
    for i in from..end {
        out.push(column(words, i));
    }
    out
}

/// The sum over the integers.
fn total<C: Gates>(c: &mut C, words: &[Word<C::Wire>]) -> Word<C::Wire> {
    let mut top = 0;
    for k in 0..words.len() {
        top += words[k].top;
    }
    Word { digits: add(c, &columns(words, 0, length(top)), length(top), Top::Joined).0, top }
}

/// The words as numbers.
fn numbers<W: Copy>(words: &[Vec<W>]) -> Vec<Word<W>> {
    let (top, mut out) = ((1 << words[0].len()) - 1, Vec::new());
    for i in 0..words.len() {
        out.push(word(&words[i], top));
    }
    out
}

/// The chain of a circulant code on x_1, x_2 and x_3.
fn chain<C: Gates>(c: &mut C, code: &Circulant, mut all: Vec<Word<C::Wire>>) -> Vec<Word<C::Wire>> {
    let mut u = all.remove(1);
    if let Some(r) = code.third {
        let third = turned(c, &all.remove(1), code.size, r, false);
        u = total(c, &[u, third]);
    }
    let last = code.count - 1;
    for i in 0..last {
        let other = turned(c, &u, code.size, code.factors[i].0, code.factors[i].1);
        u = total(c, &[u, other]);
    }
    all.push(turned(c, &u, code.size, code.shift, false));
    all.push(turned(c, &u, code.size, code.shift + code.factors[last].0, code.factors[last].1));
    all
}

/// The operands of the last addition of the chain.
fn operands<C: Gates>(c: &mut C, code: &Code, words: &[Vec<C::Wire>]) -> Vec<Word<C::Wire>> {
    assert!(words.len() == code.words());
    let all = numbers(words);
    match code {
        Code::Leaders(_) => all,
        Code::Circulant(code) => chain(c, code, all),
    }
}

/// Appends further words, each with its greatest value.
fn extend<W: Copy>(all: &mut Vec<Word<W>>, further: &[(Vec<W>, u32)]) {
    for i in 0..further.len() {
        all.push(word(&further[i].0, further[i].1 as u64));
    }
}

/// The total of the operands and of further words.
fn line<C: Gates>(
    c: &mut C,
    code: &Code,
    words: &[Vec<C::Wire>],
    further: &[(Vec<C::Wire>, u32)],
) -> Word<C::Wire> {
    let mut all = operands(c, code, words);
    extend(&mut all, further);
    total(c, &all)
}

/// Digit i of the complement of Q.
fn complement<C: Gates>(c: &mut C, above: &[Bit<C::Wire>], i: usize) -> Bit<C::Wire> {
    if i < above.len() { no(c, above[i]) } else { Bit::One }
}

/// Digit i of a number, or zero above its digits.
fn digit_or_zero<W: Copy>(digits: &[Bit<W>], i: usize) -> Bit<W> {
    if i < digits.len() { digits[i] } else { Bit::Zero }
}

/// The low keep digits of T - q Q + 8191 for Q = T / 2^23, rounded down.
fn fold_long<C: Gates>(c: &mut C, t: &Word<C::Wire>, keep: usize) -> Vec<Bit<C::Wire>> {
    let (above, mut all) = (&t.digits[23..], Vec::new());
    assert!(t.top >> 23 <= 126);
    for i in 0..keep {
        let other = if i < 13 { complement(c, above, i) } else { digit_or_zero(above, i - 13) };
        all.push(vec![t.digits[i], other]);
    }
    add(c, &all, keep, Top::Joined).0
}

/// Column i of L + Q + 2 Q + 3.
fn short_column<W: Copy>(digits: &[Bit<W>], i: usize) -> Vec<Bit<W>> {
    let (above, mut out) = (&digits[10..], vec![digits[i]]);
    out.push(digit_or_zero(above, i));
    if i > 0 {
        out.push(digit_or_zero(above, i - 1));
    }
    if i < 2 {
        out.push(Bit::One);
    }
    out
}

/// Its ten columns.
fn short_columns<W: Copy>(digits: &[Bit<W>]) -> Vec<Vec<Bit<W>>> {
    let mut out = Vec::with_capacity(10);
    for i in 0..10 {
        out.push(short_column(digits, i));
    }
    out
}

/// The low keep digits of T - p Q + 3 for Q = T / 2^10, rounded down.
fn fold_short<C: Gates>(c: &mut C, t: &Word<C::Wire>, keep: usize) -> Vec<Bit<C::Wire>> {
    assert!(t.top >> 10 <= 19);
    add(c, &short_columns(&t.digits), keep, Top::Joined).0
}

/// The nonce circuit on lines modulo q.
pub struct Nonce<C: Gates> {
    /// The low 20 digits.
    pub digits: Vec<C::Wire>,
    /// The three opened digits.
    pub top: [C::Shown; 3],
}

/// If h, the opened number, is not zero, then 2^20 h plus the low digits is the sum of the line plus this constant,
/// modulo q.
pub fn nonce_constant(code: &Code) -> u32 {
    match code {
        Code::Leaders(f) => GAP + 1 + *f as u32,
        Code::Circulant(_) => ((offset(code, 23) + GAP as u64) % Q as u64) as u32,
    }
}

/// Two lists of digits.
type Pair<W> = (Vec<Bit<W>>, Vec<Bit<W>>);

/// One ripple for leaders. It gives 21 digits of the result, and digits 20 to 22 of the sum of the upper columns.
fn ripple<C: Gates>(c: &mut C, f: usize, all: &[Word<C::Wire>]) -> Pair<C::Wire> {
    let cut = if f < 3 { 18 } else { 17 };
    let (upper, over) = add(c, &columns(all, cut, 23), 23 - cut, Top::Spilled);
    assert!(over.len() == f && (f + 1) * ((1 << cut) + 8191) + 8192 + f <= 1 << 20);
    let mut rest = columns(all, 0, cut);
    for i in cut..21 {
        rest.push(vec![upper[i - cut]]);
    }
    for k in 0..f {
        let other = no(c, over[k]);
        rest[0].push(other);
        rest[13].push(over[k]);
    }
    rest[13].push(Bit::One);
    (add(c, &rest, 21, Top::Whole).0, upper[20 - cut..].to_vec())
}

/// The 21 digits of U, and R_20 to R_22.
fn folded<C: Gates>(c: &mut C, code: &Code, words: &[Vec<C::Wire>]) -> Pair<C::Wire> {
    if let Code::Leaders(f) = code {
        let all = operands(c, code, words);
        ripple(c, *f, &all)
    } else {
        let t = line(c, code, words, &[]);
        (fold_long(c, &t, 21), t.digits[20..23].to_vec())
    }
}

/// Opens the digit above an opened one. A carry is linear once the digit below it is public.
fn above<C: Gates>(c: &mut C, low: C::Wire, opened: C::Shown, high: C::Wire) -> C::Shown {
    let both = c.and(low, opened);
    let carry = c.xor(low, both);
    let digit = c.xor(high, carry);
    c.open(digit, 0)
}

/// The nonce circuit.
pub fn nonce<C: Gates>(c: &mut C, code: &Code, words: &[Vec<C::Wire>]) -> Nonce<C>
where
    C::Shown: Copy,
{
    let count = c.count(words[0][0]);
    let (sum, upper) = folded(c, code, words);
    let (digits, upper) = (wires(c, &sum, count), wires(c, &upper, count));
    let first = c.open(digits[20], 0);
    let second = above(c, upper[0], first, upper[1]);
    let third = above(c, upper[1], second, upper[2]);
    Nonce { digits: digits[..20].to_vec(), top: [first, second, third] }
}

/// The flag and the payload (digits 0 to 8 and the side) of kept places, from their 20 digits.
pub fn flag<C: Gates>(c: &mut C, digits: &[C::Wire]) -> (C::Wire, Vec<C::Wire>) {
    let (same, mut payload) = (equal(c, &word(&digits[9..20], 0).digits), digits[..9].to_vec());
    payload.push(digits[19]);
    (wire(c, same, c.count(digits[0])), payload)
}

/// The results of the rounding.
pub struct Rounded<C: Gates> {
    /// The four digits of w_1. A program takes them from Gates::keep_top.
    #[cfg_attr(not(feature = "lab"), allow(dead_code))]
    pub w1: Vec<C::Wire>,
    /// The flag.
    pub flag: C::Wire,
    /// l_4 to l_12, b_4 and the side.
    pub payload: Vec<C::Wire>,
}

/// The rounding reads x as the sum of the residues under the words plus this constant, modulo q. With leaders it is
/// zero, and the last word is the number last_word of its residue.
pub fn rounding_constant(code: &Code) -> u32 {
    (offset(code, 23) % Q as u64) as u32
}

/// The number that the set of the leaders enters in the rounding for a residue.
pub fn last_word(code: &Code, residue: u32) -> u32 {
    if *code == Code::Leaders(1) { residue.wrapping_add(GAP) } else { residue }
}

/// The columns of L_(13 + i) and Q_i for i under k.
fn upper_columns<W: Copy>(l: &[Bit<W>], above: &[Bit<W>], k: usize) -> Vec<Vec<Bit<W>>> {
    let mut out = Vec::with_capacity(k);
    for i in 0..k {
        out.push(vec![l[13 + i], digit_or_zero(above, i)]);
    }
    out
}

/// What the rounding reads of the upper digits: eq, sigma, H_0 and t_0.
fn upper<C: Gates>(c: &mut C, t: &Word<C::Wire>) -> [Bit<C::Wire>; 4] {
    let (l, above) = (&t.digits[..23], &t.digits[23..]);
    let k = if above.len() < 2 { 2 } else { above.len() };
    assert!(k <= 6);
    let all = upper_columns(l, above, k);
    let (low, u) = (add(c, &all, k + 1, Top::Joined).0, &l[13 + k..]);
    let (carry, first, last, sigma) = (low[k], u[0], u[u.len() - 1], low[k - 1]);
    let (same, ends) = (equal(c, &u[1..]), mul(c, last, first));
    let full = mul(c, same, ends);
    let t0 = mul(c, full, carry);
    // A carry meets sigma = 1 and agreeing digits below it only if Q is 2^k - 1.
    let both = if (t.top >> 23) + 1 < 1 << k { Bit::Zero } else { first };
    let d = place(c, &[(both, carry)], &[Bit::One, carry, last, first]);
    let (left, right) = (xor(c, &[Bit::One, last, first]), xor(c, &[Bit::One, first, carry]));
    let (fits, below) = (place(c, &[(left, right), (sigma, d)], &[]), equal(c, &low[1..k]));
    let both = mul(c, same, below);
    [mul(c, both, fits), sigma, low[0], t0]
}

/// Step 2. It gives the 14 digits l and beta.
fn lower<C: Gates>(
    c: &mut C,
    t: &Word<C::Wire>,
    plus: bool,
    t0: Bit<C::Wire>,
) -> (Vec<Bit<C::Wire>>, Bit<C::Wire>) {
    let (above, mut all) = (&t.digits[23..], Vec::new());
    for i in 0..13 {
        let other = if plus { Bit::Zero } else { complement(c, above, i) };
        all.push(vec![t.digits[i], other]);
    }
    let borrow = if plus { above[0] } else { t0 };
    let carry = no(c, borrow);
    all[0].push(carry);
    let (low, last) = (add(c, &all, 14, Top::Joined).0, if plus { carry } else { Bit::One });
    let beta = xor(c, &[low[13], last]);
    (low, beta)
}

/// Step 4, on l and on the flag, j and the side. Digit i of w_1 is l_i plus the borrow into it, which is a product.
fn borrows<C: Gates>(c: &mut C, low: &[C::Wire], ends: &[C::Wire]) -> Rounded<C> {
    let (mut factors, mut w1) = ((ends[0], ends[1]), Vec::new());
    for i in 0..4 {
        let digit = c.keep_top(vec![factors], Some(low[i]));
        w1.push(digit);
        factors = (c.xor(digit, low[i]), c.not(low[i]));
    }
    let mut payload = low[4..].to_vec();
    payload.push(c.keep(vec![factors], None));
    payload.push(ends[2]);
    Rounded { w1, flag: ends[0], payload }
}

/// The rounding. Each digit of w_1 is a kept place of its own.
pub fn rounding<C: Gates>(c: &mut C, code: &Code, words: &[Vec<C::Wire>]) -> Rounded<C> {
    let (count, t) = (c.count(words[0][0]), line(c, code, words, &[]));
    let (l, plus) = (&t.digits[..23], *code == Code::Leaders(1));
    let [eq, sigma, h0, t0] = if plus { [equal(c, &l[14..]), l[22], l[13], Bit::Zero] } else { upper(c, &t) };
    let (low, beta) = lower(c, &t, plus, t0);
    let differ = xor(c, &[h0, beta]);
    let agree = no(c, differ);
    let g = place(c, &[(h0, beta), (sigma, differ), (t0, agree)], &[Bit::One, h0]);
    let (j, near) = (mul(c, sigma, differ), mul(c, eq, g));
    let side = xor(c, &[sigma, j]);
    let (low, ends) = (wires(c, &low[..13], count), wires(c, &[near, j, side], count));
    borrows(c, &low, &ends)
}

/// The fold of lines modulo p: its low six digits and its opened top four.
pub struct Digit<C: Gates> {
    /// Digits 0 to 5.
    pub digits: Vec<C::Wire>,
    /// Digits 6 to 9.
    pub top: [C::Shown; 4],
}

/// If the top four digits are not zero, the fold is the sum of the line and of the further words plus this constant,
/// modulo p. For masks the same holds for the fold on 11 digits in all cases.
pub fn short_constant(code: &Code) -> u32 {
    ((offset(code, 10) + 3) % fp::MOD as u64) as u32
}

/// The digit circuit, with further words (digits and greatest value) that join the last addition.
pub fn digit<C: Gates>(
    c: &mut C,
    code: &Code,
    words: &[Vec<C::Wire>],
    further: &[(Vec<C::Wire>, u32)],
) -> Digit<C> {
    let (count, t) = (c.count(words[0][0]), line(c, code, words, further));
    let sum = fold_short(c, &t, 10);
    let all = wires(c, &sum, count);
    let top = [c.open(all[6], 0), c.open(all[7], 0), c.open(all[8], 0), c.open(all[9], 0)];
    Digit { digits: all[..6].to_vec(), top }
}

/// The 11 digits of n, from the payload of slots on the lanes of the lines, where a nonce has b_4 = 1. n is a - zeta
/// modulo p in a live slot, for zeta = -(the sum of the line + short_constant + mask_constant).
pub fn mask<C: Gates>(c: &mut C, code: &Code, words: &[Vec<C::Wire>], payload: &[C::Wire]) -> Vec<C::Wire> {
    let (count, mut distance) = (c.count(words[0][0]), payload[..9].to_vec());
    distance.push(c.not(payload[10]));
    let further = [(distance, 1023), (vec![c.not(payload[9])], 1)];
    let t = line(c, code, words, &further);
    let sum = fold_short(c, &t, 11);
    wires(c, &sum, count)
}

/// 513 for the low part and 511 for a nonce.
pub fn mask_constant(kind: Kind) -> u32 {
    if kind == Kind::Low { 513 } else { 511 }
}

/// For key generation: the 20 low digits of the fold, which are the bits of W if the sum of the residues under
/// the words plus key_constant is W modulo q.
pub fn key_bits<C: Gates>(c: &mut C, code: &Code, words: &[Vec<C::Wire>]) -> Vec<C::Wire> {
    let (count, t) = (c.count(words[0][0]), line(c, code, words, &[]));
    let sum = fold_long(c, &t, 20);
    wires(c, &sum, count)
}

/// The constant of key_bits.
pub fn key_constant(code: &Code) -> u32 {
    ((offset(code, 23) + (GAP + Q - (1 << 20)) as u64) % Q as u64) as u32
}
