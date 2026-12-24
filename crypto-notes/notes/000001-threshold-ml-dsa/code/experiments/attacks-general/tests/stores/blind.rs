//! Blind writes with loads on a stored form, at a host that loads again after each refusal. The writer tries 64 places,
//! spread over the bytes in which the string differs from that of another party, so that parts which all parties share
//! stay out. The judge counts the places at which it finds the stored byte.
use crate::stores::Store;
use attacks_general::report;
use std::ops::Deref;

/// The play on the first of these strings.
pub fn play(form: &str, expected: bool, strings: &[Vec<u8>], load: impl Fn(&[u8]) -> bool) {
    let (stored, other) = (&strings[0], &strings[1]);
    assert!(load(stored));
    let own = Vec::from_iter((0..stored.len()).filter(|&at| other.get(at) != Some(&stored[at])));
    let (mut right, mut loads) = (0, 0);
    for at in (0..64).map(|k| own[(2 * k + 1) * own.len() / 128]) {
        let (read, more) = Store::new(stored, &load).read_blind(at..at + 1);
        (right, loads) = (right + (read == [stored[at]]) as usize, loads + more);
    }
    let figures = format!("{right} of 64 places among {} bytes, in {loads} loads", own.len());
    report(&format!("blind writes, {form}"), right == 64, expected, &figures);
}

/// The same under the crate's own test, where the writer must find each byte.
pub fn blind(form: &str, strings: &[Vec<u8>], load: impl Fn(&[u8]) -> bool) {
    play(form, true, strings, load);
}

/// The strings of the first two parties.
pub fn two<T, S: Deref<Target = Vec<u8>>>(parties: &[T], form: impl Fn(&T) -> S) -> [Vec<u8>; 2] {
    [form(&parties[0]).to_vec(), form(&parties[1]).to_vec()]
}
