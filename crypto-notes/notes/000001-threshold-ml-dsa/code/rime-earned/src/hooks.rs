//! Hooks for tests, on this thread. One makes a draw of a piece, a noise, a copy or a mask below p' fail, one names a
//! fault that strikes memory inside a load or a step, one hides a fault from Paired, and one strikes a set in a step. Three more make a
//! call of ML-DSA-87 fail, spoil the image of a deal and strike each new group, and one moves the place of a key.
use crate::Digest;
use crate::wipe::Wiped;
use core::cell::Cell;
use mldsa::Matrix;
use mldsa::Poly;

std::thread_local! {
    static DRAWS: Cell<(u64, u64)> = const { Cell::new((0, u64::MAX)) };
    static BLIND: Cell<bool> = const { Cell::new(false) };
    static CALLS: Cell<(u64, u64)> = const { Cell::new((0, u64::MAX)) };
    static FLAT: Cell<usize> = const { Cell::new(usize::MAX) };
    static STRIKES: Cell<u8> = const { Cell::new(0) };
}
/// Makes draw number n fail, counted from 0 from now on, and gives the number of draws since the last call.
pub fn fail_draw(n: u64) -> u64 {
    DRAWS.replace((0, n)).0
}
pub(crate) fn passes() -> bool {
    let (made, fails) = DRAWS.get();
    DRAWS.set((made + 1, fails));
    made != fails
}
/// Makes fault number n, from 1, strike each load from now on, where the probe of its kind says. 0 names none,
/// and 99 flips a bit of the place of the key where Open forms a rest, and 98 where each step finds the key.
pub fn strike(n: u8) {
    STRIKES.set(n);
}
pub(crate) fn strikes() -> u8 {
    STRIKES.get()
}
std::thread_local! {
    static ONCE: Cell<bool> = const { Cell::new(false) };
    static SLIP: Cell<(u8, u64)> = const { Cell::new((0, 0)) };
}
/// Makes the next step of this number flip these bits in the set that it hands on or masks toward, behind its first tests.
pub fn slip_set(step: u8, bits: u64) {
    SLIP.set((step, bits));
}
pub(crate) fn slip(step: u8) -> u64 {
    if SLIP.get().0 == step { SLIP.replace((0, 0)).1 } else { 0 }
}
std::thread_local! {
    static PLACES: Cell<(u64, u64)> = const { Cell::new((0, u64::MAX)) };
}
/// Makes search number n for a key in a process, counted from 0 from now on, give the place beside the true one, and
/// gives the number of searches since the last call.
pub fn slip_key(n: u64) -> u64 {
    PLACES.replace((0, n)).0
}
pub(crate) fn slipped(found: usize, len: usize) -> usize {
    let (made, slips) = PLACES.get();
    PLACES.set((made + 1, slips));
    if made == slips && found < len && found ^ 1 < len { found ^ 1 } else { found }
}
/// Makes the test Paired pass until a step reads a pair key, as if a fault struck just then.
pub fn blind_until_pair() {
    BLIND.set(true);
}
pub(crate) fn pair_read() {
    BLIND.set(false);
}
/// Makes the next test Paired pass, as if a fault struck just behind it.
pub fn blind_once() {
    ONCE.set(true);
}
pub(crate) fn blind() -> bool {
    BLIND.get() | ONCE.replace(false)
}
/// Makes identity key or signature number n fail, counted from 0 from now on, and gives their number since the last call.
pub fn fail_call(n: u64) -> u64 {
    CALLS.replace((0, n)).0
}
fn call_passes() -> bool {
    let (made, fails) = CALLS.get();
    CALLS.set((made + 1, fails));
    made != fails
}
/// The outside calls, of which two fail where fail_call says.
pub(crate) mod ext {
    use crate::Key;
    pub(crate) use crate::capped::ext::*;

    pub(crate) fn identity(seed: &Key) -> Vec<u8> {
        if super::call_passes() { crate::capped::ext::identity(seed) } else { Vec::new() }
    }
    pub(crate) fn sign(seed: &Key, ctx: &[u8], msg: &[u8], rnd: &Key) -> Option<Vec<u8>> {
        if super::call_passes() { crate::capped::ext::sign(seed, ctx, msg, rnd) } else { None }
    }
}
/// Makes row r of the image in each deal zero from now on.
pub fn flatten(r: usize) {
    FLAT.set(r);
}
pub(crate) fn flattened(mut t: Wiped<Vec<Poly>>) -> Wiped<Vec<Poly>> {
    t.0.iter_mut().skip(FLAT.get()).take(1).for_each(|x| *x = [0; 256]);
    t
}
std::thread_local! {
    static STRUCK: Cell<Option<usize>> = const { Cell::new(None) };
}
/// Makes this fault strike each group that this thread forms from now on, before its test.
pub fn strike_new_groups(which: Option<usize>) {
    STRUCK.set(which);
}
/// The first forming of the matrix (40) or of tr (41) under such a fault, before the second forming.
pub(crate) fn struck_first(mut a: Box<Matrix>, mut tr: Digest) -> (Box<Matrix>, Digest) {
    a.rows[1][2][3] ^= u32::from(STRUCK.get() == Some(40));
    tr[5] ^= u8::from(STRUCK.get() == Some(41));
    (a, tr)
}
pub(crate) fn struck(mut g: Box<crate::Group>) -> Box<crate::Group> {
    STRUCK.get().map(|which| crate::session::plays::strike_group(&mut g, which));
    g
}
