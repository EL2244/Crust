//! Inner values of states and changed sizes of rows, for tests.
#![allow(missing_docs)]
use super::*;
use crate::Party;

/// Sets K, D and C, and takes M = 1, so that nearly all attempts are flagged.
pub fn resize(g: &mut Group, k: usize, price: u64, ceiling: u64) {
    (g.row.k, g.row.price, g.row.ceiling, g.row.lm) = (k, price, ceiling, 0);
}
/// A fault in a public value of a group: in the matrix (first and last entry, rows, columns), its column 1, tr, did, the
/// public key, t0 or the candidates. It gives false past the last. Number 99 clears the price in the row.
pub fn strike_group(g: &mut Group, which: usize) -> bool {
    let (k, l) = (g.a.k - 1, g.a.l - 1);
    match which {
        0 => g.a.rows[0][0][0] ^= 1,
        1 => g.a.rows[k][l][255] ^= 1 << 22,
        2 => g.a.k -= 1,
        3 => g.a.l -= 1,
        4 => g.a.k ^= 1 << 40,
        5 => g.a.l ^= 1 << 40,
        6 => g.a1[k][255] ^= 1,
        7 => g.tr[63] ^= 1,
        8 => g.did[63] ^= 1,
        9 => *g.pk.last_mut().expect("a key") ^= 1,
        10 => g.low[k][255] ^= 1,
        11 => *g.moves.last_mut().expect("a candidate") ^= 1,
        12 => (g.a.rows[1][1][7], g.a.rows[1][1][8]) = (g.a.rows[1][1][8], g.a.rows[1][1][7]),
        13 => g.a1[0][0] ^= 1,
        14 => g.tr[0] ^= 1,
        15 => g.did[0] ^= 1,
        16 => g.pk[0] ^= 1,
        17 => g.low[0][0] ^= 1,
        18 => g.moves[0] ^= 1,
        99 => g.row.price = 0,
        _ => return false,
    }
    true
}
pub fn group_of(s: &mut Signer) -> &mut Group {
    &mut s.g
}
/// Cuts the stream of each mask on small groups, so that it is short.
pub fn cut_masks(g: &mut Group) {
    g.row.number = crate::rows::trial::SHORT_MASKS;
}
/// Sets a coefficient of the nonce of a flagged attempt, so that its response does not fit in 19 bits.
pub fn widen(f: &mut Flagged, j: usize) {
    f.ready[j].as_mut().expect("a flag").y.0[0][0] = ct::secret(1 << 19);
}
/// The response of a flagged attempt with no mask, over the integers.
pub fn unmasked(f: &Flagged, j: usize) -> Vec<i64> {
    let x = f.ready[j].as_ref().expect("a flag");
    let row = |l: usize| {
        let shift = mldsa::ring::challenge_times(&x.c, &f.answer.0[l]);
        (0..256).map(move |i| i64::from(x.y.0[l][i]) + i64::from(shift[i]))
    };
    (0..f.answer.0.len()).flat_map(row).collect()
}
/// The first part of the nonce of an attempt.
pub fn nonce(s: &Committed, j: usize) -> Vec<i32> {
    s.0.nonces[j].y.0.concat()
}
/// The rest that a state keeps from Open on.
pub fn rest(s: &Opened) -> Vec<i64> {
    s.formed.rest.0.concat()
}
/// Changes what a process keeps for its first key and set: these bits flip in the set (0), in the first or last value
/// of the rest (1, 2) or of the share (3, 4), in the check value (5) or in two values side by side (6), two polynomials
/// change places (7), they flip in an inner value of rest or share (8, 9), or rest, share and check value turn to zero.
pub fn strike_kept(p: &mut Process, which: usize, bits: u64) {
    let key = &mut p.keys[0];
    let kept = &mut key.rests[0];
    let (x, z) = (&mut kept.rest.0, &mut kept.answer.0);
    let middle = (x.len() / 2, z.len() / 2);
    match which {
        0 => key.sets[0] ^= bits,
        1 => x[0][0] ^= bits as i64,
        2 => x.last_mut().expect("a rest")[255] ^= bits as i64,
        3 => z[0][0] ^= bits as i32,
        4 => z.last_mut().expect("a share")[255] ^= bits as i32,
        5 => key.checks.0[0] ^= bits,
        6 => x[1][7..9].iter_mut().for_each(|v| *v ^= bits as i64),
        7 => x.swap(0, 1),
        8 => x[middle.0][100] ^= bits as i64,
        9 => z[middle.1][100] ^= bits as i32,
        _ => (x.fill([0; 256]), z.fill([0; 256]), key.checks.0.fill(0)).0,
    }
}
/// The check value that a process keeps for its first key and set.
pub fn kept_check(p: &Process) -> [u8; 8] {
    p.keys[0].checks.0[0].to_ne_bytes()
}
/// Exchanges all that a process keeps for the sets of its first two keys.
pub fn exchange_kept(p: &mut Process) {
    let [a, b] = &mut p.keys[..2] else { panic!("two keys") };
    core::mem::swap(&mut a.sets, &mut b.sets);
    core::mem::swap(&mut a.rests, &mut b.rests);
    core::mem::swap(&mut a.checks, &mut b.checks);
}
/// The value and c' of the pick of a flagged attempt, as the echo reads them.
pub fn picked(f: &Flagged, list: &[usize]) -> Vec<u8> {
    picks(&f.ready, list)
}
/// Sets ln M in units of 2^-16.
pub fn set_lm(g: &mut Group, lm: u64) {
    g.row.lm = lm;
}
/// Raises the bound of Admit so far that no pair reaches it.
pub fn admit_none(g: &mut Group) {
    g.row.fe = 0;
    g.row.fm = 1 << 40;
    g.admit = crate::admit::Admit::new(&g.row);
}
/// Lowers a variance of the rest, so that the range test fails on this part.
pub fn narrow(g: &mut Group, part: usize) {
    *[&mut g.row.x1, &mut g.row.x2][part] = 1;
}
/// The keys kappa_i and kappa_il.
pub fn own(s: &Signer) -> crate::Key {
    *s.own()
}
pub fn pair(s: &Signer, l: Party) -> crate::Key {
    *s.pair(l).0
}
/// The views that the steps leave.
pub fn opened_view(s: &Opened) -> Digest {
    s.vw
}
pub fn refined_view(s: &Refined) -> Digest {
    s.vw
}
pub fn flagged_view(s: &Flagged) -> Digest {
    s.vw
}
/// The set of an attempt whose places all have the gain 0.
pub fn places(row: &Row, vw: &Digest, seeds: &[u8], j: u16) -> Option<Vec<u8>> {
    Some(view::places(row, vw, seeds, j, &vec![0; row.places()], &vec![0; row.places()])?.at)
}
/// Whether the key forms its rest for a set that holds its party.
pub fn forms(s: &Signer, set: Parties) -> bool {
    s.form(set).is_ok()
}
/// Lowers the normaliser of the fine grid to 0, so that each refinement fails.
pub fn fail_fine(g: &mut Group) {
    g.row.cb = 0;
    g.fine = crate::round::Grid::fine(&g.row);
}
/// Halves the normaliser of the coarse grid, so that the draw of a nonce fails.
pub fn fail_coarse(g: &mut Group) {
    let mut poor = g.row.clone();
    poor.ca /= 2;
    g.coarse = crate::round::Grid::coarse(&poor);
}
/// Lowers this normaliser by n times 2^-20 of its value, so that some draws of nonces fail.
pub fn lower_coarse(g: &mut Group, n: u64) {
    let mut poor = g.row.clone();
    poor.ca -= (poor.ca >> 20) * n;
    g.coarse = crate::round::Grid::coarse(&poor);
}
/// Changes the set of a state in memory, and the set that its second copy stands for.
pub fn reset_opened(s: &mut Opened, set: Parties, copy: Parties) {
    (s.set, s.mirror) = (set, !copy);
}
pub fn reset_refined(s: &mut Refined, set: Parties, copy: Parties) {
    (s.set, s.mirror) = (set, !copy);
}
pub fn reset_revealed(s: &mut Revealed, set: Parties, copy: Parties) {
    (s.r.set, s.r.mirror) = (set, !copy);
}
pub fn reset_flagged(s: &mut Flagged, set: Parties, copy: Parties) {
    (s.set, s.mirror) = (set, !copy);
}
/// A state whose set reads as the fault that slip_set names leaves it, behind the first tests of Respond.
pub(super) struct Struck<'a> {
    pub(super) set: Parties,
    state: &'a Flagged,
}
impl<'a> Struck<'a> {
    pub(super) fn of(state: &'a Flagged) -> Self {
        Struck { set: state.set ^ crate::hooks::slip(wire::RESPOND), state }
    }
}
impl core::ops::Deref for Struck<'_> {
    type Target = Flagged;
    fn deref(&self) -> &Flagged {
        self.state
    }
}
