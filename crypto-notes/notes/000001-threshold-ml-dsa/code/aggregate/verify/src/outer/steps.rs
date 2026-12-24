//! OuterVerify (outer proof, section 7).

use crate::Check;
use crate::E;
use crate::Error;
use crate::Layout;
use crate::check;
use crate::field::kmul_x;
use crate::layout::Stack;
use crate::outer::embed::Lam;
use crate::outer::embed::dot;
use crate::outer::embed::dot_k;
use crate::outer::embed::eq;
use crate::outer::embed::eq_table;
use crate::outer::keccak_layers::eq_bits;
use crate::outer::lincheck::front;
use crate::outer::opening::Halves;
use crate::outer::opening::Opened;
use crate::outer::opening::Points;
use crate::outer::opening::halves;
use crate::outer::opening::rounds;
use crate::outer::params::Params;
use crate::outer::rounds::Digest;
use crate::outer::rounds::Rounds;
use crate::subfield::Fe;
use crate::subfield::S2;
use crate::table::own::Own;
use alloc::vec::Vec;

/// What a proof is checked against.
pub(crate) struct Claimed<'a> {
    pub(crate) class: u8,
    pub(crate) id: &'a [u64; 8],
    pub(crate) ty: u32,
    pub(crate) stmt: &'a [u64],
}

/// Steps 1 to 8.
pub(crate) fn check_outer(
    kind: &Params,
    stack: Stack,
    c: &Claimed,
    proof: &[u64],
    own: &Own,
) -> Result<(), Error> {
    let (mut tr, root, first) = start(kind, stack, c, proof)?;
    let front = front(&mut tr, &kind.lay)?;
    let batch = batch(&mut tr, kind, front.slices, c.stmt)?;
    let opened = rounds(&mut tr, &kind.levels, root, batch.claim, first)?;
    let (point, statement) = stacked(&kind.lay, stack, c.ty, &batch, &opened.point)?;
    let table = own.value(&point, &batch.lam)?;
    close(&opened, &batch, front.rho, [table, statement])?;
    tr.finish()
}

/// Tests of the statement before the proof is read.
fn guards(lay: &Layout, stack: Stack, c: &Claimed) -> Result<(), Error> {
    let (stmt, ty) = (c.stmt, c.ty);
    if stmt.len() < 2
        || stmt.len() > 1 << lay.sl
        || stack.lty > 32
        || (stack.lty < 32 && check(ty >> stack.lty == 0, Check::TypeCode).is_err())
    {
        return Err(Error::Encoding);
    }
    check((stmt[1] & 1 == 1) & (stmt[1] < 1 << 16), Check::Level)
}
/// The words of the first message that the verifier knows.
pub(crate) fn known_words(id: &[u64; 8], type_word: u64, stmt: &[u64]) -> Vec<u64> {
    let mut known = Vec::with_capacity(8 + stmt.len());
    known.extend_from_slice(id);
    known.push(type_word);
    known.extend_from_slice(&stmt[1..]);
    known
}
/// The key st.
pub(crate) fn key_of(class: u8, known: &[u64]) -> [u64; 8] {
    crate::oracle::statement_key(class, known)
}
/// Steps 1 and 2. The word after the identifier is zero under all pins, as the specification has it.
fn start<'a>(
    kind: &Params,
    stack: Stack,
    c: &Claimed,
    proof: &'a [u64],
) -> Result<(Rounds<'a>, Digest, (Points, Halves)), Error> {
    guards(&kind.lay, stack, c)?;
    let known = known_words(c.id, u64::from(c.ty) + (kind.ix << 32), c.stmt);
    let mut tr = Rounds::keyed(&key_of(c.class, &known), c.class, kind.nonce_bits, proof)?;
    tr.absorb(&known);
    let _counter = tr.words(1)?;
    let root: Digest = tr.digest()?;
    let ahead = Points::draw(&mut tr)?;
    let sent = halves(&mut tr)?;
    Ok((tr, root, (ahead, sent)))
}
/// The point P of step 7, and the statement's weight.
fn stacked(lay: &Layout, stack: Stack, ty: u32, b: &Batch, p: &[S2]) -> Result<(Vec<S2>, S2), Error> {
    let (u, rest) = p.split_at(lay.lu);
    let mut point = Vec::with_capacity(stack.mu_max + stack.m_max + 2 + stack.lty);
    point.extend_from_slice(&rest[..6]);
    point.extend_from_slice(u);
    point.extend_from_slice(&rest[6..]);
    let block = ((lay.top().checked_sub(1 << lay.sl).ok_or(Error::Encoding)?) >> lay.sl) as usize;
    let statement = eq(&b.ts, &point) * eq_bits(&point[lay.sl..], block);
    point.resize(stack.mu_max, S2::ZERO);
    point.extend_from_slice(&b.rx);
    point.resize(stack.mu_max + stack.m_max, S2::ZERO);
    point.extend_from_slice(&b.rs);
    for i in 0..stack.lty {
        point.push(S2([u64::from(ty >> i & 1), 0]))
    }
    Ok((point, statement))
}
fn close(opened: &Opened, b: &Batch, rho: Vec<S2>, weights: [S2; 2]) -> Result<(), Error> {
    opened.close(switch_weight(&b.delta, rho, &opened.point) + dot(&b.m, &weights))
}

/// The claim of step 6, with the draws that fix its weight.
struct Batch {
    /// eq(delta, i) for i < 64.
    delta: Vec<S2>,
    rx: Vec<S2>,
    rs: Vec<S2>,
    lam: Lam,
    ts: Vec<S2>,
    m: Vec<S2>,
    claim: S2,
}
/// Steps 4 to 6.
fn batch(tr: &mut Rounds, kind: &Params, slices: Vec<S2>, stmt: &[u64]) -> Result<Batch, Error> {
    let lay = &kind.lay;
    tr.pow(lay.m() as u32 + 7)?;
    let (delta, tau, rho) = (eq_table(&tr.chals(6)), tr.chals(lay.m()), tr.chal());
    let (rx, v) = rows(tr, &tau, rho)?;
    tr.nonce(kind.gm)?;
    let (rs, rh, ts) = (tr.chals(2), tr.chal(), tr.chals(lay.sl));
    let lam = Lam::new(rh);
    let m = tr.chals(2);
    let rows = dot(&eq_table(&rs), &[lam.of(v[0]), lam.of(v[1]), lam.of(v[2])]);
    let claim = switch_claim(&delta, slices) + dot(&m, &[rows, dot_k(&eq_table(&ts), stmt)]);
    Ok(Batch { delta, rx, rs, lam, ts, m, claim })
}

/// The round on row coordinate k.
fn row_round(tr: &mut Rounds, k: usize, tau_k: S2, claim: S2) -> Result<(S2, S2), Error> {
    if k >= 5 {
        let [u, h] = tr.read()?;
        tr.pow(3)?;
        let r = tr.chal();
        Ok((claim + r * (r + S2::ONE) * h + (r + tau_k) * u, r))
    } else {
        let [c0, c2, c3] = tr.read()?;
        tr.pow(4)?;
        let r = tr.chal();
        Ok((c0 + r * (claim + c2 + c3 + r * (c2 + r * c3)), r))
    }
}
fn row_rounds(tr: &mut Rounds, tau: &[S2]) -> Result<(S2, Vec<S2>), Error> {
    let (mut claim, mut rx, mut k) = (S2::ZERO, tau.to_vec(), tau.len());
    while k > 0 {
        k -= 1;
        (claim, rx[k]) = row_round(tr, k, tau[k], claim)?
    }
    Ok((claim, rx))
}
/// Step 5. It gives the row point and the three values.
fn rows(tr: &mut Rounds, tau: &[S2], rho: S2) -> Result<(Vec<S2>, [E<4>; 3]), Error> {
    let (claim, rx) = row_rounds(tr, tau)?;
    let v = [tr.read4()?, tr.read4()?, tr.read4()?];
    let wl = (S2::ONE + tau[4]) * (S2::ONE + rx[4]) * eq(&tau[..4], &rx) + tau[4] * rx[4];
    let found = wl * Lam::new(rho).of(v[0] * v[1] + v[2]);
    check(found == claim, Check::Rows)?;
    Ok((rx, v))
}

#[inline(always)]
fn times_x(t: S2) -> S2 {
    S2([kmul_x(t.0[0]), kmul_x(t.0[1])])
}
/// The sum of X^z s_z.
#[inline(always)]
fn packed(s: &[S2]) -> S2 {
    let (mut t, mut z) = (S2::ZERO, s.len());
    while z > 0 {
        z -= 1;
        t = times_x(t) + s[z]
    }
    t
}
#[inline(always)]
fn square_each(s: &mut [S2]) {
    for i in 0..s.len() {
        s[i] = s[i].sq()
    }
}
/// T_bits.
pub(crate) fn switch_claim(coins: &[S2], mut s: Vec<S2>) -> S2 {
    let mut sums = Vec::with_capacity(coins.len());
    for _ in 0..coins.len() {
        sums.push(packed(&s));
        square_each(&mut s)
    }
    dot(coins, &sums)
}
/// The weight of T_bits at p.
pub(crate) fn switch_weight(coins: &[S2], mut rp: Vec<S2>, p: &[S2]) -> S2 {
    let mut each = Vec::with_capacity(coins.len());
    for _ in 0..coins.len() {
        each.push(eq(&rp, p));
        square_each(&mut rp)
    }
    dot(coins, &each)
}
