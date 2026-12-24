//! Tags, masks and responses in the three kinds of key, and the coordinator's sum.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::file::Offset;
use crate::file::lifted;
use crate::frame::MASKS;
use crate::frame::TAGS;
use crate::frame::h;
use crate::group::Group;
use crate::hash;
use crate::pack;
use crate::params::CELL;
use crate::params::Kind;
use crate::params::Row;
use crate::prime;
use crate::prime::PRIME;
use crate::rows::mask_blocks;
use crate::session::Ready;
use crate::signer::Signer;
use crate::view;
use crate::view::PAIR;
use crate::view::SEED;
use crate::wipe::Wiped;
use crate::wipe::cut;
use crate::wipe::same;
use mldsa::Poly;
use mldsa::Q;
use mldsa::SignedPoly;
use mldsa::ring;
use mldsa::ring::challenge_times;

/// The other signers.
fn others(s: &Signer, set: Parties) -> Vec<Party> {
    view::members(&s.g.row, set & !(1 << (s.i - s.g.row.first_party())))
}
/// Tests Paired, before a step reads the row and after it has read the keys of pairs, so that a lasting fault ends it before its reply.
pub(crate) fn still_sound(s: &Signer) -> Result<(), Abort> {
    if s.sound() { Ok(()) } else { Err(Abort::Fault) }
}
/// Tag, from one party to another under their key.
fn tag(key: &Key, from: Party, to: Party, vw: &Digest) -> Wiped<[u8; 32]> {
    let mut block = Wiped::new([[0u8; 136]; 1]);
    hash::f(key, TAGS, 0, &h(b"tag").part(vw).word(from).word(to).public(), &mut block.0[..]);
    cut(&block.0[0], 0)
}
/// The signers that exchange tags with this one. A fixed set has none.
fn tagged_with(s: &Signer, set: Parties) -> Vec<Party> {
    if s.g.row.kind == Kind::Fixed { Vec::new() } else { others(s, set) }
}
/// Appends the tag for each other signer. Tags are public from here on.
pub(crate) fn put_tags(s: &Signer, set: Parties, vw: &Digest, out: &mut Vec<u8>) {
    let to = tagged_with(s, set);
    for a in 0..to.len() {
        let tag = tag(&s.pair(to[a]).0, s.i, to[a], vw);
        ct::open_slice(&tag.0[..]);
        out.extend_from_slice(&tag.0[..]);
    }
}
/// (C9): whether each tag is the one that its sender's key gives on this view. Only the one verdict shows.
pub(crate) fn tagged(s: &Signer, set: Parties, vw: &Digest, tags: &[u8]) -> bool {
    let from = tagged_with(s, set);
    let mut want = Wiped::new(Vec::with_capacity(32 * from.len()));
    for a in 0..from.len() {
        want.0.extend_from_slice(&tag(&s.pair(from[a]).0, from[a], s.i, vw).0[..]);
    }
    same(&want.0, tags)
}

/// Bytes of one response.
fn response_len(row: &Row) -> usize {
    row.l1() * if row.kind == Kind::Fixed { 608 } else { 640 }
}
/// y + c' times the answering share, mod 2^32.
fn unmasked(x: &Ready, share: &[SignedPoly]) -> Wiped<Vec<Poly>> {
    let mut z = Wiped::new(vec![[0u32; 256]; share.len()]);
    for l in 0..share.len() {
        let shift = Wiped::new(challenge_times(&x.c, &share[l]).to_vec());
        for i in 0..256 {
            z.0[l][i] = x.y.0[l][i].wrapping_add(shift.0[i]) as u32;
        }
    }
    z
}
/// Appends values that are public from here on. The vector out has room for them, so that its bytes do not move.
fn put_values(z: &[Poly], bits: u32, out: &mut Vec<u8>) {
    ct::open_slice(z);
    let (at, len) = (out.len(), 32 * bits as usize);
    out.resize(at + len * z.len(), 0);
    for l in 0..z.len() {
        mldsa::encode::pack(&z[l], bits, out, at + len * l);
    }
}
/// Appends the response in the clear if it fits in 19 bits, and says whether it does. A response that does not fit is
/// never opened.
fn put_clear(share: &[SignedPoly], x: &Ready, out: &mut Vec<u8>) -> bool {
    let (mut z, mut outside) = (unmasked(x, share), 0);
    for p in 0..256 * share.len() {
        let lifted = z.0[p / 256][p % 256].wrapping_add(1 << 18);
        z.0[p / 256][p % 256] = lifted;
        outside |= lifted >> 19;
    }
    let fits = ct::open(outside == 0);
    if fits {
        put_values(&z.0, 19, out);
    }
    fits
}
/// The values of 20 bits in count blocks of F.
fn mask_values(key: &Key, label: &Digest, count: usize) -> Wiped<Vec<u32>> {
    let mut blocks = Wiped::new(vec![[0u8; 136]; count]);
    hash::f(key, MASKS, 0, label, &mut blocks.0);
    let mut b = Wiped::new(Vec::with_capacity(136 * count + 1));
    for a in 0..count {
        b.0.extend_from_slice(&blocks.0[a]);
    }
    b.0.push(0);
    let mut out = Wiped::new(vec![0u32; 136 * count * 2 / 5]);
    for x in 0..out.0.len() {
        let at = 5 * x / 2;
        let word = u32::from(b.0[at]) | (u32::from(b.0[at + 1]) << 8) | (u32::from(b.0[at + 2]) << 16);
        out.0[x] = (word >> (4 * (x % 2))) & 0xf_ffff;
    }
    out
}
/// Adds Mask mod 2^32, or subtracts it.
fn add_mask(key: &Key, label: &Digest, up: bool, z: &mut [Poly]) {
    let m = mask_values(key, label, (640 * z.len()).div_ceil(136));
    for p in 0..256 * z.len() {
        let x = z[p / 256][p % 256];
        z[p / 256][p % 256] = if up { x.wrapping_add(m.0[p]) } else { x.wrapping_sub(m.0[p]) };
    }
}
/// Adds the mask of values below p' mod 2^32, or subtracts it, and says whether the blocks held enough values. The
/// places of refused values may show.
fn add_prime_mask(blocks: usize, key: &Key, label: &Digest, up: bool, z: &mut [Poly]) -> bool {
    let (m, count, mut p) = (mask_values(key, label, blocks), 256 * z.len(), 0);
    for x in 0..m.0.len() {
        if ct::open(m.0[x].wrapping_sub(PRIME) >> 31) == 1 && p < count {
            let old = z[p / 256][p % 256];
            z[p / 256][p % 256] = if up { old.wrapping_add(m.0[x]) } else { old.wrapping_sub(m.0[x]) };
            p += 1;
        }
    }
    #[cfg(feature = "trial-rows")]
    let p = if crate::hooks::passes() { p } else { 0 };
    p == count
}
/// The set that holds party l alone.
fn one(s: &Signer, l: Party) -> Parties {
    1 << (l - s.g.row.first_party())
}
/// Adds the masks with all other signers. It says whether none was short, and gives the set of the own party and of
/// those whose keys it read.
fn add_masks(s: &Signer, set: Parties, label: &Digest, z: &mut [Poly]) -> (bool, Parties) {
    let (with, mut whole, mut met) = (others(s, set), true, one(s, s.i));
    for a in 0..with.len() {
        let l = with[a];
        if s.g.row.kind == Kind::Groups {
            whole &= add_prime_mask(mask_blocks(&s.g.row), &s.pair(l).0, label, s.i < l, z);
        } else {
            add_mask(&s.pair(l).0, label, s.i < l, z);
        }
        met |= one(s, l);
    }
    (whole, met)
}
/// Reduces sums below 2^30 in size mod p', or mod 2^20.
fn reduce(kind: Kind, z: &mut [Poly]) {
    for p in 0..256 * z.len() {
        let x = z[p / 256][p % 256];
        z[p / 256][p % 256] =
            if kind == Kind::Groups { prime::reduce_signed(i64::from(x as i32)) } else { x & 0xf_ffff };
    }
}
/// The label of the masks of attempt j.
fn mask_label(vw: &Digest, j: usize, x: &Ready) -> Digest {
    let mut signs = [0u8; 256];
    for i in 0..256 {
        signs[i] = ring::centre(x.c[i]) as u8;
    }
    h(b"mask").part(vw).word(j as u16).part(&x.ctilde).part(&signs).public()
}
/// A masked response, which is still secret, or None if a mask is short, and the parties of its masks.
fn masked(
    s: &Signer,
    set: Parties,
    label: &Digest,
    share: &[SignedPoly],
    x: &Ready,
) -> (Option<Wiped<Vec<Poly>>>, Parties) {
    let mut z = unmasked(x, share);
    let (whole, met) = add_masks(s, set, label, &mut z.0);
    if !whole {
        return (None, met);
    }
    reduce(s.g.row.kind, &mut z.0);
    (Some(z), met)
}
/// The masked responses of a list of flagged attempts, or fewer if a mask is short, and whether the parties of all
/// masks fit the second copy of the set.
fn all_masked(
    s: &Signer,
    set: Parties,
    mirror: Parties,
    vw: &Digest,
    share: &[SignedPoly],
    ready: &[Option<Box<Ready>>],
    list: &[usize],
) -> (Vec<Wiped<Vec<Poly>>>, bool) {
    let (mut out, mut named) = (Vec::with_capacity(list.len()), true);
    for a in 0..list.len() {
        if let Some(x) = &ready[list[a]] {
            let (z, met) = masked(s, set, &mask_label(vw, list[a], x), share, x);
            named &= met == !mirror;
            if let Some(z) = z {
                out.push(z);
            }
        }
    }
    (out, named)
}
/// The byte that marks the responses that fit, then these.
fn put_all_clear(share: &[SignedPoly], ready: &[Option<Box<Ready>>], list: &[usize], out: &mut Vec<u8>) {
    let at = out.len();
    out.push(0);
    for a in 0..list.len() {
        if let Some(x) = &ready[list[a]] {
            out[at] |= u8::from(put_clear(share, x, out)) << a;
        }
    }
}
/// Bytes of a reply to Respond after its echo, at most.
pub(crate) fn room(row: &Row, count: usize) -> usize {
    1 + response_len(row) * count
}
/// Appends the responses of a list of at most four flagged attempts. It appends none if Paired fails, if the parties
/// of the masks do not fit the second copy of the set, or if a mask is short.
#[allow(clippy::too_many_arguments)]
pub(crate) fn put_responses(
    s: &Signer,
    set: Parties,
    mirror: Parties,
    vw: &Digest,
    share: &[SignedPoly],
    ready: &[Option<Box<Ready>>],
    list: &[usize],
    out: &mut Vec<u8>,
) -> Result<(), Abort> {
    if s.g.row.kind == Kind::Fixed {
        still_sound(s)?;
        put_all_clear(share, ready, list, out);
        return Ok(());
    }
    let (all, named) = all_masked(s, set, mirror, vw, share, ready, list);
    still_sound(s)?;
    if !named {
        return Err(Abort::Fault);
    }
    if all.len() != list.len() {
        return Err(Abort::Nobody);
    }
    for a in 0..all.len() {
        put_values(&all[a].0, 20, out);
    }
    Ok(())
}

/// The values of one response, from place at on.
fn values(b: &[u8], at: usize, bits: u32, count: usize) -> Vec<Poly> {
    let mut out = Vec::with_capacity(count);
    for l in 0..count {
        out.push(mldsa::encode::unpack(b, at + 32 * bits as usize * l, bits));
    }
    out
}
fn below_prime(z: &[Poly]) -> bool {
    let mut all = true;
    for p in 0..256 * z.len() {
        all &= z[p / 256][p % 256] < PRIME;
    }
    all
}
/// Whether a reply to Respond holds one response in its encoding, or says that it does not fit.
pub(crate) fn framed(row: &Row, b: &[u8]) -> bool {
    let len = response_len(row);
    match row.kind {
        Kind::Fixed => (b.len() == 1 + len && b[0] == 1) || (b.len() == 1 && b[0] == 0),
        Kind::Pieces => b.len() == len,
        Kind::Groups => b.len() == len && below_prime(&values(b, 0, 20, row.l1())),
    }
}
/// The response in the clear of a framed reply, mod q.
fn clear(row: &Row, b: &[u8]) -> Vec<Poly> {
    let mut z = values(b, 1, 19, row.l1());
    for p in 0..256 * z.len() {
        let x = (z[p / 256][p % 256] + Q - (1 << 18)) % Q;
        z[p / 256][p % 256] = x;
    }
    z
}
fn add_mod(x: &[Poly], modulus: u32, z: &mut [Poly]) {
    for p in 0..256 * z.len() {
        z[p / 256][p % 256] = (z[p / 256][p % 256] + x[p / 256][p % 256]) % modulus;
    }
}
/// The sum of the offset and of responses in the clear, if all fit.
fn clear_sum(row: &Row, replies: &[Vec<u8>], u: &Offset) -> Option<Vec<Poly>> {
    let (mut z, mut whole) = (vec![[0u32; 256]; row.l1()], true);
    z[0] = lifted(&u.u0);
    z[1][u.b] = 1;
    for l in 0..replies.len() {
        whole &= replies[l].len() > 1;
        if whole {
            add_mod(&clear(row, &replies[l]), Q, &mut z);
        }
    }
    if whole { Some(z) } else { None }
}
/// The sum of the offset and of masked responses, centred and read mod q.
fn masked_sum(row: &Row, replies: &[Vec<u8>], u: &Offset, modulus: u32) -> Vec<Poly> {
    let mut z = vec![[0u32; 256]; row.l1()];
    for i in 0..256 {
        let x = (u.u0[i] + 16 * modulus as i32) as u32 % modulus;
        z[0][i] = x;
    }
    z[1][u.b] = 1;
    for l in 0..replies.len() {
        add_mod(&values(&replies[l], 0, 20, row.l1()), modulus, &mut z);
    }
    for p in 0..256 * z.len() {
        let x = z[p / 256][p % 256];
        z[p / 256][p % 256] = if x < modulus.div_ceil(2) { x } else { x + Q - modulus };
    }
    z
}
/// The sum of the offset and of framed replies, if all responses fit.
pub(crate) fn sum(row: &Row, replies: &[Vec<u8>], u: &Offset) -> Option<Vec<Poly>> {
    match row.kind {
        Kind::Fixed => clear_sum(row, replies, u),
        Kind::Pieces => Some(masked_sum(row, replies, u, 1 << 20)),
        Kind::Groups => Some(masked_sum(row, replies, u, PRIME)),
    }
}

/// The coarse point of party l in attempt j, from its commitment and its seeds, where seeds holds all sd, then all sd'.
fn point(g: &Group, commit: &[u8], seeds: &[u8], l: usize, j: usize) -> Result<Vec<u32>, Abort> {
    let (row, len, second) = (&g.row, pack::coarse_len(&g.row), SEED * (g.row.t + l));
    let sent = pack::take_coarse(row, &commit[PAIR + len * j..PAIR + len * (j + 1)])?;
    let low = view::low(g, l as Party + 1, &seeds[SEED * l..SEED * (l + 1)])?;
    let high = view::high(g, l as Party + 1, &seeds[second..second + SEED])?;
    let mut out = Vec::with_capacity(row.places());
    for p in 0..row.places() {
        let (at, steps) = (row.places() * j + p, row.steps(p));
        let pad = u32::from(low.pads.0[at]) + steps * u32::from(view::nibble(&high.top.0, at));
        out.push((u32::from(sent[p]) + 16 * steps - pad) % (16 * steps) * (CELL / steps));
    }
    Ok(out)
}
/// Whether A z - c' t of party l lies near the point at each place.
fn near(g: &Group, point: &[u32], l: usize, c: &Poly, z: &[Poly]) -> bool {
    let (row, mut w, mut fine) = (&g.row, vec![[0u32; 256]; g.row.k2()], true);
    let key = 1 + ((row.terms() as u32) << (row.nb2 - 10));
    let (wide, other) = (row.hw as u32 * (CELL / row.l0) + key, row.ha as u32 * row.coarse_step() + key);
    g.a.times(z, &mut w);
    for s in 0..w.len() {
        ring::sub_assign(&mut w[s], &ring::multiply(c, &g.images[l][s]));
    }
    for p in 0..point.len() {
        let size = ring::size(ring::centre(ring::sub(w[p / 256][p % 256], point[p])));
        fine &= size <= if p < 256 { wide } else { other };
    }
    fine
}
fn close(g: &Group, commit: &[u8], seeds: &[u8], l: usize, j: usize, c: &Poly, reply: &[u8]) -> bool {
    match point(g, commit, seeds, l, j) {
        Ok(x) => near(g, &x, l, c, &clear(&g.row, reply)),
        Err(_) => false,
    }
}
/// The first place, from 1, whose response to attempt j lies far from its point, or 0. A masked response cannot be
/// tested alone, so a false one names nobody.
pub(crate) fn far(
    g: &Group,
    commits: &[Vec<u8>],
    seeds: &[u8],
    j: usize,
    c: &Poly,
    replies: &[Vec<u8>],
) -> usize {
    let mut failed = 0;
    for l in 0..g.images.len() {
        if failed == 0 && replies[l].len() > 1 && !close(g, &commits[l], seeds, l, j, c, &replies[l]) {
            failed = l + 1;
        }
    }
    failed
}

#[cfg(feature = "trial-rows")]
pub mod units;
