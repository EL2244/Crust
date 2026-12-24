//! The public names, deals and lengths that signers and the coordinator form alike.
use super::deal::Deal;
use super::fp;
use super::fp::Ext;
use super::fp::Fp;
use super::gf;
use super::gf::Big;
use super::link;
use super::relation;
use crate::Abort;
use crate::Layout;
use crate::key::Group;
use mldsa::keccak::Stream;
use pingo::hash;
use pingo::hash::Digest;
use pingo::hash::number;
use pingo::names::CELLS;
use pingo::names::SD;
use pingo::names::input;
use pingo::params::KAPPA;
use pingo::params::SCORE_BITS;
use pingo::tree;
use pingo::wire;
use pingo::wire::Reader;
use zeroize::Zeroize;

/// One string for each place.
pub type Each = Vec<Vec<u8>>;

/// The request of Name: all holders, the blocks and the attempts of a block.
pub fn request(g: &Group, layout: Layout) -> Vec<u8> {
    let mut set = Vec::with_capacity(g.d.row.n);
    for p in 0..g.d.row.n {
        set.push(p);
    }
    pingo::names::request(&set, layout)
}

/// The twins of all blocks.
pub fn twins(layout: Layout) -> usize {
    SCORE_BITS * layout.blocks
}

/// The values of the deal of a pool: kappa, the twins of blocks and those of the link.
pub fn pooled(layout: Layout) -> usize {
    KAPPA + twins(layout) + link::TESTS
}

fn deal(g: &Group, pid: &Digest, p: usize, kind: u8, b: usize, residues: usize, small: usize) -> Deal {
    Deal::new(g.d.row.t, g.d.row.f, g.plan.receivers(), pid, p, p, kind, b, residues, small)
}

/// The deal of a pool.
pub fn pool_deal(g: &Group, pid: &Digest, layout: Layout, p: usize) -> Deal {
    deal(g, pid, p, 0, 0, pooled(layout), 0)
}

/// The deal of a link.
pub fn link_deal(g: &Group, pid: &Digest, layout: Layout, p: usize) -> Deal {
    deal(g, pid, p, 1, 0, link::sharings(twins(layout)), 0)
}

/// The deals of a block. A keeper adds its two blinds.
pub fn block_deal(g: &Group, pid: &Digest, b: usize, p: usize) -> Deal {
    let keeper = usize::from(p <= g.d.row.f);
    deal(g, pid, p, 2, b, relation::MASKS + 3 * keeper, gf::DEGREE * keeper)
}

/// Bytes of what all read of a message of Roots: roots of blocks, root of the deal, masked values and a digest.
pub fn rooted_len(layout: Layout) -> usize {
    64 * layout.blocks + 64 + fp::BYTES * pooled(layout) + 64
}

/// Bytes of what all read of a message of Link.
pub fn linked_len(layout: Layout) -> usize {
    64 + link::body_len(twins(layout))
}

/// Bytes of what all read of a proof: salt, path, root of the deals, chi and body.
pub fn proof_len(layout: Layout) -> usize {
    32 + 64 * tree::depth(layout.attempts) + 64 + 2 + relation::BODY
}

/// Bytes of a reply to Answer.
pub fn answer_len(g: &Group) -> usize {
    (fp::EXT_BYTES + gf::BYTES) * (g.d.row.f + 1) + pingo::names::RESPONSE
}

/// Bytes of the cells of a block.
pub fn cells_len(g: &Group, layout: Layout) -> usize {
    layout.attempts * CELLS * g.plan.row().cell as usize / 8
}

/// Reads count residues.
pub fn residues(bytes: &[u8], count: usize) -> Result<Vec<Fp>, Abort> {
    let (mut r, mut out) = (Reader::new(bytes), Vec::with_capacity(count));
    for _ in 0..count {
        out.push(residue(&mut r)?);
    }
    r.done()?;
    Ok(out)
}

fn residue(r: &mut Reader) -> Result<Fp, Abort> {
    Fp::decode(&r.array::<{ fp::BYTES }>()?).ok_or(Abort::Malformed)
}

/// A leaf. name is (pid, block, party).
pub fn leaf(name: &[u8], k: usize, salt: &[u8; 32], masked: &[Fp]) -> Digest {
    let mut values = Vec::with_capacity(fp::BYTES * masked.len());
    for i in 0..masked.len() {
        masked[i].encode(&mut values);
    }
    let out = hash::digest("pingo/dealt-leaf", &[name, &number(k), salt, &values]);
    values.zeroize();
    out
}

/// The root of a block, from the roots of its leaves and of its deals.
pub fn block_root(name: &[u8], leaves: &Digest, deals: &Digest) -> Digest {
    hash::digest("pingo/dealt-block", &[name, leaves, deals])
}

/// The digest of the bytes that a signer opens at the toss.
pub fn sealed(pid: &Digest, party: usize, opening: &[u8]) -> Digest {
    hash::digest("pingo/dealt-toss", &[pid, &number(party), opening])
}

/// tr, from lst, the coins and all openings.
pub fn turn(lst: &Digest, coins: &pingo::engine::Coins, openings: &[u8]) -> Digest {
    let mut masked = Vec::with_capacity(2 * coins.masked.len());
    for k in 0..coins.masked.len() {
        masked.extend_from_slice(&coins.masked[k].to_le_bytes());
    }
    hash::digest("pingo/dealt-turn", &[lst, &coins.digest, &masked, openings])
}

/// tr', and the stream of the weights of both pool values.
pub fn linked(tr: &Digest, messages: &[Vec<u8>]) -> (Digest, Stream) {
    let (mut s, mut out) = (hash::xof_two("pingo/dealt-linked", &[tr], messages), [0u8; 64]);
    s.squeeze(&mut out);
    (out, s)
}

/// cm and the pad of the cells of a block, from sd. name is (pid, block, party).
pub fn commit(g: &Group, layout: Layout, name: &[u8], sd: &[u8; SD]) -> (Digest, Vec<u32>) {
    let (mut s, bits) = (hash::xof("pingo/commit", &[name, sd]), g.plan.row().cell);
    let (mut cm, mut bytes) = ([0u8; 64], vec![0u8; cells_len(g, layout)]);
    s.squeeze(&mut cm);
    s.squeeze(&mut bytes);
    let (mut pad, mut held, mut count) = (Vec::with_capacity(layout.attempts * CELLS), 0u32, 0);
    for i in 0..bytes.len() {
        held |= (bytes[i] as u32) << count;
        count += 8;
        if count >= bits {
            pad.push(held & ((1 << bits) - 1));
            held >>= bits;
            count -= bits;
        }
    }
    bytes.zeroize();
    (cm, pad)
}

/// Takes one pad off, and says whether sd opens cm.
fn unpad(g: &Group, layout: Layout, name: &[u8], sd: &[u8; SD], cm: &[u8], cells: &mut [u32]) -> bool {
    let (formed, pad) = commit(g, layout, name, sd);
    for x in 0..cells.len() {
        cells[x] = cells[x].wrapping_sub(pad[x]) & ((1 << g.plan.row().cell) - 1);
    }
    formed[..] == cm[..]
}

/// The summed cells of each attempt of a block, once each sd has opened its cm.
pub fn open(
    g: &Group,
    layout: Layout,
    pid: &Digest,
    b: usize,
    cms: &[u8],
    padded: &[u8],
    sds: &[[u8; SD]],
) -> Result<Vec<[u16; 256]>, Abort> {
    let (mut cells, mut fine) = (wire::unpack(padded, g.plan.row().cell, layout.attempts * CELLS)?, true);
    for p in 0..sds.len() {
        fine &= unpad(g, layout, &input(pid, &[b, p]), &sds[p], &cms[64 * p..64 * p + 64], &mut cells);
    }
    if !fine {
        return Err(Abort::Test);
    }
    let mut out = vec![[0u16; 256]; cells.len() / 256];
    for x in 0..cells.len() {
        out[x / 256][x % 256] = cells[x] as u16;
    }
    Ok(out)
}

/// Whether a masked coin and the listed scores, less what they carry, sum to a value of the window.
pub fn passes(g: &Group, coin: u16, scores: &[u16]) -> bool {
    let mut v = coin as u32;
    for p in 0..scores.len() {
        v += scores[p] as u32 + relation::LIFT as u32;
    }
    g.d.in_window(v)
}

/// The view, and the stream of its weights. call holds the attempt, the commitment hash and the scores, as sent.
pub fn view(ct: &Digest, call: &[u8], proofs: &[Vec<u8>]) -> (Digest, Stream) {
    let (mut s, mut vw) = (hash::xof_two("pingo/dealt-view", &[ct, call], proofs), [0u8; 64]);
    s.squeeze(&mut vw);
    (vw, s)
}

/// The stream of a keeper's lock.
pub fn lock(vw: &Digest, keeper: usize, key: &Ext, twin: &Big) -> Stream {
    let mut keys = Vec::with_capacity(fp::EXT_BYTES + gf::BYTES);
    key.encode(&mut keys);
    twin.encode(&mut keys);
    let out = hash::xof("pingo/dealt-lock", &[vw, &number(keeper), &keys]);
    keys.zeroize();
    out
}
