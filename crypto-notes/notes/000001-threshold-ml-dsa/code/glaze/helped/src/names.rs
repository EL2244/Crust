//! The names, hashes and lengths that differ from those of pingo.
use crate::Abort;
use crate::Layout;
use crate::key::Group;
use pingo::hash;
use pingo::hash::Digest;
use pingo::hash::Seed;
use pingo::hash::number;
use pingo::names as base;
use pingo::names::KAPPA_SIZES;
use pingo::names::Roots;
use pingo::wire;
use pingo::wire::Reader;

/// The parties at a list of places, as a group.
pub fn group(order: &[usize], places: &[usize]) -> u64 {
    let mut out = 0;
    for a in 0..places.len() {
        out |= 1 << order[places[a]];
    }
    out
}

/// A list of parties as a group.
pub fn all(parties: &[usize]) -> u64 {
    let mut out = 0;
    for p in 0..parties.len() {
        out |= 1 << parties[p];
    }
    out
}

/// The place of a party, if it has one.
pub fn place(order: &[usize], party: usize) -> Option<usize> {
    let mut out = None;
    for p in 0..order.len() {
        if order[p] == party {
            out = Some(p);
        }
    }
    out
}

/// Reads a group of parties from 8 bytes.
pub fn read_group(r: &mut Reader) -> Result<u64, Abort> {
    Ok(u64::from_le_bytes(r.array::<8>()?))
}

/// The request of Name: the signer set, the blocks, the attempts of a block and the named active signers.
pub fn request(set: &[usize], layout: Layout, active: &[usize]) -> Vec<u8> {
    let mut out = base::request(set, layout);
    for a in 0..active.len() {
        out.extend_from_slice(&number(active[a]));
    }
    out
}

/// The content of a block, which names the approvers.
pub fn content(tr: &Digest, b: usize, mu: &Digest, approvers: u64, cms: &[u8], sum: &Digest) -> Digest {
    hash::digest("pingo/helped-content", &[tr, &number(b), mu, &approvers.to_le_bytes(), cms, sum])
}

/// The approval key of a holder outside the signer set for a keeper, under their pair key.
pub fn approval(pair: &Seed, kid: &Digest, mu: &Digest, from: usize, to: usize) -> [u8; 32] {
    hash::bytes("pingo/helped-approval", &[pair, kid, mu, &number(from), &number(to)])
}

/// The turns that a pool uses.
pub fn turns(g: &Group, layout: Layout) -> usize {
    layout.blocks.min(g.plan.turns())
}

/// Bytes that the signer at a place sends in Roots.
pub fn roots_len(g: &Group, layout: Layout, place: usize) -> usize {
    let mut out = 0;
    for turn in 0..turns(g, layout) {
        out += if g.slot(turn, place).is_some() { base::kappa_len(&g.d) } else { 0 };
    }
    for b in 0..layout.blocks {
        out += if g.slot(b, place).is_some() { 64 } else { 0 };
    }
    out
}

/// Reads what the signer at a place sent in Roots.
pub fn read_roots(g: &Group, layout: Layout, place: usize, bytes: &[u8]) -> Result<Roots, Abort> {
    let mut r = Reader::new(bytes);
    let kappa = read_kappa(g, layout, place, &mut r)?;
    let roots = read_tops(g, layout, place, &mut r)?;
    r.done()?;
    Ok(Roots { kappa, roots })
}

/// The masked kappa of each turn.
fn read_kappa(g: &Group, layout: Layout, place: usize, r: &mut Reader) -> Result<Vec<Vec<i128>>, Abort> {
    let mut kappa = Vec::new();
    for turn in 0..turns(g, layout) {
        kappa.push(match g.slot(turn, place) {
            Some(_) => wire::unpack_masked(r.take(base::kappa_len(&g.d))?, &KAPPA_SIZES, g.d.extra)?,
            None => Vec::new(),
        });
    }
    Ok(kappa)
}

/// The root of each block.
fn read_tops(g: &Group, layout: Layout, place: usize, r: &mut Reader) -> Result<Vec<Digest>, Abort> {
    let mut roots = Vec::with_capacity(layout.blocks);
    for b in 0..layout.blocks {
        roots.push(match g.slot(b, place) {
            Some(_) => r.array::<64>()?,
            None => [0; 64],
        });
    }
    Ok(roots)
}
