//! The prover's side of what the forms share: the search for a stack, the key table of a shard and the inner
//! proofs of a shard.

pub use circuits::forms::common::*;

use crate::boolean::slot;
use crate::forms::inner::wirings::StackedInner;
use crate::forms::messages::Words;
use crate::forms::systems::CODE_BITS;
use crate::forms::systems::DATA_CODE;
use crate::lattice::inner::key_table::KeyTable;
use crate::lattice::inner::ring_check::KeyRows;
use crate::lattice::inner::system::InnerSystem;
use crate::lattice::inner::system::prove_each;
use crate::lattice::inner::system::prove_one_message;
use crate::lattice::set::PK_BYTES;
use crate::lattice::set::SIG_BYTES;
use crate::outer::context::Shape;
use crate::outer::fold::Fixed;
use crate::outer::layout::Layout;
use crate::outer::layout::Stack;
use crate::outer::place;
use crate::outer::place::Goal;
use crate::outer::tile;

/// The least stack that holds a circuit over these inner proofs, whose fold runs over that stack, and the
/// circuit's layout on it, which fit gives. The stack grows until it holds both the inner proof's tables and
/// the layout.
pub(crate) fn search_stack(
    sys: InnerSystem,
    accumulator: Fixed,
    fit: impl Fn(&StackedInner) -> Option<Layout>,
) -> Result<(Stack, Layout), String> {
    let (mu, m) = StackedInner::dims(&sys);
    let st = Stack { mu: mu.max(accumulator.cols), m: m.max(accumulator.rows), lty: CODE_BITS };
    let mut base = StackedInner { sys, st, ty0: DATA_CODE };
    for _ in 0..6 {
        let (st, lay) = (base.st, fit(&base).ok_or("the inner proofs cannot be placed side by side")?);
        base.st = Stack { mu: st.mu.max(lay.mu), m: st.m.max(lay.m()), lty: CODE_BITS };
        if base.st == st {
            return Ok((st, lay));
        }
    }
    Err("no fixed point in 6 rounds".into())
}
/// The layout of a circuit whose loop runs over k inner proofs, which are placed side by side.
pub(crate) fn fit_proofs(
    mut shape: Shape,
    inner_loop: &'static str,
    k: usize,
    first_folds: usize,
) -> Option<Layout> {
    if k == 1 {
        return Some(place::place_fit(shape, &Goal { k0: Some(first_folds), ..Default::default() }).lay);
    }
    Some(tile::solve(&mut shape, inner_loop, k, 6, first_folds)?.0)
}
/// The key table of a shard under the header's salt words, with each key's matrix drawn from its address
/// (moraine-two-layer.md, section 5).
pub fn key_table(
    s: &InnerSystem,
    keys: &[&[u8; PK_BYTES]],
    sigma: &SaltWords,
) -> Result<KeyTable, &'static str> {
    let rows = keys.iter().map(|k| KeyRows::from_pk(k)).collect();
    // The outer Err names a short matrix, which registration tests after the addresses.
    KeyTable::register(&s.p, rows, sigma).map_err(|_| "a short pair")?
}
/// An inner proof on the message that s holds, under the salt that s holds. The error is the inner prover's.
pub fn prove_inner(
    s: &InnerSystem,
    key_table: &KeyTable,
    indices: &[usize],
    sigs: &[&[u8; SIG_BYTES]],
    retry: u64,
) -> Result<InnerWitness, usize> {
    Ok(InnerWitness {
        lanes: slot::select_words(&s.mprime),
        com: key_table.com_words(),
        shard: 0,
        path: vec![],
        bits: s.bitmap(indices),
        proof: prove_one_message(s, key_table, indices, sigs, [retry, 0, 0, 0])?,
    })
}
/// An inner proof with a message for each slot, on a system after set_each. slots holds the words of each
/// active slot (messages::slots), and the message digest names them. The witness's lanes hold the digest.
pub(crate) fn prove_inner_each(
    s: &InnerSystem,
    key_table: &KeyTable,
    indices: &[usize],
    sigs: &[&[u8; SIG_BYTES]],
    digest: &[u64],
    slots: &[Words],
    retry: u64,
) -> Result<InnerWitness, usize> {
    Ok(InnerWitness {
        lanes: digest.to_vec(),
        com: key_table.com_words(),
        shard: 0,
        path: vec![],
        bits: s.bitmap(indices),
        proof: prove_each(s, key_table, indices, sigs, digest, slots, [retry, 0, 0, 0])?,
    })
}
