//! The rows store and store-pool of the benchmarks. In memory, heads of vectors, spare room (except one wiped
//! vector per attempt), pointers, padding, counts and the phase of each block (under 400 bytes) are left out.
use glaze::params::Row;
use glaze_joined::form::{BOUND, Form, LATE};
use glaze_joined::keys::{Group, List};

fn gated(form: Form) -> bool {
    form.kind == BOUND || form.kind == LATE
}

/// A ready pool in memory. By block a seed, a cap, its leaves and T nodes, by quartet four lists of four values, the
/// ties, and then nu, five strings of 64 bytes, sn and the set.
pub fn pool_bytes(form: Form, row: &Row, blocks: usize) -> usize {
    let (p, t) = (form.block().expect("a form of the specifications"), row.signers);
    let quartets = (blocks * row.per_block).div_ceil(4);
    // The tossed form keeps the nodes of all members, T - 1 roots and a half.
    let nodes = if form.tossed() { t + row.t } else { row.t };
    let pool = blocks * (32 + p.cap_bytes() + p.digest * (row.per_block + nodes)) + quartets * 128 + 32 * t;
    // Behind gates: the last node, the key's name, the seed and the mark, and by member a number and a link key.
    let more = if gated(form) { 3 * 64 + 32 + 40 * t } else { 0 };
    pool + 32 + 5 * 64 + 65 + 8 * t + more
}

/// What a committed block adds in memory. By attempt the first part of the nonce, three vectors of 257 values (one is
/// wiped and keeps its room), 48 bytes of numbers and, in the late form, a salt and a leaf. Then the seed of the pads
/// and, behind gates, the commitment.
pub fn committed_bytes(g: &Group) -> usize {
    let (form, row) = (g.row.form, &g.row.core);
    let attempt =
        8 * 256 * row.format.l() + 257 * (16 + 16 + 8) + 48 + if form.kind == LATE { 128 } else { 0 };
    row.per_block * attempt + glaze_joined::wire::seed_bytes(g) + if gated(form) { 64 } else { 0 }
}

/// The public part of a listed key: the key, t0 at 13 bits a value, the list, and u_0 at 8 bytes a value.
pub fn public_bytes(g: &Group, list: &List) -> usize {
    let listed = 2 + 1 + list.rows().len() + 4 + 4 * list.sets().len();
    g.public.pk.len() + 416 * g.public.t0.len() + listed + 8 * 256 * g.centre.as_ref().map_or(0, |u| u.len())
}

/// The file of the steering, and the pass of its test for one row, which holds the row's number and bd beside pd.
pub const FILED: usize = glaze::centred::FILE_BYTES + size_of::<glaze::centred::Passed>();
