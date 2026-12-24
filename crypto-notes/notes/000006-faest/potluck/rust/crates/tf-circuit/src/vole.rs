//! VOLECommit (FAEST v3, Fig. 6.2).

use crate::keccak;
use crate::owf::Encryption;
use crate::rounds::RoundPrice;
use crate::tree::{self, Tree};
use faest::Params;
use faest::hash::{self, Iv};
use faest::params::{N_MASK, N_MULT};
use tf_core::bits::{xor_bits, xor_into};
use tf_core::{BitMatrix, ct};
use tf_mpc::{Abb, Result, Shared};

/// The outputs of VOLECommit, all still secret, but without `com`: that is hashed in the clear
/// once the leaf commitments have been opened.
pub struct VoleCommitment {
    /// Every tree node, `2L - 1` by 128.
    pub nodes: Shared,
    /// One row per leaf, in the order of [`Params::leaf_index`].
    pub leaf_commitments: Shared,
    /// The VOLE corrections, `tau - 1` by `ell`.
    pub c: Shared,
    /// The gate corrections, `N_MASK` by `N_MULT`.
    pub c_mult: Shared,
    /// The VOLE bits, 1 by `ell`.
    pub u: Shared,
    /// Their tags, `ell` by 128.
    pub v: Shared,
    /// The masks, `N_MASK` by 128.
    pub u_bar: Shared,
    /// Their tags, `N_MASK` by 128.
    pub v_bar: Shared,
}

/// Runs VOLECommit once per IV, of which there is at least one, on a root sampled inside the box.
/// The runs share their rounds with each other and with `encryption`.
pub fn vole_commit(
    abb: &mut dyn Abb,
    params: &Params,
    price: RoundPrice,
    ivs: &[Iv],
    encryption: &mut Encryption,
) -> Result<Vec<VoleCommitment>> {
    let stage = abb.net().meter().stage("tree");
    let trees = tree::expand(abb, params, price, ivs, encryption)?;

    abb.net().meter().stage("leaves");
    let (mut commitments, labels): (Vec<_>, Vec<_>) =
        trees.into_iter().map(|tree| linear_part(params, tree)).unzip();

    abb.net().meter().stage("gates");
    let labels = Shared::stack(&labels.iter().collect::<Vec<_>>());
    let pads = keccak::shake128(abb, price, &gate_prefixes(ivs), &labels, &[hash::GATE], N_MASK)?.transpose();
    for (t, commitment) in commitments.iter_mut().enumerate() {
        let [pad0, pad1] =
            [2 * t, 2 * t + 1].map(|part| pads.slice_lanes(N_MULT * part..N_MULT * (part + 1)));
        commitment.v_bar ^= &pad0.mix_lanes(&params.tables().w_gate);
        commitment.c_mult ^= &(pad0 ^ &pad1);
    }
    abb.net().meter().stage(stage);
    Ok(commitments)
}

/// The public start of the input of `H_5` for every label.
fn gate_prefixes(ivs: &[Iv]) -> BitMatrix {
    let mut bytes = Vec::new();
    for iv in ivs {
        for gate in (0..N_MULT as u32).chain(0..N_MULT as u32) {
            bytes.extend(iv);
            bytes.extend(gate.to_le_bytes());
        }
    }
    BitMatrix::from_bytes(2 * N_MULT * ivs.len(), 128 + 32, &bytes)
}

/// The commitment as it would be if `H_5` were zero, and the gates' labels: all `L^0`, then all `L^1`.
fn linear_part(params: &Params, tree: Tree) -> (VoleCommitment, Shared) {
    let Tree { nodes, leaf_commitments, streams, u_hi } = tree;
    let tables = params.tables();
    let (sums, columns) =
        streams.into_planes().into_iter().map(|plane| convert_to_vole(params, plane)).unzip();
    let (sums, columns) = (Shared::from_planes(sums), Shared::from_planes(columns));

    let u = sums.select_rows([0]).slice_lanes(0..params.ell());
    let c = sums.select_rows(1..params.tau()).slice_lanes(0..params.ell())
        ^ &u.select_rows(vec![0; params.tau() - 1]);
    let v = columns.slice_lanes(0..params.ell()).mix_rows(&tables.w_crt).transpose();

    let u_low = sums.map(|plane| mask_residues(params, plane));
    let u_bar = Shared::concat(&[&u_low, &u_hi]).mix_lanes(&tables.w_mask);
    let v_bar = columns.map(|plane| tag_residues(params, plane)).mix_lanes(&tables.w_tree);
    let c_mult = u_bar.mix_lanes(&tables.f);

    let labels0 = columns.slice_lanes(0..128).mix_rows(&tables.g);
    let labels1 = u.slice_lanes(0..128).select_rows([0; N_MULT]) ^ &labels0;
    (
        VoleCommitment { nodes, leaf_commitments, c, c_mult, u, v, u_bar, v_bar },
        Shared::stack(&[&labels0, &labels1]),
    )
}

/// ConvertToVOLE (Fig. 5.6) for every vector. Returns a row for each `u_i`, and a row for each
/// column of the `V_i`.
fn convert_to_vole(params: &Params, mut streams: BitMatrix) -> (BitMatrix, BitMatrix) {
    let stride = streams.stride();
    let mut columns = BitMatrix::zero(params.n_delta(), streams.lanes());
    for i in 0..params.tau() {
        let vector =
            &mut streams.words_mut()[stride * params.leaf_index(i, 0)..][..stride * params.vector_leaves(i)];
        for (level, column) in params.columns(i).enumerate() {
            // The first stream of each half already holds the sum of that half.
            for group in vector.chunks_exact_mut((2 * stride) << level) {
                let (low, high) = group.split_at_mut(stride << level);
                xor_into(columns.row_mut(column), &high[..stride]);
                xor_into(&mut low[..stride], &high[..stride]);
            }
        }
    }
    (streams.select_rows((0..params.tau()).map(|i| params.leaf_index(i, 0))), columns)
}

/// The bits of `stream`, a sum of streams of vector `i`, that belong to mask `m`.
fn mask_bits(params: &Params, stream: &[u64], m: usize, i: usize) -> u64 {
    let (mut bits, start) = ([0], params.ell() + m * params.depth(0));
    xor_bits(&mut bits, 0, stream, start..start + params.depth(i));
    bits[0]
}

/// A row for each mask `m`, with `residue(m, i)` in the columns of vector `i`.
fn residues(params: &Params, residue: impl Fn(usize, usize) -> u64) -> BitMatrix {
    let mut out = BitMatrix::zero(N_MASK, params.n_delta());
    for m in 0..N_MASK {
        for i in 0..params.tau() {
            xor_bits(out.row_mut(m), params.columns(i).start, &[residue(m, i)], 0..params.depth(i));
        }
    }
    out
}

/// The masks modulo each `M_i`.
fn mask_residues(params: &Params, sums: &BitMatrix) -> BitMatrix {
    residues(params, |m, i| mask_bits(params, sums.row(i), m, i))
}

/// The masks' tags modulo each `M_i` (Fig. 6.2, line 17).
fn tag_residues(params: &Params, columns: &BitMatrix) -> BitMatrix {
    let moduli = &params.tables().moduli;
    residues(params, |m, i| {
        let mut sum = 0;
        for (power, column) in params.columns(i).enumerate() {
            sum ^= mask_bits(params, columns.row(column), m, i) << power;
        }
        let degree = params.depth(i);
        for shift in (0..degree - 1).rev() {
            sum ^= (u64::from(moduli[i]) << shift) & ct::mask(sum >> (degree + shift) & 1 == 1);
        }
        sum
    })
}
