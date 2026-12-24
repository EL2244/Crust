//! From a tree to a VOLE correlation (Section 6), and its consistency check (Section 4.2.3).

use crate::challenge::Chall3;
use crate::hash::{self, Chall1, Iv};
use crate::params::{DEGREE, N_MASK, N_MULT, Params};
use crate::tree::{self, Tree};
use tf_core::shake::Shake128;
use tf_core::{BitMatrix, Gf128, ct};

/// The signer's side of the VOLE. Both methods are F2-linear, so they apply to additive shares too.
#[derive(Clone)]
pub struct Correlation {
    /// 1 by `ell`.
    pub u: BitMatrix,
    /// `ell` elements, with `q = v + u * Delta`.
    pub v: Vec<Gf128>,
    /// The field-valued masks.
    pub u_bar: [Gf128; N_MASK],
    /// Their tags, with `q_bar = v_bar + u_bar * Delta`.
    pub v_bar: [Gf128; N_MASK],
}

/// The response to the first challenge.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VoleHash {
    /// `u` tilde.
    pub u: [Gf128; 4],
    /// `V` tilde.
    pub v: [Gf128; 4],
}

impl Correlation {
    /// The response to the first challenge.
    pub fn hash(&self, chall1: &Chall1) -> VoleHash {
        let mut u = Vec::with_capacity(self.v.len());
        for row in 0..self.v.len() {
            u.push(Gf128::ONE.times_bit(self.u.get(0, row)));
        }
        let hash =
            VoleHash { u: vole_hash(chall1, &u, &self.u_bar), v: vole_hash(chall1, &self.v, &self.v_bar) };
        ct::wipe(&mut u);
        hash
    }

    /// The masks of the proof coefficients (Fig. 7.19).
    pub fn proof_masks(&self) -> [Gf128; DEGREE] {
        let mut masks = [Gf128::ZERO; DEGREE];
        for j in 0..DEGREE - 1 {
            masks[j] ^= self.v_bar[j];
            masks[j + 1] ^= self.u_bar[j];
        }
        masks
    }
}

impl Drop for Correlation {
    fn drop(&mut self) {
        ct::wipe(self.u.words_mut());
        [&mut self.v[..], &mut self.u_bar, &mut self.v_bar].into_iter().for_each(ct::wipe);
    }
}

/// VOLEHash (Fig. 4.4) of `rows` and the first six masks, padded by the other four.
pub(crate) fn vole_hash(chall1: &Chall1, rows: &[Gf128], masks: &[Gf128; N_MASK]) -> [Gf128; 4] {
    let (weights, points) = (hash::decode::<4>(&chall1[..64]), hash::decode::<5>(&chall1[64..]));
    let sums = horner(horner([Gf128::ZERO; 5], &points, rows), &points, &masks[..DEGREE - 1]);
    let mut out = [Gf128::ZERO; 4];
    for j in 0..4 {
        out[j] = (weights[j] * sums[0]) ^ sums[j + 1] ^ masks[DEGREE - 1 + j];
    }
    out
}

/// Continues Horner's rule at five points with the coefficients `rows`.
fn horner(mut sums: [Gf128; 5], points: &[Gf128; 5], rows: &[Gf128]) -> [Gf128; 5] {
    for row in 0..rows.len() {
        for j in 0..5 {
            sums[j] = (sums[j] * points[j]) ^ rows[row];
        }
    }
    sums
}

/// The output of VOLECommit.
pub struct Commitment {
    /// The tree and its leaf commitments.
    pub tree: Tree,
    /// The corrections `c_1` onwards, `tau - 1` by `ell`.
    pub c: BitMatrix,
    /// The gate corrections, `N_MASK` by `N_MULT`.
    pub c_mult: BitMatrix,
    /// The secret correlation.
    pub correlation: Correlation,
}

/// The high bits of the masks, `N_MASK` by `w_grind`.
pub fn derive_u_hi(params: &Params, root: Gf128, iv: &Iv) -> BitMatrix {
    let block = tree::prg::<1>(root, iv, tree::U_HI_TWEAK)[0].to_u128();
    // A row has at most eight bits.
    let mut rows = [0; N_MASK];
    for m in 0..N_MASK {
        rows[m] = (block >> (m * params.w_grind)) as u8;
    }
    BitMatrix::from_bytes(N_MASK, params.w_grind, &rows)
}

/// VOLECommit (Fig. 6.2). `u_hi` is `N_MASK` by `w_grind` and must be as secret as `root`.
pub fn commit(params: &Params, root: Gf128, u_hi: &BitMatrix, iv: &Iv) -> Commitment {
    let tables = params.tables();
    let tree = Tree::expand(params, root, iv);
    let (sums, columns) = convert(params, &tree.seeds, iv);

    let witness_rows = sums.slice_lanes(0..params.ell);
    let u = BitMatrix::from_bytes(1, params.ell, witness_rows.row_bytes(0));
    let mut c = BitMatrix::zero(params.tau - 1, params.ell);
    for i in 1..params.tau {
        c.xor_row(i - 1, &witness_rows, i);
        c.xor_row(i - 1, &u, 0);
    }

    let mask_rows = sums.slice_lanes(params.ell..params.ell + 128).to_elements();
    let mut residues = [Gf128::ZERO; N_MASK];
    for m in 0..N_MASK {
        residues[m] = mask_bits(params, &mask_rows, u_hi.row_bytes(m)[0], m);
    }
    let u_bar = BitMatrix::from_elements(&residues).transpose().mix_rows(&tables.w_mask);

    let mut labels = gate_labels(params, &columns);
    let (pads, offset) = (gate_hashes(iv, &labels), u.slice_lanes(0..128));
    for gate in 0..N_MULT {
        labels.xor_row(gate, &offset, 0);
    }
    let c_mult = (gate_hashes(iv, &labels) ^ &pads ^ &u_bar.mix_rows(&tables.f)).transpose();

    let (v, v_bar) = lift_to_field(params, &columns, &pads);
    Commitment { tree, c, c_mult, correlation: Correlation { u, v, u_bar: masks_from_lanes(&u_bar), v_bar } }
}

/// The residues of mask `m`, in the columns of each vector, followed by its high bits.
fn mask_bits(params: &Params, mask_rows: &[Gf128], high: u8, m: usize) -> Gf128 {
    let mut bits = u128::from(high) << params.n_delta();
    for i in 0..params.tau {
        let residue = mask_rows[i].to_u128() >> (m * params.depth(0)) & ((1 << params.depth(i)) - 1);
        bits ^= residue << params.columns(i).start;
    }
    Gf128::new(bits)
}

/// The verifier's side of the VOLE.
pub(crate) struct Keys {
    pub delta: Gf128,
    pub q: Vec<Gf128>,
    pub q_bar: [Gf128; N_MASK],
}

/// VOLEReconstruct (Fig. 6.3), given the reconstructed tree.
pub(crate) fn reconstruct(
    params: &Params,
    tree: &Tree,
    chall3: Chall3,
    c: &BitMatrix,
    c_mult: &BitMatrix,
    iv: &Iv,
) -> Keys {
    let tables = params.tables();
    let selector =
        BitMatrix::from_elements(&[Gf128::new(chall3.bits())]).slice_lanes(0..params.n_delta()).transpose();

    // Each column becomes the sum over the half of the leaves that excludes the hidden one, so the
    // stream of the placeholder seed cancels.
    let (sums, mut columns) = convert(params, &tree.seeds, iv);
    for i in 0..params.tau {
        for column in params.columns(i) {
            if selector.get(column, 0) {
                columns.xor_row(column, &sums, i);
                if i > 0 {
                    columns.xor_row(column, c, i - 1);
                }
            }
        }
    }

    let mut gate_shares = gate_hashes(iv, &gate_labels(params, &columns));
    let (gate_inputs, corrections) = (selector.mix_rows(&tables.g), c_mult.transpose());
    for gate in 0..N_MULT {
        if gate_inputs.get(gate, 0) {
            gate_shares.xor_row(gate, &corrections, gate);
        }
    }

    let (q, q_bar) = lift_to_field(params, &columns, &gate_shares);
    Keys { delta: selector.mix_rows(&tables.w_crt).transpose().to_elements()[0], q, q_bar }
}

/// ConvertToVOLE (Fig. 5.6). Returns the sum of each vector's streams, and for each challenge bit
/// the sum over the leaves whose index has that bit set. Streams are rounded up to whole blocks.
fn convert(params: &Params, seeds: &[Gf128], iv: &Iv) -> (BitMatrix, BitMatrix) {
    if params.even_mansour {
        convert_blocks::<6>(params, seeds, iv)
    } else {
        convert_blocks::<9>(params, seeds, iv)
    }
}

fn convert_blocks<const N: usize>(params: &Params, seeds: &[Gf128], iv: &Iv) -> (BitMatrix, BitMatrix) {
    assert!(params.stream_bits() <= 128 * N);
    let (mut sums, mut columns) = (Vec::with_capacity(params.tau), Vec::with_capacity(params.n_delta()));
    for i in 0..params.tau {
        let seeds = &seeds[params.leaf_index(i, 0)..params.leaf_index(i + 1, 0)];
        let (subtrees, halves) = convert_vector::<N>(seeds, iv, tree::stream_tweak(i));
        sums.push(subtrees[params.depth(i)]);
        columns.extend_from_slice(&halves[..params.depth(i)]);
    }
    (matrix(&sums), matrix(&columns))
}

/// One value for each height in a vector, which has at most `2^11` leaves.
type Levels<const N: usize> = [[Gf128; N]; 12];

/// The sum of the last completed subtree of each height, and the columns of one vector.
fn convert_vector<const N: usize>(seeds: &[Gf128], iv: &Iv, tweak: u32) -> (Levels<N>, Levels<N>) {
    let (mut subtrees, mut columns) = ([[Gf128::ZERO; N]; 12], [[Gf128::ZERO; N]; 12]);
    for j in 0..seeds.len() {
        let mut sum = tree::prg(seeds[j], iv, tweak);
        let height = (j + 1).trailing_zeros() as usize;
        for level in 0..height {
            add(&mut columns[level], &sum);
            add(&mut sum, &subtrees[level]);
        }
        subtrees[height] = sum;
    }
    (subtrees, columns)
}

#[inline]
fn add<const N: usize>(sum: &mut [Gf128; N], term: &[Gf128; N]) {
    for block in 0..N {
        sum[block] ^= term[block];
    }
}

fn matrix<const N: usize>(rows: &[[Gf128; N]]) -> BitMatrix {
    let mut bytes = Vec::with_capacity(16 * N * rows.len());
    for row in 0..rows.len() {
        for block in 0..N {
            bytes.extend_from_slice(&rows[row][block].to_bytes());
        }
    }
    BitMatrix::from_bytes(rows.len(), 128 * N, &bytes)
}

fn gate_labels(params: &Params, columns: &BitMatrix) -> BitMatrix {
    columns.slice_lanes(0..128).mix_rows(&params.tables().g)
}

/// The input of `H_5` after `iv`, with the domain byte.
#[inline]
fn gate_input(labels: &BitMatrix, gate: usize) -> [u8; 21] {
    let mut input = [hash::GATE; 21];
    input[..4].copy_from_slice(&(gate as u32).to_le_bytes());
    input[4..20].copy_from_slice(labels.row_bytes(gate));
    input
}

// Gates are hashed eight at a time, and a hash has one bit for each mask, in two bytes.
const _: () = assert!(N_MULT.is_multiple_of(8) && N_MASK.div_ceil(8) == 2);

/// `H_5` of each gate's label, `N_MULT` by `N_MASK`.
fn gate_hashes(iv: &Iv, labels: &BitMatrix) -> BitMatrix {
    let mut prefix = Shake128::new();
    prefix.absorb(iv);
    let mut outputs = Vec::with_capacity(2 * N_MULT);
    let mut inputs = [[0; 21]; 8];
    for group in 0..N_MULT / 8 {
        for i in 0..8 {
            inputs[i] = gate_input(labels, 8 * group + i);
        }
        let mut sponges = prefix.times8();
        sponges.absorb([
            &inputs[0], &inputs[1], &inputs[2], &inputs[3], &inputs[4], &inputs[5], &inputs[6], &inputs[7],
        ]);
        let hashes = sponges.finish::<2>();
        for i in 0..8 {
            outputs.extend_from_slice(&hashes[i]);
        }
    }
    BitMatrix::from_bytes(N_MULT, N_MASK, &outputs)
}

/// Combines the small VOLEs into field elements: `(v, v_bar)` for the signer and `(q, q_bar)` for
/// the verifier.
fn lift_to_field(
    params: &Params,
    columns: &BitMatrix,
    gate_shares: &BitMatrix,
) -> (Vec<Gf128>, [Gf128; N_MASK]) {
    let tables = params.tables();
    let rows = columns.slice_lanes(0..params.ell).mix_rows(&tables.w_crt).transpose().to_elements();

    let mask_rows = columns.slice_lanes(params.ell..params.stream_bits()).transpose();
    let mut residues = [Gf128::ZERO; N_MASK];
    for m in 0..N_MASK {
        residues[m] = mask_residues(params, &mask_rows, m);
    }
    let residues = BitMatrix::from_elements(&residues).slice_lanes(0..params.n_delta());
    let masks = residues.transpose().mix_rows(&tables.w_tree) ^ &gate_shares.mix_rows(&tables.w_gate);
    (rows, masks_from_lanes(&masks))
}

/// The share of mask `m` modulo each `M_i`, in the columns of vector `i`.
fn mask_residues(params: &Params, mask_rows: &BitMatrix, m: usize) -> Gf128 {
    // No vector is deeper than 11.
    let (moduli, mut rows) = (&params.tables().moduli, [0; 11]);
    for row in 0..params.depth(0) {
        rows[row] = hash::decode::<1>(mask_rows.row_bytes(m * params.depth(0) + row))[0].to_u128();
    }
    let mut residues = 0;
    for i in 0..params.tau {
        let (start, depth) = (params.columns(i).start, params.depth(i));
        // Horner's rule in x modulo M_i, over this mask's rows.
        let mut residue = 0;
        for step in 0..depth {
            residue = (residue << 1) ^ (u64::from(moduli[i]) & ct::mask(residue >> (depth - 1) == 1));
            residue ^= (rows[depth - 1 - step] >> start) as u64 & ((1 << depth) - 1);
        }
        residues ^= u128::from(residue) << start;
    }
    Gf128::new(residues)
}

fn masks_from_lanes(masks: &BitMatrix) -> [Gf128; N_MASK] {
    let mut out = [Gf128::ZERO; N_MASK];
    out.copy_from_slice(&masks.transpose().to_elements());
    out
}
