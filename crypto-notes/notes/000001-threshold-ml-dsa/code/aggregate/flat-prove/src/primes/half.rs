//! Builds the half form's slot oracle (C1) from each signer's vectors z and r, and each signer's w1.
//! The layout of the plane block and the segments follow moraine-flat.md, section 4.
//! The refusal of a signature follows section 3.
use super::lanes::lanes32;
use super::lanes::narrow;
use crate::Signature;
use crate::SlotOracle;
use engine::boolean::arr::map;
use engine::boolean::circuit::Witness;
use engine::lattice::fq as vq;
use flat_verify::fq::Q;
use flat_verify::keys::Key;
use flat_verify::mldsa::K;
use flat_verify::mldsa::L;
use flat_verify::mldsa::N;
use flat_verify::mldsa::Poly;
use flat_verify::mldsa::W1_BYTES;
use flat_verify::pins::Pin;
use flat_verify::planes;
use flat_verify::planes::RANGE_PLANES;
use flat_verify::planes::U_OFFSET;
use flat_verify::planes::Z_OFFSET;
use flat_verify::primes::W1_STEP;
use mldsa::Set::MlDsa65;
use rayon::prelude::*;

/// Words of the plane block that the half form fills: four planes of 16 coefficients a word, for L + K segments.
const HALF_WORDS: usize = 16 * (L + K) * RANGE_PLANES / 4;
/// Splits a value in `[0, 2 offset]` into its planes, where the top plane has the range weight and not a power of 2.
fn range_bits(x: u32, offset: u32) -> u32 {
    const TOP: usize = RANGE_PLANES - 1;
    if x >> TOP == 0 { x } else { (x - planes::range_weight(offset, TOP)) | 1 << TOP }
}
/// Returns the sum over m of `rows[m]` times `columns[m]`, entry by entry, modulo q.
fn products(rows: [&Poly; L + 1], columns: &[Poly; L + 1]) -> Poly {
    let mut out = [0; N];
    for (b, out) in out.as_chunks_mut::<8>().0.iter_mut().enumerate() {
        let eight = |p: &Poly| lanes32(p.as_chunks().0[b]);
        let sum = rows.iter().zip(columns).fold(vq::vz(), |s, (x, y)| vq::mac(s, eight(x), eight(y)));
        *out = narrow(vq::csub(vq::red52(sum)))
    }
    out
}
/// Packs four planes of 16 coefficients, from plane `first` on, into one word.
///
/// Bit `4 ul + d` of the word is plane `first + d` of coefficient `ul`.
fn nibbles(bits: &[u32; 16], first: usize) -> u64 {
    let bytes = map(*bits, |x| (x >> first & 15) as u8);
    let pairs = u128::from_le_bytes(bytes);
    // Each step halves the gaps between nibbles, so the 16 nibbles end up side by side.
    let half = |x: u64| {
        let x = (x | x >> 4) & 0x00ff_00ff_00ff_00ff;
        let x = (x | x >> 8) & 0x0000_ffff_0000_ffff;
        (x | x >> 16) & 0xffff_ffff
    };
    half(pairs as u64) | half((pairs >> 64) as u64) << 32
}
/// Returns one signer's plane block and w1Encode(w1), or None if Verify_internal of FIPS 204 refuses the signature.
fn half_slot(key: &Key, mu: &[u8; 64], signature: &Signature) -> Option<([u64; HALF_WORDS], [u8; W1_BYTES])> {
    let (mut z, mut hint) = ([[0; N]; L], [[false; N]; K]);
    if !mldsa::encode::sig_decode(MlDsa65, signature, &mut z, &mut hint)
        || mldsa::ring::vector_norm(&z, L) > Z_OFFSET
    {
        return None;
    }
    let c_tilde = &signature[..MlDsa65.params().hash];
    // Segments 0 to L - 1 hold z + Z_OFFSET, and segments L to L + K - 1 hold r + U_OFFSET.
    let mut values = [[0; N]; L + K];
    // Columns 0 to L - 1 are NTT(z), and column L is NTT(-c).
    let mut columns = [[0; N]; L + 1];
    for m in 0..L {
        values[m] = z[m].map(|x| (x + Z_OFFSET) % Q);
        vq::ntt(&values[m], Q - Z_OFFSET, &mut columns[m])
    }
    let minus_c = mldsa::sample::challenge(MlDsa65, c_tilde).map(|x| (Q - x) % Q);
    vq::ntt(&minus_c, 0, &mut columns[L]);
    let mut w1 = [[0; N]; K];
    let all = key.rows();
    for k in 0..K {
        let rows = all[k].each_ref();
        let mut w = [0; N];
        vq::intt(&products(rows, &columns), 1, 0, &mut w);
        for u in 0..N {
            w1[k][u] = mldsa::round::use_hint(MlDsa65, hint[k][u], w[u]);
            // UseHint keeps w within 2 gamma2 + 1 of 2 gamma2 w1, so r + U_OFFSET lies in its range.
            values[L + k][u] = (w[u] + U_OFFSET + Q - W1_STEP * w1[k][u]) % Q
        }
    }
    if mldsa::hash::commitment_hash(MlDsa65, mu, &w1)[..c_tilde.len()] != *c_tilde {
        return None;
    }
    let mut planes = [0; HALF_WORDS];
    // Segment m takes 4 RANGE_PLANES words, so word x of it is word 16 b + uh with b = 5 m + x / 16 and uh = x % 16.
    for (m, (value, words)) in values.iter().zip(planes.as_chunks_mut::<{ 4 * RANGE_PLANES }>().0).enumerate()
    {
        let bits = value.map(|x| range_bits(x, if m < L { Z_OFFSET } else { U_OFFSET }));
        for (x, word) in words.iter_mut().enumerate() {
            *word = nibbles(&bits.as_chunks().0[x % 16], 4 * (x / 16))
        }
    }
    let mut encoded = [0; W1_BYTES];
    mldsa::encode::w1_encode(MlDsa65, &w1, &mut encoded);
    Some((planes, encoded))
}
/// Builds the half form's slot oracle (C1) and each signer's w1Encode(w1), in the order of the signers.
///
/// Slot `j` serves `signers[j]`, with the message digest `mu[j]` and the signature `signatures[j]`.
/// Returns the least `j` whose signature Verify_internal refuses, as the error.
pub fn half_planes(
    pin: &Pin,
    signers: &[&Key],
    mu: &[[u8; 64]],
    signatures: &[&Signature],
) -> Result<(SlotOracle, Vec<[u8; W1_BYTES]>), usize> {
    let slot = |j: usize| half_slot(signers[j], &mu[j], signatures[j]).ok_or(j);
    let slots: Vec<_> = (0..signers.len()).into_par_iter().map(slot).collect();
    let slots: Vec<_> = slots.into_iter().collect::<Result<_, _>>()?;
    let mut words = Witness::new(pin.n, planes::LOG_WORDS);
    words.active = signers.len();
    // Row x of the witness holds word x of every slot, one entry a slot.
    let rows = words.data.par_chunks_mut(1 << pin.n).take(HALF_WORDS);
    rows.enumerate().for_each(|(x, row)| {
        for (word, slot) in row.iter_mut().zip(&slots) {
            *word = slot.0[x]
        }
    });
    // The half form's slot is the plane block alone, so the block starts at word 0.
    Ok((SlotOracle { words, block_at: 0 }, slots.into_iter().map(|s| s.1).collect()))
}
