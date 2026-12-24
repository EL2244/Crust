//! Reads the integers of the ring parts from the plane block, eight slots at a time.
//! Each segment's coefficient is the weighted sum of its planes' bits, as moraine-flat.md, section 4 lays out.
use super::lanes::lanes;
use aggregate_simd::isa::*;
use engine::boolean::arr::from_fn;
use engine::lattice::fq as vq;
use engine::lattice::fq::V;
use flat_verify::planes::Part;

/// What the four planes of one block add to one segment, for each value of a coefficient's four bits.
struct Lookup {
    /// The block of four planes, that is, the plane's index divided by 4.
    block: usize,
    /// The segment that these planes feed.
    segment: usize,
    /// The sum of weights for each four-bit value: values 0 to 7 in the first vector, 8 to 15 in the second.
    values: [V; 2],
}
/// The planes of the ring parts, grouped by block and segment.
pub struct Map(Vec<Lookup>);
impl Map {
    /// Builds one lookup for each pair of block and segment that the parts name.
    pub fn new(parts: &[Part]) -> Self {
        let mut pairs: Vec<_> = parts.iter().map(|p| (p.plane / 4, p.segment)).collect();
        pairs.sort_unstable();
        pairs.dedup();
        let lookup = |(block, segment)| {
            let value = |bits: usize| {
                let counts = |p: &&Part| {
                    (p.plane / 4, p.segment) == (block, segment) && bits >> (p.plane % 4) & 1 == 1
                };
                parts.iter().filter(counts).map(|p| p.weight as u64).sum()
            };
            let values = [0, 8].map(|at| lanes(from_fn(|i| value(at + i))));
            Lookup { block, segment, values }
        };
        Self(pairs.into_iter().map(lookup).collect())
    }
    /// Sums the segments of slots `8 group` to `8 group + 7`, one slot a lane, into `out`.
    ///
    /// The block holds the plane block's words, word-major, with `2^n` slots for each word.
    /// Coefficient `u` of segment `m` goes to `out[at(m, u)]`.
    pub fn read(
        &self,
        block: &[u64],
        n: usize,
        group: usize,
        out: &mut [V],
        at: impl Fn(usize, usize) -> usize,
    ) {
        out.fill(vq::vz());
        let eights = block.as_chunks::<8>().0;
        for l in &self.0 {
            // Word 16 b + v of the plane block holds the nibbles of coefficients 16 v to 16 v + 15.
            for v in 0..16 {
                let mut word = lanes(eights[((16 * l.block + v) << (n - 3)) + group]);
                for i in 0..16 {
                    let x = &mut out[at(l.segment, 16 * v + i)];
                    // The low four bits of each lane pick one of the 16 sums; bit 3 picks the second vector.
                    *x = vq::vadd(*x, _mm512_permutex2var_epi64(l.values[0], word, l.values[1]));
                    word = _mm512_srli_epi64::<4>(word)
                }
            }
        }
    }
}
