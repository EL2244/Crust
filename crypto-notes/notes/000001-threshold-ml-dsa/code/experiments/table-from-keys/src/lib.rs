//! The streams from which a table of ring pairs is cut (unregistered-keys.md, section 2), eight at once.
use aggregate_hash::frame::ANY_PAIR_START;
use aggregate_hash::stream_block;
use circuits::outer::sha_lanes::Eight;
use circuits::outer::simd::K8;

/// The bytes that one position reads.
pub const BYTES: usize = 51_600;
/// The words of the blocks that hold them.
pub const WORDS: usize = 8 * BYTES.div_ceil(64);

/// Writes the streams of eight positions under a salt. Word i of position first + l is lane l of row i.
pub fn eight_streams(salt: &[u64; 7], first: u64, out: &mut [[u64; 8]; WORDS]) {
    let mut body = [K8::from_array(core::array::from_fn(|l| first + l as u64)); 8];
    for i in 0..7 {
        body[i] = K8::splat(salt[i])
    }
    for (j, block) in out.as_chunks_mut::<8>().0.iter_mut().enumerate() {
        *block = stream_block(&Eight, &ANY_PAIR_START, j as u32, &body).map(K8::to_array)
    }
}
