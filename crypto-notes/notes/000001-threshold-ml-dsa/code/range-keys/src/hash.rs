//! One more form of the hash G, beside those of Nilas: a stream read as values mod q.
use mldsa::{Q, Xof};
use zeroize::Zeroize;

/// G read as head bytes and then n values mod q. Values come from blocks of 408 bytes: three bytes, cut to 23 bits,
/// kept if below q. Which candidates are skipped shows in time, and is independent of the values kept.
pub fn g_values(label: &[u8], input: &[u8], head: usize, n: usize) -> (Vec<u8>, Vec<u32>) {
    let mut stream = Xof::labelled(label).with(input).finish();
    let mut bytes = vec![0; head];
    stream.squeeze(&mut bytes);
    let mut values = Vec::with_capacity(n);
    let mut block = [0u8; 408];
    while values.len() < n {
        stream.squeeze(&mut block);
        for j in 0..136 {
            let x =
                block[3 * j] as u32 | (block[3 * j + 1] as u32) << 8 | (block[3 * j + 2] as u32 & 0x7f) << 16;
            if ct::open(x < Q) && values.len() < n {
                values.push(x);
            }
        }
    }
    block.zeroize();
    (bytes, values)
}
