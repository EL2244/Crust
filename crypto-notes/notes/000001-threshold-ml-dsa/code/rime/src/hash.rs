//! The hash functions that the proof treats as random oracles, each a function from bytes to bytes: SHAKE256,
//! SHAKE128 and the keyed function F.
use crate::Digest;
use crate::Key;
use crate::wipe::Wiped;
use gauss::Block;
use mldsa::Xof;

/// SHAKE256 of the input, read to the length of out.
#[inline(never)]
pub(crate) fn shake256(input: &[u8], out: &mut [u8]) {
    Xof::shake256().with(input).finish().squeeze(out);
}

/// SHAKE128 of the input, read to the length of out.
pub(crate) fn shake128(input: &[u8], out: &mut [u8]) {
    Xof::shake128().with(input).finish().squeeze(out);
}

/// F(key, purpose, first + m, label) for m below count: KMACXOF256 (SP 800-185) under the key, on the purpose, the
/// counter in four bytes and the label, with the customization string "rime", read to one block. The state after the
/// key's block is kept, so that each call takes one permutation.
#[inline(never)]
pub(crate) fn f(key: &Key, purpose: u8, first: u32, count: usize, label: &Digest) -> Wiped<Vec<Block>> {
    let mut out = Wiped::new(vec![[0; 136]; count]);
    let keyed = Xof::kmac256(key, b"rime");
    let mut input = [purpose; 69];
    input[5..].copy_from_slice(label);
    for m in 0..count {
        input[1..5].copy_from_slice(&(first + m as u32).to_le_bytes());
        keyed.clone().with(&input).finish_kmac_xof().squeeze(&mut out.0[m]);
    }
    #[cfg(test)]
    crate::wipe::noted::bytes(out.0.as_flattened());
    out
}
