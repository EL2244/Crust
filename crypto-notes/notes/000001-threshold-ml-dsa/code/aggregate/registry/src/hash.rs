//! The hash that the circuits evaluate: Keccak-p with 12 rounds, which takes 16 words a call.
use mldsa::keccak::keccak_p;

/// The words that a list adds to each starting state. The caller clears the five low bits of word 5.
pub type Salt = [u64; 7];
/// An output of the hash.
pub type Digest = [u64; 7];

fn absorb(state: &mut [u64; 25], words: &[u64], from: usize) {
    for i in 0..16 {
        state[i] = if from + i < words.len() { words[from + i] } else { 0 };
    }
    state[16] = 0;
    keccak_p(state, 12);
}

/// The digest of fewer than 2^24 words, for a tag below 2^16 and a domain below 2^24. The call tests none of these
/// bounds and does not clear the salt: past them, two uses can share a starting state.
pub fn hash(words: &[u64], domain: u64, tag: u64, salt: &Salt) -> Digest {
    let mut state = [0; 25];
    for i in 0..6 {
        state[17 + i] = salt[i];
    }
    state[23] = tag + (domain << 16) + ((words.len() as u64) << 40);
    state[24] = salt[6];
    absorb(&mut state, words, 0);
    let mut from = 16;
    while from < words.len() {
        absorb(&mut state, words, from);
        from += 16;
    }
    [state[0], state[1], state[2], state[3], state[4], state[5], state[6]]
}
