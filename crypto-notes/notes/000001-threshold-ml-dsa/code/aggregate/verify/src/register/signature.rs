//! The length of a signature, and the part of a stream that the circuit reads (moraine-two-layer.md,
//! section 4).
pub(crate) const SIG_BYTES: usize = 3309;
const ONE_BLOCK_M_PRIME: usize = 71;

/// The bytes of the stream of SampleInBall that the circuit reads, by the length of the message.
pub const fn stream_cap(m_prime_len: usize) -> usize {
    if m_prime_len <= ONE_BLOCK_M_PRIME { 264 } else { 136 }
}
