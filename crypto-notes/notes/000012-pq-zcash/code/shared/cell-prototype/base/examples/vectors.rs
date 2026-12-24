//! Test vectors of the keyed hash, the PRF and the 96-byte XOF.
use base::*;
fn main() { let k = blake3::derive_key("pq shielded testkd", b""); for n in [0u64, 1, 4, 8, 9, 12, 13, 16, 20, 40, 64, 128, 129, 136, 137, 169, 184, 256, 257, 385, 512, 700, 1024, 1025] { let w: Vec<u64> = (0..n).map(|i| (i + 1).wrapping_mul(0x9e3779b97f4a7c15)).collect(); println!("{n} {:?}", words(blake3::keyed_hash(&k, &bytes(&w)).as_bytes())); }
  for j in 0..4u8 { let mut o = vec![0; if j == 3 { 96 } else { 32 }]; blake3::Hasher::new_keyed(&k).update(&k).update(&[j]).finalize_xof().fill(&mut o); println!("j{j} {:?}", words(&o)); } }
