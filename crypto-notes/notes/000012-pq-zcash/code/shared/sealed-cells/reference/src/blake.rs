//! BLAKE3 from its specification: keyed_hash and derive_key on any length, with extendable output.
pub type Digest = [u64; 4];
pub const IV: [u32; 8] = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19];
pub const PERMUTATION: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
/// The state words of the eight uses of G in a round.
pub const G_WORDS: [[usize; 4]; 8] =
    [[0, 4, 8, 12], [1, 5, 9, 13], [2, 6, 10, 14], [3, 7, 11, 15], [0, 5, 10, 15], [1, 6, 11, 12], [2, 7, 8, 13], [3, 4, 9, 14]];
const START: u32 = 1;
const END: u32 = 2;
const PARENT: u32 = 4;
const ROOT: u32 = 8;
const KEYED: u32 = 16;
const CONTEXT: u32 = 32;
const MATERIAL: u32 = 64;

pub fn compress(cv: &[u32; 8], block: &[u32; 16], counter: u64, len: u32, flags: u32) -> [u32; 16] {
    let mut v = [0u32; 16];
    v[..8].copy_from_slice(cv);
    v[8..12].copy_from_slice(&IV[..4]);
    v[12..].copy_from_slice(&[counter as u32, (counter >> 32) as u32, len, flags]);
    let mut m = *block;
    for _ in 0..7 {
        for (g, [a, b, c, d]) in G_WORDS.into_iter().enumerate() {
            for (x, r1, r2) in [(m[2 * g], 16, 12), (m[2 * g + 1], 8, 7)] {
                v[a] = v[a].wrapping_add(v[b]).wrapping_add(x);
                v[d] = (v[d] ^ v[a]).rotate_right(r1);
                v[c] = v[c].wrapping_add(v[d]);
                v[b] = (v[b] ^ v[c]).rotate_right(r2);
            }
        }
        m = PERMUTATION.map(|i| m[i]);
    }
    std::array::from_fn(|i| if i < 8 { v[i] ^ v[i + 8] } else { v[i] ^ cv[i - 8] })
}

/// The last compression of a hash, from which any output block follows.
#[derive(Clone, Default)]
pub struct Output { cv: [u32; 8], block: [u32; 16], counter: u64, len: u32, flags: u32 }
impl Output {
    fn chaining(&self) -> [u32; 8] { compress(&self.cv, &self.block, self.counter, self.len, self.flags)[..8].try_into().unwrap() }
    /// Output block n, as eight words.
    pub fn block(&self, n: u64) -> [u64; 8] {
        let o = compress(&self.cv, &self.block, n, self.len, self.flags | ROOT);
        std::array::from_fn(|i| o[2 * i] as u64 | (o[2 * i + 1] as u64) << 32)
    }
    pub fn digest(&self) -> Digest { self.block(0)[..4].try_into().unwrap() }
}
fn halves<const N: usize>(b: &[u8]) -> [u32; N] {
    std::array::from_fn(|i| u32::from_le_bytes(std::array::from_fn(|j| *b.get(4 * i + j).unwrap_or(&0))))
}
fn subtree(key: &[u32; 8], flags: u32, data: &[u8], first_chunk: u64) -> Output {
    if data.len() <= 1024 {
        let n = data.len().max(1).div_ceil(64);
        let mut cv = *key;
        for i in 0.. {
            let b = &data[64 * i..data.len().min(64 * i + 64)];
            let f = flags | if i == 0 { START } else { 0 } | if i + 1 == n { END } else { 0 };
            let o = Output { cv, block: halves(b), counter: first_chunk, len: b.len() as u32, flags: f };
            if i + 1 == n { return o; }
            cv = o.chaining();
        }
    }
    let left = data.len().div_ceil(1024).next_power_of_two() / 2;
    let (l, r) = data.split_at(1024 * left);
    let (l, r) = (subtree(key, flags, l, first_chunk).chaining(), subtree(key, flags, r, first_chunk + left as u64).chaining());
    Output { cv: *key, block: std::array::from_fn(|i| if i < 8 { l[i] } else { r[i - 8] }), counter: 0, len: 64, flags: flags | PARENT }
}
pub fn bytes(w: &[u64]) -> Vec<u8> { w.iter().flat_map(|x| x.to_le_bytes()).collect() }
pub fn keyed(key: &Digest, words: &[u64]) -> Output { subtree(&halves(&bytes(key)), KEYED, &bytes(words), 0) }
pub fn derive_key(context: &str, material: &[u64]) -> Output {
    let k = subtree(&IV, CONTEXT, context.as_bytes(), 0).digest();
    subtree(&halves(&bytes(&k)), MATERIAL, &bytes(material), 0)
}

#[test]
fn matches_the_blake3_crate() {
    for n in [0usize, 1, 7, 8, 9, 127, 128, 129, 256, 257, 385, 1000, 2600] {
        let (k, w): (Digest, Vec<u64>) = ([1, 2, 3, n as u64], (0..n as u64).map(|i| i * i + 7).collect());
        let mut o = [0u8; 192];
        blake3::Hasher::new_keyed(bytes(&k)[..].try_into().unwrap()).update(&bytes(&w)).finalize_xof().fill(&mut o);
        assert_eq!(o.to_vec(), bytes(&[0, 1, 2].map(|i| keyed(&k, &w).block(i)).concat()));
        blake3::Hasher::new_derive_key("a context").update(&bytes(&w)).finalize_xof().fill(&mut o);
        assert_eq!(o[..64].to_vec(), bytes(&derive_key("a context", &w).block(0)));
    }
}
