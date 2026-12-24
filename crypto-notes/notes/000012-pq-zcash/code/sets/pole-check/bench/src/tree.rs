// The hash trees of Section 1 with BLAKE3: the label goes in the key, and 16 inputs are hashed at a time.
use blake3::{platform::Platform, IncrementCounter};
type Node = [u8; 32];
fn key(label: u8) -> [u8; 32] {
    let mut k = [0u8; 32];
    k[0] = label;
    k
}
fn one(label: u8, data: &[u8]) -> Node {
    *blake3::keyed_hash(&key(label), data).as_bytes()
}
// keyed hashes of inputs of B bytes, B a multiple of 64; flags: keyed 16, chunk start 1, chunk end 2, root 8
fn many<const B: usize>(label: u8, data: &[u8]) -> Vec<u8> {
    let (n, pl) = (data.len() / B, Platform::detect());
    let mut out = vec![0u8; 32 * n];
    let mut k = [0u32; 8];
    k[0] = label as u32;
    for (i, o) in data.chunks(16 * B).zip(out.chunks_mut(16 * 32)) {
        let mut p: [&[u8; B]; 16] = [i[..B].try_into().unwrap(); 16];
        let m = i.len() / B;
        for j in 0..m {
            p[j] = i[j * B..(j + 1) * B].try_into().unwrap()
        }
        pl.hash_many(&p[..m], &k, 0, IncrementCounter::No, 16, 1, 2 | 8, o);
    }
    out
}
// root of the tree of the given depth over these bottom nodes, with H(2) at unused positions
fn root(mut level: Vec<u8>, depth: u32) -> Node {
    let mut empty = one(2, &[]);
    for _ in 0..depth {
        if level.len() % 64 != 0 {
            level.extend_from_slice(&empty)
        }
        level = many::<64>(1, &level);
        empty = one(1, &[empty, empty].concat());
    }
    level[..32].try_into().unwrap()
}
