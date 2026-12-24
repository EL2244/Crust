//! Native tile builder (16 lanes, parallel) and a compact window index.
use base::*; use prover::hash::*; use rayon::prelude::*; use std::arch::x86_64::*; use payment::{tile::*, tree::*};
/// out[j] = h_t of the 12 words at w[stride * j..]
fn many(t: u64, w: &[u64], stride: usize, out: &mut [Dg]) { out.par_chunks_mut(1 << 12).enumerate().for_each(|(c, o)| for (q, o) in o.chunks_mut(16).enumerate() { let j = (c << 12) + 16 * q;
    if o.len() < 16 { for (i, x) in o.iter_mut().enumerate() { *x = hw(t, &w[stride * (j + i)..][..12]); } continue; } assert!(stride * (j + 15) + 12 <= w.len());
    unsafe { let p = w.as_ptr().add(stride * j); let mut a: [V; 16] = std::array::from_fn(|i| _mm512_loadu_si512(p.add(stride * i) as *const _)); let mut m: [V; 16] = std::array::from_fn(|i| _mm512_loadu_si512(p.add(stride * i + 4) as *const _));
        transpose16(&mut a); transpose16(&mut m); let mut r = compress16(&std::array::from_fn(|i| a[i]), &m, _mm512_set1_epi32(t as i32), _mm512_set1_epi32((t >> 32) as i32)); transpose16(&mut r);
        for i in 0..16 { _mm256_storeu_si256(o[i].as_mut_ptr() as *mut _, _mm512_castsi512_si256(r[i])); } } }) }
/// arr = [0, keys..]; same result as Tile::build
pub fn build(depth: usize, mut rec: Rec, mut arr: Vec<Key>) -> Tile { let n = arr.len() - 1; arr.par_sort_unstable(); let nl = n / 2 + 1; arr.resize(2 * nl + 1, KMAX); let (pad, mut tree) = (pads(D_TILE, depth), Tree::new(D_TILE, 0, depth, vec![]));
    let mut cur = vec![Z; nl]; many(app(D_TILE, 0), arr.as_flattened(), 8, &mut cur);
    for l in 0..depth { let k = cur.len(); cur.resize((k + 2) / 3 * 3, pad[l]); let mut nx = vec![Z; cur.len() / 3]; many(app(D_TILE, l as u64 + 1), cur.as_flattened(), 12, &mut nx); cur.truncate(k); tree.lv[l] = std::mem::replace(&mut cur, nx); }
    assert!(cur.len() == 1); rec.root = cur[0]; tree.lv[depth] = cur; Tile { rec, n, arr, tree } }
/// One table per epoch: entries in arrival order (48 B, needed for tiles anyway) and an open-addressed index of 32-bit positions with a secret multiplier.
pub struct Window { pub ent: Vec<[u64; 6]>, ix: Vec<u32>, k: u64 }
impl Window { pub fn new(cap: usize, k: u64) -> Window { Window { ent: Vec::with_capacity(cap), ix: vec![0; cap * 3 / 2], k: k | 1 } }
    fn slot(&self, id: &[u64]) -> Result<usize, usize> { let n = self.ix.len(); let mut i = ((id[0].wrapping_mul(self.k) >> 24) as u128 * n as u128 >> 40) as usize;
        loop { match self.ix[i] { 0 => return Err(i), p if self.ent[p as usize - 1][..4] == id[..4] => return Ok(i), _ => i = if i + 1 == n { 0 } else { i + 1 } } } }
    pub fn has(&self, id: &[u64]) -> bool { self.slot(id).is_ok() }
    pub fn insert(&mut self, e: [u64; 6]) -> bool { let Err(i) = self.slot(&e) else { return false }; self.ent.push(e); self.ix[i] = self.ent.len() as u32; true }
    pub fn bytes(&self) -> usize { 48 * self.ent.capacity() + 4 * self.ix.len() } }
