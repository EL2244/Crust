//! The commitment of shared/blake3-proof, encoded by the byte kernels of c/wide.c.
#[allow(dead_code)] #[path = "../../../../shared/blake3-proof/prover/src/pcs.rs"] mod base; pub use base::{columns, digits, omega_fast, open_columns, tensor, tree, weights, Commit, Fmt};
use crate::field::*; use crate::hash::*; use rayon::prelude::*;
/// msg: the first positions, of f.w words each (plus 8 words of slack), out of 2^m. Domain: t strata of 2^d points.
pub fn commit(msg: &[u64], f: Fmt, m: usize, d: usize, t: usize) -> Commit {
    assert!(d >= 4 && m >= 3 && t << d <= 1 << 24); let nz = (msg.len() - 8).min(f.w << m); let u = m.max(d); let lim = (t as u64) << d; let units = (lim as usize + (1 << u) - 1) >> u;
    let tw = crate::wide::tower(msg); let keep = m >= d + 3; // high-rate codewords are kept for opening, low-rate ones are re-evaluated
    let (tr, kept): (Vec<_>, Vec<_>) = (0..units).into_par_iter().map_init(|| zeroed::<u64>((f.w << m.max(4)) + 16), |buf, un| unsafe {
        let x0 = (un as u64) << u; let n = ((lim - x0) as usize).min(1 << u); let mut l0: Vec<Dg> = zeroed(n); let ch = m.max(4);
        for c in (0..n).step_by(1 << ch) { for s in (0..1 << ch).step_by(1 << m) { crate::wide::ntt(buf.as_mut_ptr().add(s * f.w) as _, tw.as_ptr() as _, f.w, m, x0 + (c + s) as u64, lim, nz) }
            let e = n.min(c + (1 << ch)); let p = buf.as_ptr() as usize; l0[c..e].par_chunks_mut(4096).enumerate().for_each(|(i, o)| base::leaves((p as *const u64).add(4096 * i * f.w), f, &[], &[0; 4], &[], x0 + (c + 4096 * i) as u64, o)); }
        (if n == 1 << d { vec![tree(l0, f, d, x0 >> d)] } else { l0.par_chunks(1 << d).enumerate().map(|(i, c)| tree(c.to_vec(), f, d, (x0 >> d) + i as u64)).collect::<Vec<_>>() },
         if keep { let l = buf.len(); std::mem::replace(buf, zeroed(l)) } else { vec![] })
    }).unzip(); finish(tr.into_iter().flatten().collect(), f, d, kept) }
/// chain the roots of the strata, two to a call
pub fn finish(tr: Vec<Vec<Vec<Dg>>>, f: Fmt, d: usize, kept: Vec<Vec<u64>>) -> Commit { let r: Vec<Dg> = tr.iter().map(|x| x.last().unwrap()[0]).collect();
    let mut root = r[0]; for (i, c) in r[1..].chunks(2).enumerate() { root = h3(f.tw(T_ROOT, 0, i as u64), &root, &c[0], c.get(1).unwrap_or(&[0; 4])); }
    Commit { root, tr, d, bin: f.bin, kept } }
