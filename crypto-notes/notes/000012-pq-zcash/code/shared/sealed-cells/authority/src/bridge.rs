//! The wallet's and the validator's side of the bridge (K.3). G is BLAKE2b, and the pad is one call of TurboSHAKE256.
use prover::field::F;
use values::*;

fn elems(w: &[u64]) -> Vec<F> {
    w.chunks(3).map(|c| F([c[0], c[1], c[2]])).collect()
}
fn flat<const N: usize>(e: &[F]) -> [u64; N] {
    e.iter().flat_map(|x| x.0).collect::<Vec<_>>().try_into().unwrap()
}
fn omega(rk: &Dg) -> Vec<F> {
    elems(&words(&Suite::Standard.gn("om", &[&bytes(rk)], 200))[4..])
}

/// h_br(seed, 0, 0, 0; 0): the last word of the block holds the tag 10 and the padding.
pub fn pad(seed: &Dg) -> [u64; 15] {
    let mut state = [0; 25];
    state[..4].copy_from_slice(seed);
    state[16] = 10 << 51 | 0x9f << 56;
    tiny_keccak::keccakp(&mut state);
    state[..15].try_into().unwrap()
}

pub fn commitment(su: Suite, pol: &[Dg; 2], pad: &[u64; 15], s: &Mask) -> Dg {
    su.com("rk", &kh("rk", &[&pol.concat()[..], pad].concat()), s)
}

/// y = pad + (Hankel matrix of omega) z
pub fn masked(rk: &Dg, pol: &[Dg; 2], pad: &[u64; 15]) -> [u64; 15] {
    let (om, z, pad) = (omega(rk), elems(&[&pol.concat()[..], &[0]].concat()), elems(pad));
    flat(&(0..5).map(|l| (0..3).fold(pad[l], |s, w| s + om[l + w] * z[w])).collect::<Vec<_>>())
}

/// (nu, gamma_0, gamma_1, gamma_2, y-bar), which validators compute
pub fn public(rk: &Dg, y: &[u64; 15]) -> [u64; 15] {
    let nu = elems(&words(&Suite::Standard.gn("nu", &[&bytes(rk), &bytes(y)], 24)))[0];
    let horner = |v: &[F]| v.iter().rev().fold(F::ZERO, |s, x| s * nu + *x);
    let om = omega(rk);
    flat(&[nu, horner(&om[..5]), horner(&om[1..6]), horner(&om[2..]), horner(&elems(y))])
}
