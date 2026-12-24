//! The key block: the range of kappa, shown once for a pool. It commits to the mask nu and to the bits of kappa, which
//! it holds plainly, and its proof shows that they are bits and give the tie.
use crate::argument::{self, Setup, Sum, Writer};
use crate::blocks::held;
use crate::form::Layout;
use crate::range;
use crate::relation::{Block, Context, Fail, Short, WIPE, back_from_roots, kappa_hat};
use glaze_proof::Fp;
use glaze_proof::hash::{Transcript, sample_fp};
use glaze_proof::pack::Reader;
use glaze_proof::poly::dot;
use zeroize::Zeroizing;

/// The bounds on kappa_0 and on the other coefficients.
pub const BOUNDS: [i64; 2] = [29_524, 364];
/// The first bit, after the four places of nu, and the count of bits.
const FIRST: usize = 4;
const BITS: usize = 16 + 127 * 10;

/// The layout of a key block.
pub fn setup(l: &Layout) -> Setup {
    let mut pairs = Vec::with_capacity(l.key.rows);
    for r in 0..l.key.rows {
        pairs.push((r, r));
    }
    Setup::new(&l.key, pairs)
}

/// Places in all.
fn end(l: &Layout) -> usize {
    l.key.rows * l.key.width
}

/// The first place, the count of bits and the bound of coefficient t.
fn places(t: usize) -> (usize, usize, i64) {
    if t == 0 { (FIRST, 16, BOUNDS[0]) } else { (FIRST + 16 + 10 * (t - 1), 10, BOUNDS[1]) }
}

/// t = nu + Upsilon kappa-hat.
pub fn tie(kappa: &[i32; 128], nu: &[Fp; 4], upsilon: &[[Fp; 128]; 4]) -> [Fp; 4] {
    ct::wiped!(WIPE, {
        let (hat, mut out) = (kappa_hat(kappa), *nu);
        for j in 0..4 {
            out[j] += dot(&upsilon[j], &hat, 128);
        }
        out
    })
}

/// The values at all places, and 0 if kappa lies in its range. The two spare places take the first coins.
fn values(block: &Block, coins: &mut mldsa::keccak::Stream) -> (Zeroizing<Vec<Fp>>, u64) {
    let mut v = Zeroizing::new(vec![Fp::ZERO; end(&block.layout)]);
    v[..FIRST].copy_from_slice(&block.nu);
    let (mut bits, mut left) = (Zeroizing::new([0u8; 16]), 0);
    for t in 0..128 {
        let (at, n, bound) = places(t);
        left |= range::split(block.kappa[t] as i64 + bound, 2 * bound as u64, &mut bits[..n]);
        for i in 0..n {
            v[at + i] = Fp::new(bits[i] as u64);
        }
    }
    for at in FIRST + BITS..v.len() {
        v[at] = sample_fp(coins);
    }
    (v, left)
}

/// The digest of the key block.
pub fn commit(block: &Block) -> Short {
    ct::wiped!(WIPE, {
        let mut coins = argument::coins(&block.context, &block.seed);
        let (v, _) = values(block, &mut coins);
        held!(argument::commit(&setup(&block.layout), &block.context, &v, &mut coins)).0
    })
}

fn opening(
    su: &Setup,
    context: &[u8],
    digest: &Short,
    binding: &[u8; 64],
    upsilon: &[[Fp; 128]; 4],
    tie: &[Fp; 4],
) -> Transcript {
    let mut t = Transcript::new(b"glaze-joined/key-proof");
    t.absorb(b"context", context);
    t.absorb(b"block", &digest[..su.p.digest]);
    t.absorb(b"binding", binding);
    for j in 0..4 {
        t.absorb_fps(b"upsilon", &upsilon[j]);
    }
    t.absorb_fps(b"tie", tie);
    t
}

/// One combination: the bits, in the order of their places, and then the four equations of the tie.
fn sum(su: &Setup, upsilon: &[[Fp; 128]; 4], tie: &[Fp; 4], gamma: &[Fp]) -> Sum {
    let mut out = Sum::new(su);
    for i in 0..BITS {
        out.quad[FIRST + i] = gamma[i];
        out.lin[FIRST + i] = -gamma[i];
    }
    let mut h = vec![Fp::ZERO; 256];
    for j in 0..4 {
        let g = gamma[BITS + j];
        out.lin[j] = g;
        out.target += g * tie[j];
        for i in 0..128 {
            h[i] += g * upsilon[j][i];
        }
    }
    // The coefficient kappa_t stands at X^t, and its negative at X^(256 - t).
    let w = back_from_roots(h);
    for t in 0..128 {
        let weight = if t == 0 { w[0] } else { w[t] - w[256 - t] };
        let (at, n, bound) = places(t);
        for i in 0..n {
            out.lin[at + i] += weight * Fp::new(range::weight(2 * bound as u64, i));
        }
        out.target += weight * Fp::from_i64(bound);
    }
    out
}

fn sums(su: &Setup, upsilon: &[[Fp; 128]; 4], tie: &[Fp; 4], t: &Transcript) -> Vec<Sum> {
    let gamma = argument::combinations(su, t, BITS + 4);
    let mut out = Vec::with_capacity(gamma.len());
    for k in 0..gamma.len() {
        out.push(sum(su, upsilon, tie, &gamma[k]));
    }
    out
}

/// The proof on these values for this tie. The coins stand after the draw of the values.
fn argue(
    block: &Block,
    v: &[Fp],
    coins: &mut mldsa::keccak::Stream,
    binding: &[u8; 64],
    upsilon: &[[Fp; 128]; 4],
    tie: &[Fp; 4],
) -> Result<Vec<u8>, Fail> {
    let (su, context) = (setup(&block.layout), &block.context);
    let cap = held!(argument::commit(&su, context, v, coins).1);
    let mut coins = argument::coins(context, &block.seed);
    values(block, &mut coins);
    let c = argument::reopen(&su, context, v, &mut coins, &cap).ok_or(Fail::Form)?;
    ct::open_slice(c.root());
    ct::open_slice(c.test());
    ct::open_slice(tie);
    let digest = argument::digest(&su.p, context, c.root(), c.test());
    let (t, mut w) =
        (opening(&su, context, &digest, binding, upsilon, tie), Writer::new(block.layout.key_proof()));
    w.bytes(&c.root()[..su.p.digest]);
    w.fps(c.test());
    let offsets = vec![Fp::ZERO; v.len()];
    if !argument::finish(&su, context, &c, &offsets, &sums(&su, upsilon, tie, &t), t, &mut w) {
        return Err(Fail::Tries);
    }
    let mut out = w.finish();
    out.resize(block.layout.key_proof(), 0);
    ct::open_slice(&out);
    Ok(out)
}

/// The proof, at its fixed length. The binding hashes the toss seed, the party and the tie. A seed proves once:
/// two proofs on one seed show kappa.
pub fn prove(block: &Block, binding: &[u8; 64], upsilon: &[[Fp; 128]; 4]) -> Result<Vec<u8>, Fail> {
    ct::wiped!(WIPE, {
        let mut coins = argument::coins(&block.context, &block.seed);
        let (v, left) = values(block, &mut coins);
        if ct::open(left != 0) {
            return Err(Fail::Witness);
        }
        argue(block, &v, &mut coins, binding, upsilon, &tie(&block.kappa, &block.nu, upsilon))
    })
}

/// Whether the proof holds for this digest.
pub fn verify(
    l: &Layout,
    context: &Context,
    digest: &Short,
    binding: &[u8; 64],
    upsilon: &[[Fp; 128]; 4],
    tie: &[Fp; 4],
    proof: &[u8],
) -> bool {
    if proof.len() != l.key_proof() {
        return false;
    }
    let su = setup(l);
    let mut r = Reader::new(proof);
    let root = r.digest(su.p.digest);
    let test = r.fps(su.shape.test_len());
    if argument::digest(&su.p, context, &root, &test) != *digest {
        return false;
    }
    let t = opening(&su, context, digest, binding, upsilon, tie);
    let offsets = vec![Fp::ZERO; end(l)];
    let Some(nodes) =
        argument::check(&su, context, &root, &test, &offsets, &sums(&su, upsilon, tie, &t), t, &mut r)
    else {
        return false;
    };
    let mut padding = 0;
    for _ in 0..(su.p.most_nodes() - nodes) * su.p.digest {
        padding |= r.bits(8);
    }
    padding == 0 && r.end()
}

/// A cheating prover for tests. The feature adds this module and changes no step of an honest call.
#[cfg(feature = "lab")]
pub mod lab {
    use super::*;

    /// The digest and the proof of a block whose values were changed before the commitment, for any tie.
    pub fn changed(
        block: &Block,
        change: &dyn Fn(&mut [Fp]),
        binding: &[u8; 64],
        upsilon: &[[Fp; 128]; 4],
        tie: &[Fp; 4],
    ) -> (Short, Vec<u8>) {
        let mut coins = argument::coins(&block.context, &block.seed);
        let (mut v, _) = values(block, &mut coins);
        change(&mut v);
        let proof = argue(block, &v, &mut coins, binding, upsilon, tie).expect("a proof");
        let mut r = Reader::new(&proof);
        let p = &block.layout.key;
        let (root, test) = (r.digest(p.digest), r.fps(p.tests * p.test_length()));
        (argument::digest(p, &block.context, &root, &test), proof)
    }

    /// A true proof on this block, whose transcript names the given digest.
    pub fn named(block: &Block, digest: &Short, binding: &[u8; 64], upsilon: &[[Fp; 128]; 4]) -> Vec<u8> {
        let (su, context, tie) =
            (setup(&block.layout), &block.context, tie(&block.kappa, &block.nu, upsilon));
        let mut coins = argument::coins(context, &block.seed);
        let (v, _) = values(block, &mut coins);
        let cap = argument::commit(&su, context, &v, &mut coins).1;
        let mut coins = argument::coins(context, &block.seed);
        values(block, &mut coins);
        let c = argument::reopen(&su, context, &v, &mut coins, &cap).expect("a cap");
        let (t, mut w) = (opening(&su, context, digest, binding, upsilon, &tie), Writer::new(0));
        w.bytes(&c.root()[..su.p.digest]);
        w.fps(c.test());
        let sums = sums(&su, upsilon, &tie, &t);
        assert!(argument::finish(&su, context, &c, &vec![Fp::ZERO; v.len()], &sums, t, &mut w));
        let mut out = w.finish();
        out.resize(block.layout.key_proof(), 0);
        out
    }
}
