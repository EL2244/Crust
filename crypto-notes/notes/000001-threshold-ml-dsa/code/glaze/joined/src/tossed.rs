//! The strings of the tossed form (specs/glaze-tossed.md): what the two tosses read and give.
use crate::form::TOSSED_BLOCK as P;
use crate::relation::Short;
use crate::wire::{self, Digest};
use glaze::draw::Draw;
use glaze_proof::Fp;
use glaze_proof::hash::sample_rows;
use mldsa::keccak::Xof;
use zeroize::Zeroizing;

/// Bytes of a root, a half, a node and a string m.
pub const SHORT: usize = P.digest;
/// Bytes of an early secret and of a call secret.
pub const SECRET: usize = 32;
/// Bytes of a reply to Call: the call secret and the half.
pub const OPENING: usize = SECRET + SHORT;
/// The positions of one proof, rising.
pub type Positions = [usize; P.positions];
/// Words among which the positions are sought.
const WORDS: usize = 64;

fn short(label: &[u8], context: &[u8], parts: [&[u8]; 2]) -> Short {
    let (mut x, mut out) = (Xof::labelled(label), [0u8; 64]);
    x.absorb_string(context);
    x.absorb(parts[0]);
    x.absorb(parts[1]);
    x.finish().squeeze(&mut out[..SHORT]);
    out
}

/// The commitment to an early secret.
pub fn early_commit(sid: &Digest, party: usize, secret: &[u8]) -> Digest {
    wire::digest("glaze-tossed/early-commit", &[sid, &(party as u16).to_le_bytes(), secret])
}

/// The early seed, from the digest of the session after Roots and all early secrets.
pub fn early(group: &Digest, name: &[u8], digest: &Digest, secrets: &[u8]) -> Digest {
    wire::digest("glaze-tossed/early", &[group, name, digest, secrets])
}

/// The coefficients of the degree test of one block.
pub fn coefficients(early: &Digest, context: &[u8]) -> Vec<Vec<Fp>> {
    let mut x = Xof::labelled(b"glaze-tossed/coefficients");
    x.absorb_string(early);
    x.absorb_string(context);
    sample_rows(&mut x.finish(), P.tests, P.layers * P.layer())
}

/// The call secret of a block.
pub fn call_secret(context: &[u8], seed: &[u8; 32]) -> Zeroizing<[u8; 32]> {
    let mut x = Xof::labelled(b"glaze-tossed/call-secret");
    x.absorb_string(context);
    x.absorb_string(seed);
    Zeroizing::new(x.digest32())
}

/// The half of a node that holds the digest of the block and the root of its leaves.
pub fn half(context: &[u8], block: &Short, leaves: &Short) -> Short {
    short(b"glaze-tossed/half", context, [&block[..SHORT], &leaves[..SHORT]])
}

/// The node of a block, from its half and its call secret.
pub fn node(context: &[u8], half: &[u8], secret: &[u8]) -> Short {
    let commitment = short(b"glaze-tossed/call-commit", context, [secret, &[]]);
    short(b"glaze-tossed/node", context, [half, &commitment[..SHORT]])
}

/// The view of a call.
pub fn view(content: &Digest, k: usize, scores: &[Fp], links: &[u8], strings: &[u8]) -> Digest {
    let (number, scores) = ((k as u16).to_le_bytes(), wire::put_fps(scores));
    wire::digest("glaze-tossed/view", &[content, &number, &scores, links, strings])
}

/// The first distinct words of 13 bits, one for each position, rising, if 64 words hold as many.
fn distinct(bytes: &[u8]) -> Option<Positions> {
    let (words, mut out) = (wire::unpack_bits(bytes, P.log_leaves, WORDS)?, Vec::with_capacity(P.positions));
    for i in 0..WORDS {
        if out.len() < P.positions && !out.contains(&(words[i] as usize)) {
            out.push(words[i] as usize);
        }
    }
    out.sort_unstable();
    out.try_into().ok()
}

/// The positions of a member, from the view and all call secrets.
pub fn positions(
    sid: &Digest,
    block: usize,
    view: &Digest,
    secrets: &[u8],
    party: usize,
) -> Option<Positions> {
    let (block, party) = ((block as u32).to_le_bytes(), (party as u16).to_le_bytes());
    let mut bytes = [0u8; WORDS * P.log_leaves as usize / 8];
    Draw::new("glaze-tossed/positions", &[sid, &block, view, secrets, &party]).fill(&mut bytes);
    distinct(&bytes)
}

/// The label of the masks on a response.
pub fn label(view: &Digest) -> Digest {
    wire::digest("glaze-tossed/label", &[view])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn positions_are_the_first_distinct_words() {
        let pack = |f: &dyn Fn(u32) -> u32| {
            let mut out = Vec::new();
            wire::pack_bits(&(0..64).map(f).collect::<Vec<_>>(), 13, &mut out);
            distinct(&out)
        };
        assert_eq!(pack(&|i| 8191 - i / 2), Some(core::array::from_fn(|i| 8182 + i)));
        assert_eq!(pack(&|i| i / 7), Some(core::array::from_fn(|i| i)));
        assert_eq!(pack(&|i| i % 9), None);
    }

    #[test]
    fn each_value_reads_all_its_names() {
        let (a, b) = ([1u8; 64], [2u8; 64]);
        let at = |s, n, v, r: &[u8], j| positions(s, n, v, r, j).unwrap();
        let all = [at(&b, 0, &a, &a, 0), at(&a, 1, &a, &a, 0), at(&a, 0, &b, &a, 0), at(&a, 0, &a, &b, 0)];
        assert!(all.iter().chain([&at(&a, 0, &a, &a, 1)]).all(|x| *x != at(&a, 0, &a, &a, 0)));
        let g = coefficients(&a, &a);
        assert!(g.len() == 9 && g[8].len() == 80 && g != coefficients(&b, &a) && g != coefficients(&a, &b));
        let n = node(&a, &a[..48], &a[..32]);
        assert!(n != node(&b, &a[..48], &a[..32]) && n != node(&a, &b[..48], &a[..32]));
        assert!(n != node(&a, &a[..48], &b[..32]) && half(&a, &a, &b) != half(&a, &b, &a));
        assert!(half(&a, &a, &a) != half(&b, &a, &a) && half(&a, &a, &a) != half(&a, &a, &b));
        let v = view(&a, 0, &[Fp::ONE], &a, &a);
        let others = [view(&b, 0, &[Fp::ONE], &a, &a), view(&a, 1, &[Fp::ONE], &a, &a)];
        let more = [view(&a, 0, &[Fp::ZERO], &a, &a), view(&a, 0, &[Fp::ONE], &b, &a)];
        assert!(others.iter().chain(&more).all(|x| *x != v) && v != view(&a, 0, &[Fp::ONE], &a, &b));
        let e = early(&a, &a, &a, &a);
        let others =
            [early(&b, &a, &a, &a), early(&a, &b, &a, &a), early(&a, &a, &b, &a), early(&a, &a, &a, &b)];
        assert!(others.iter().all(|x| *x != e) && label(&a) != label(&b));
        let c = early_commit(&a, 0, &a);
        assert!(c != early_commit(&b, 0, &a) && c != early_commit(&a, 1, &a) && c != early_commit(&a, 0, &b));
        assert!(call_secret(&a, &[1; 32]) != call_secret(&b, &[1; 32]));
        assert!(call_secret(&a, &[1; 32]) != call_secret(&a, &[2; 32]));
    }
}
