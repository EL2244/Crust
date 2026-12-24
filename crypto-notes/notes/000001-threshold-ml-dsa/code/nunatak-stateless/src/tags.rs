//! Tags on responses, one polynomial at a time (specification, sections 4.1, 9.1 and 9.3).
//!
//! A prover P shows a verifier W values of piece W, which P holds and W lacks. The seed k_P, which W holds and P
//! lacks, gives under a label that names W a lasting key chi of 9 rows of 2816 values mod q, and masks K_{p,k} for
//! the 11 polynomials p of a piece (5 of s1, then 6 of s2) and k below 256. Block chi_p is columns 256 p to 256 p +
//! 255 of chi. P stores the key tags U_{p,k} = chi_p (8 X^k s1_W or -16 X^k s2_W, polynomial p alone) + K_{p,k},
//! which the dealer of an imported key makes. A generated key has a set from each of two givers, which can be
//! false or absent, and P uses that of the session's dealer ([crate::keys]). For an item, this dealer gives P
//! a tag chi_p x_p + K on each polynomial x_p of its value, where k_P gives the mask K of that item and p.
//!
//! Every map here is linear. So P's tag on a response x_p + f (c s_W)_p, with f = 8 or -16, is the item's tag
//! plus sum_k c_k U_{p,k}, and tags on several polynomials add up to one. W computes the same sum from chi,
//! the masks and the values it receives. A false value passes with chance q^-9, since P does not know chi.
use crate::oracle::{Key, View};
use crate::params::{COMMIT_LEN, KEY_POLYS, L, NONCE_LEN};
use mldsa::Poly;
pub use nunatak::tags::{Chi, TAG_BYTES, Tag, decode, encode, same};
use nunatak::tags::{combine, plus};
use zeroize::Zeroize;

/// Coefficients of a polynomial, and key tags for each polynomial: one for each power X^k of R_q.
pub const POLY: usize = 256;
/// Key tags or lasting masks for one pair of prover and verifier: 256 for each of the 11 polynomials.
pub const LASTING: usize = KEY_POLYS * POLY;

/// The lasting key chi and the 2816 masks K_{p,k} at place 256 p + k, which seed k_P gives for verifier w under the
/// version of the rules under which the key tags are made.
pub fn lasting(seed_p: &Key, kd: &View, rules: u32, w: usize) -> (Chi, Vec<Tag>) {
    let (values, masks) = crate::oracle::lasting(seed_p, kd, rules, w as u32);
    (Chi::from_values(values), masks)
}

/// The key tags U_{p,k} at place 256 p + k on a piece of 2816 values: for each polynomial p, nunatak's key tags
/// of a piece that is zero outside p, under the masks of p.
pub fn key_tags(chi: &Chi, masks: &[Tag], piece: &[u32]) -> Vec<Tag> {
    let mut tags = Vec::with_capacity(LASTING);
    for p in 0..KEY_POLYS {
        let (mut s1, mut s2) = alone(p, piece, POLY * p);
        let mut part = nunatak::tags::key_tags(chi, &masks[POLY * p..POLY * p + POLY], &s1, &s2);
        tags.extend_from_slice(&part);
        s1.zeroize();
        s2.zeroize();
        part.zeroize();
    }
    tags
}

/// chi_p x for the 256 values x of polynomial p.
pub fn poly_tag(chi: &Chi, poly: usize, x: &[u32]) -> Tag {
    let (mut x1, mut x2) = alone(poly, x, 0);
    let tag = chi.apply(&x1, &x2);
    x1.zeroize();
    x2.zeroize();
    tag
}

/// The prover's tag on the listed polynomials: the sum over i of base[i] + sum_k c_k U_{polys[i],k}. base[i] is the
/// dealer's tag on polynomial polys[i] of the item, key_tags the 2816 key tags for this verifier, and c the public
/// challenge, with coefficients 0, 1 and q - 1. Each listed polynomial is below 11, and base holds one tag for each.
pub fn prove(base: &[Tag], key_tags: &[Tag], c: &Poly, polys: &[usize]) -> Tag {
    let mut sum = [0; nunatak::params::TAG_ROWS];
    for i in 0..polys.len() {
        let p = polys[i];
        let shifted = combine(c, &key_tags[POLY * p..POLY * p + POLY]);
        sum = plus(&sum, &plus(&base[i], &shifted));
    }
    sum
}

/// The verifier's value for the listed polynomials: the sum over i of chi_p v_p + item_masks[i] + sum_k c_k K_{p,k},
/// with p = polys[i]. values holds 256 values below q for each listed polynomial, in order, item_masks one mask for
/// each, and key_masks the 2816 lasting masks. The prover's tag must equal this value.
pub fn expect(
    chi: &Chi,
    item_masks: &[Tag],
    key_masks: &[Tag],
    c: &Poly,
    polys: &[usize],
    values: &[u32],
) -> Tag {
    let mut sum = [0; nunatak::params::TAG_ROWS];
    for i in 0..polys.len() {
        let p = polys[i];
        let (mut x1, mut x2) = alone(p, values, POLY * i);
        let shifted = combine(c, &key_masks[POLY * p..POLY * p + POLY]);
        sum = plus(&sum, &plus(&plus(&chi.apply(&x1, &x2), &item_masks[i]), &shifted));
        x1.zeroize();
        x2.zeroize();
    }
    sum
}

/// Vectors of 1280 and 1536 values, zero but for polynomial p, which holds the 256 values of v from place from.
fn alone(p: usize, v: &[u32], from: usize) -> (Vec<u32>, Vec<u32>) {
    let mut x1 = vec![0; NONCE_LEN];
    let mut x2 = vec![0; COMMIT_LEN];
    if p < L {
        place(&mut x1, POLY * p, v, from);
    } else {
        place(&mut x2, POLY * (p - L), v, from);
    }
    (x1, x2)
}

/// Copies the 256 values of v from place from into out from place at.
fn place(out: &mut [u32], at: usize, v: &[u32], from: usize) {
    for j in 0..POLY {
        out[at + j] = v[from + j];
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::oracle::{RULES, item_mask};
    use crate::params::Q;
    use mldsa::Xof;
    use mldsa::ring::{add, mul, multiply, sub};

    const SEED: Key = [7; 32];
    const KD: View = [9; 64];
    const MU: [u8; 64] = [5; 64];
    const VERIFIER: usize = 2;

    /// n values below q from a test stream.
    fn values(label: &[u8], n: usize) -> Vec<u32> {
        let mut v = vec![0; n];
        nunatak::draw::uniform(
            &mut Xof::labelled(b"nunatak-stateless/test-tags").with(label).finish(),
            &mut v,
        );
        v
    }

    /// What the verifier, the prover and the dealer hold in one test.
    struct Case {
        chi: Chi,
        masks: Vec<Tag>,
        key_tags: Vec<Tag>,
        piece: Vec<u32>,
        item: Vec<u32>,
        c: Poly,
    }

    fn case(label: &[u8]) -> Case {
        let (chi, masks) = lasting(&SEED, &KD, RULES, VERIFIER);
        let piece = values(label, LASTING);
        let key_tags = key_tags(&chi, &masks, &piece);
        let item = values(b"item", LASTING);
        let c = mldsa::sample::sample_in_ball(label, 49);
        Case { chi, masks, key_tags, piece, item, c }
    }

    /// The 256 values of polynomial p of v.
    fn poly_of(v: &[u32], p: usize) -> Poly {
        let mut x = [0; 256];
        x.copy_from_slice(&v[256 * p..256 * p + 256]);
        x
    }

    /// The factor of polynomial p in a response: 8 on s1 and -16 on s2.
    fn factor(p: usize) -> u32 {
        if p < L { 8 } else { Q - 16 }
    }

    /// The dealer's tags on the listed polynomials of the item, and their masks.
    fn dealt(k: &Case, polys: &[usize]) -> (Vec<Tag>, Vec<Tag>) {
        let (mut base, mut masks) = (Vec::new(), Vec::new());
        for &p in polys {
            let mask = item_mask(&SEED, &KD, &MU, b"item 3", p as u32, VERIFIER as u32);
            base.push(plus(&poly_tag(&k.chi, p, &poly_of(&k.item, p)), &mask));
            masks.push(mask);
        }
        (base, masks)
    }

    /// The response x_p + f (c s)_p on each listed polynomial, in order.
    fn response(k: &Case, polys: &[usize]) -> Vec<u32> {
        let mut out = Vec::new();
        for &p in polys {
            let cs = multiply(&k.c, &poly_of(&k.piece, p));
            for j in 0..256 {
                out.push(add(k.item[256 * p + j], mul(factor(p), cs[j])));
            }
        }
        out
    }

    fn verdict(k: &Case, polys: &[usize], values: &[u32]) -> bool {
        let (base, masks) = dealt(k, polys);
        let tag = prove(&base, &k.key_tags, &k.c, polys);
        same(&tag, &expect(&k.chi, &masks, &k.masks, &k.c, polys, values))
    }

    #[test]
    fn a_true_value_passes_and_one_changed_value_fails() {
        let k = case(b"piece");
        let lists: [&[usize]; 7] = [&[0], &[4], &[5], &[10], &[0, 1, 2, 3, 4], &[5, 6, 7, 8, 9, 10], &[9, 2]];
        for polys in lists {
            let good = response(&k, polys);
            assert!(verdict(&k, polys, &good), "{polys:?}");
            for at in [0, 1, 255, good.len() / 2 + 3, good.len() - 1] {
                let mut bad = good.clone();
                bad[at] = add(bad[at], 1);
                assert!(!verdict(&k, polys, &bad), "{polys:?}, place {at}");
                bad[at] = sub(good[at], 1);
                assert!(!verdict(&k, polys, &bad), "{polys:?}, place {at}");
            }
        }
    }

    #[test]
    fn tags_on_two_sets_add_to_the_tag_on_their_union() {
        let k = case(b"piece");
        let (one, two, both): (&[usize], &[usize], &[usize]) = (&[1, 6], &[3, 9, 10], &[1, 6, 3, 9, 10]);
        let (b1, m1) = dealt(&k, one);
        let (b2, m2) = dealt(&k, two);
        let (b12, m12) = dealt(&k, both);
        let sum = plus(&prove(&b1, &k.key_tags, &k.c, one), &prove(&b2, &k.key_tags, &k.c, two));
        assert_eq!(sum, prove(&b12, &k.key_tags, &k.c, both));
        let v1 = response(&k, one);
        let v2 = response(&k, two);
        let mut v12 = v1.clone();
        v12.extend_from_slice(&v2);
        let apart = plus(
            &expect(&k.chi, &m1, &k.masks, &k.c, one, &v1),
            &expect(&k.chi, &m2, &k.masks, &k.c, two, &v2),
        );
        assert_eq!(apart, expect(&k.chi, &m12, &k.masks, &k.c, both, &v12));
        assert!(same(&sum, &apart));
    }

    /// X^k x in R_q, by the definition.
    fn shifted(x: &Poly, k: usize) -> Poly {
        let mut out = [0; 256];
        for j in 0..256 {
            if j + k < 256 {
                out[j + k] = x[j];
            } else {
                out[j + k - 256] = sub(0, x[j]);
            }
        }
        out
    }

    #[test]
    fn key_tags_match_the_definition() {
        // A short vector, as the whole key is, and a uniform one, as a piece is.
        let mut short = values(b"short", LASTING);
        for i in 0..LASTING {
            short[i] = sub(short[i] % 9, 4);
        }
        for piece in [short, values(b"uniform", LASTING)] {
            let (chi, masks) = lasting(&SEED, &KD, RULES, 1);
            let tags = key_tags(&chi, &masks, &piece);
            assert_eq!(tags.len(), LASTING);
            for p in 0..KEY_POLYS {
                let mut x = poly_of(&piece, p);
                for j in 0..256 {
                    x[j] = mul(factor(p), x[j]);
                }
                for k in 0..256 {
                    if p % 5 != 0 && k % 17 != 3 && k != 255 {
                        continue;
                    }
                    let want = plus(&poly_tag(&chi, p, &shifted(&x, k)), &masks[256 * p + k]);
                    assert_eq!(tags[256 * p + k], want, "polynomial {p}, shift {k}");
                }
            }
        }
    }

    #[test]
    fn labels_separate_verifiers_items_and_polynomials() {
        let (chi1, masks1) = lasting(&SEED, &KD, RULES, 1);
        let (chi3, masks3) = lasting(&SEED, &KD, RULES, 3);
        let x = values(b"x", 256);
        assert_ne!(poly_tag(&chi1, 4, &x), poly_tag(&chi3, 4, &x));
        assert_ne!(masks1[0], masks3[0]);
        let m = item_mask(&SEED, &KD, &MU, b"item", 2, 1);
        assert_eq!(m, item_mask(&SEED, &KD, &MU, b"item", 2, 1));
        assert_ne!(m, item_mask(&SEED, &KD, &MU, b"item", 3, 1));
        assert_ne!(m, item_mask(&SEED, &KD, &MU, b"item", 2, 3));
        assert_ne!(m, item_mask(&SEED, &KD, &MU, b"iten", 2, 1));
        assert_ne!(m, item_mask(&SEED, &KD, &[6; 64], b"item", 2, 1));
        assert_ne!(m, item_mask(&SEED, &[8; 64], &MU, b"item", 2, 1));
    }
}
