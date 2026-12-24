//! Each nonce and each tree of a proof is tested, and the pins use one case of the general forms.
use crate::api::{Message, Need, Refusal};
use crate::header::{Header, Version};
use crate::oracle::Chain;
use crate::oracle::tests::planting;
use crate::outer::keccak_layers::Sizes;
use crate::outer::params::{Params, nonce_width, pow_grind};
use crate::outer::rounds::Rounds;
use crate::pins::{ANY_KEYS, RING, TREE_OUTER, TWO_LAYER};
use crate::{Check, Error};
use alloc::vec::Vec;

fn params(p: &crate::pins::SystemPin) -> Vec<Params> {
    let pre = crate::words(p.pin.prefix()).unwrap();
    let stack = crate::layout::Stack { mu_max: pre[3] as usize, m_max: pre[4] as usize, lty: 4 };
    let kinds = crate::systems::key::place_prefix(&pre, p.pin.label).unwrap().kinds;
    kinds.iter().map(|&(from, to)| Params::from_words(&pre[from..to], stack).unwrap()).collect()
}

/// An aggregate under a system byte, the place of its proof, and its check.
fn vector(byte: u8, keys: &str, name: &str) -> (Vec<u8>, usize, impl Fn(&[u8]) -> Option<Refusal>) {
    let file = |kind, name: &str| aggregate_vectors::file("two-layer", kind, name);
    let id = crate::api::Id::trusted(&file("id", keys)).unwrap();
    let h = Header::open(Version::Module, &file("header", keys), &id).unwrap();
    let (m, s) =
        (Message::new(b"cases", &[0x5e; 32]).unwrap(), crate::systems::load(Version::Module, &[byte]));
    let carried = crate::table::accumulator::words(crate::table::accumulator::columns(h.ln()));
    let start = crate::forms::two_layer::head(&h, byte) + 8 * carried;
    let check = move |b: &[u8]| crate::api::two_layer::verify(&s, &h, &m, b, Need::MoreThan(0, 1)).err();
    (file("aggregate", name), start, check)
}

/// A changed nonce must stop the check at its own place. Words are read between any two nonces, so the
/// shortest cut of the proof that still fails at Grinding differs from nonce to nonce.
#[test]
fn each_nonce_is_tested_where_it_is_read() {
    let (good, start, check) = vector(16, "256", "16");
    assert_eq!(check(&good), None);
    let k = &params(&TWO_LAYER[0])[0];
    let (s, last) = (Sizes::of(&k.lay).unwrap(), k.levels.last().unwrap().n);
    let front = (12 + s.lu + s.lf) + 5 * (10 + s.v) + (6 + s.lf);
    let nonces = front + 2 + k.lay.m() + k.levels.iter().map(|l| 2 * l.k).sum::<usize>() + last;
    let (words, narrowest) = ((good.len() - start) / 8, nonce_width(pow_grind(1)) as usize);
    let (mut stops, mut low) = (Vec::new(), 0);
    for bit in (0..k.nonce_bits).step_by(narrowest).chain([k.nonce_bits - 1]) {
        let mut b = good.clone();
        b[start + bit / 8] ^= 1 << (bit % 8);
        let grinds = |n: usize| {
            check(&b[..start + 8 * n.min(words)]) == Some(Refusal::Proof(Error::Check(Check::Grinding)))
        };
        let (mut step, mut high) = (1, low);
        while !grinds(high) {
            assert!(high < words, "bit {bit}");
            (low, high, step) = (high + 1, high + step, 2 * step)
        }
        while low < high {
            let middle = (low + high) / 2;
            if grinds(middle) { high = middle } else { low = middle + 1 }
        }
        stops.push(low)
    }
    stops.dedup();
    assert_eq!(stops.len(), nonces)
}

/// Draws that come with negligible chance are put into an honest run at each place in turn. Each fold refuses
/// the challenge 1, and each draw of five points refuses two equal ones.
#[test]
fn unlucky_draws_are_refused_at_each_place() {
    let (good, _, check) = vector(16, "256", "16");
    let (verdict, draws) = planting(0, &[], || check(&good));
    assert_eq!(verdict, None);
    let found = |words: &[u64], what: Check| {
        let refused = Some(Refusal::Proof(Error::Check(what)));
        (0..draws).filter(|&at| planting(at, words, || check(&good)).0 == refused).count()
    };
    let folds: usize = params(&TWO_LAYER[0])[0].levels.iter().map(|l| l.k).sum();
    assert_eq!(found(&[1, 0], Check::FoldOne), folds);
    assert_eq!(found(&[7, 7, 1, 2, 7, 7], Check::EqualPoints), 4 * folds)
}

/// Rows and siblings are not absorbed, so the trees alone bind them.
#[test]
fn each_level_is_bound_by_its_tree() {
    let (good, start, check) = vector(22, "253", "four");
    assert_eq!(check(&good), None);
    assert!(params(TWO_LAYER.iter().find(|p| p.class == 22).unwrap())[0].levels.len() > 2);
    for at in (start..good.len()).step_by(8 * 61 + 3) {
        let mut b = good.clone();
        b[at] ^= 4;
        assert!(check(&b).is_some(), "byte {at}")
    }
}

#[test]
fn a_climb_reads_each_word() {
    let chain = Chain::keyed(&[7; 8], 3);
    let rows: Vec<u64> = (0..24).collect();
    let mut tree = alloc::vec![chain.placed((16, 0), 3, &[0, 1, 2, 3, 4, 5, 6, 7], &rows)];
    for height in 1..4 {
        let at: Vec<u64> = (0..8 >> height).collect();
        tree.push(chain.placed((16, height), 8, &at, tree[tree.len() - 1].as_flattened()))
    }
    let (root, opened) = (tree[3][0], [&rows[6..12], &rows[18..21]].concat());
    let siblings = [tree[0][7], tree[1][0], tree[1][2]].as_flattened().to_vec();
    let climb = |level, opened: &[u64], siblings: &[u64], root| {
        let mut tr = Rounds::keyed(&[7; 8], 3, 0, siblings)?;
        tr.climb((level, 3), &[2, 3, 6], (opened, 3), &root)?;
        tr.finish()
    };
    let refused = Err(Error::Check(Check::Merkle));
    let changed = |w: &[u64], i: usize| {
        let mut w = w.to_vec();
        w[i] ^= 1 << 63;
        w
    };
    assert_eq!(climb(1, &opened, &siblings, root), Ok(()));
    assert_eq!(climb(2, &opened, &siblings, root), refused);
    for i in 0..12 {
        assert_eq!(climb(1, &opened, &changed(&siblings, i), root), refused);
        assert_eq!(climb(1, &changed(&opened, i % 9), &siblings, root), refused);
        assert_eq!(climb(1, &opened, &siblings, changed(&root, i % 4).try_into().unwrap()), refused)
    }
}

#[test]
fn grinding_values_follow_the_degree() {
    assert_eq!([1, 2, 3, 4, 5, 32, 33].map(pow_grind), [14, 15, 16, 16, 17, 19, 20]);
    assert_eq!([14, 56, 64 + 14, 448 + 14].map(nonce_width), [19, 61, 20, 20])
}

/// The specification has one parameter set for each system, no bank of a second kind, and a zero word after
/// the identifier.
#[test]
fn the_pins_use_one_case() {
    for p in TWO_LAYER.iter().chain(&RING).chain(&TREE_OUTER).chain(&ANY_KEYS) {
        let all = params(p);
        assert_eq!((all.len(), all[0].ix, all[0].lay.nn), (1, 0, 0), "system {}", p.class)
    }
    assert_eq!(crate::table::decode::cantor_basis(), crate::outer::points::CANTOR)
}
