//! One attack for each named check. It must fail on the full rules and win without the check.
use base::{without, Rng};
use sc_trie::*;

fn setup(n: usize, m: usize) -> (Holder, Vec<Dg>, Vec<Dg>) {
    let mut g = Rng::new(7);
    let filed: Vec<Dg> = (0..n).map(|_| g.dg()).collect();
    (Holder::load(8, filed.clone()).unwrap(), filed, (0..m).map(|_| g.dg()).collect())
}

/// The attack wins if its bytes get the verdict Valid.
fn both(name: &str, old: Dg, new: Dg, keys: &[Dg], w: &Witness, intact: Verdict) {
    assert_eq!(check(&old, &new, keys, w), intact, "{name}: full rules");
    assert_eq!(without(&[name], || check(&old, &new, keys, w)), Verdict::Valid, "{name}: deleted");
}

#[test]
fn honest() {
    for m in [0, 1, 2, 64, 65, 300] {
        for n in [0, 1, 2, 500] {
            let (mut h, _, keys) = setup(n, m);
            let (old, w, new) = (h.root(), h.witness(&keys), h.root_after(&keys).unwrap());
            assert_eq!(w.top.is_some(), m > PART);
            assert_eq!(check(&old, &new, &keys, &w), Verdict::Valid);
        }
    }
}

#[test]
fn repeat_within_a_block() {
    let (mut h, _, k) = setup(500, 3);
    let (old, w, new) = (h.root(), h.witness(&k), h.root_after(&k).unwrap());
    both("trie.repeat", old, new, &[&k[..], &k[..1]].concat(), &w, Verdict::Invalid);
}

#[test]
fn filed_key_again() {
    let (mut h, filed, k) = setup(500, 3);
    let (all, new) = ([&k[..], &filed[..1]].concat(), h.root_after(&k).unwrap());
    both("trie.present", h.root(), new, &all, &h.witness(&all), Verdict::Invalid);
}

#[test]
fn wrong_new_root() {
    let (h, _, k) = setup(500, 3);
    both("trie.new.root", h.root(), [1; 4], &k, &h.witness(&k), Verdict::Invalid);
}

/// A witness from a set that lacks one filed key, which the block files again.
fn stale(m: usize) -> (Dg, Holder, Vec<Dg>) {
    let (mut h, filed, mut k) = setup(500, m);
    let old = h.root();
    h.undo(&filed[..1]);
    k.push(filed[0]);
    (old, h, k)
}

#[test]
fn part_under_another_root() {
    let (old, mut h, k) = stale(3);
    both("trie.part.hash", old, h.root_after(&k).unwrap(), &k, &h.witness(&k), Verdict::Junk);
}

#[test]
fn top_under_another_root() {
    let (old, mut h, k) = stale(200);
    both("trie.top.root", old, h.root_after(&k).unwrap(), &k, &h.witness(&k), Verdict::Junk);
}

#[test]
fn second_encodings() {
    let (mut h, _, k) = setup(500, 3);
    let (old, w, new) = (h.root(), h.witness(&k), h.root_after(&k).unwrap());
    let bits = u32::from_le_bytes(w.parts[0][..4].try_into().unwrap()) as usize;
    assert!(bits % 8 != 0);
    let edit = |f: &dyn Fn(&mut Witness)| {
        let mut x = w.clone();
        f(&mut x);
        x
    };
    both("trie.frame.pad", old, new, &k, &edit(&|x| x.parts[0][4 + bits / 8] |= 0x80), Verdict::Junk);
    both("trie.frame.bits", old, new, &k, &edit(&|x| x.parts[0][0] += 1), Verdict::Junk);
    both("trie.frame.values", old, new, &k, &edit(&|x| x.parts[0].extend([0; 32])), Verdict::Junk);
    both("trie.parts", old, new, &k, &edit(&|x| x.parts.push(vec![])), Verdict::Junk);
}

#[test]
fn zero_sent_as_a_hash() {
    // Two keys that begin with 0, so the right child of the root is empty.
    let (a, b, k) = ([1, 0, 0, 0], [1, 0, 0, 1 << 62], [2, 0, 0, 1 << 62]);
    let mut h = Holder::load(8, vec![a, b]).unwrap();
    let mut f = Frame::default();
    f.inner();
    f.inner();
    f.hash(&leaf(&a));
    f.end(Some(&b));
    let mut honest = f.clone();
    honest.hash(&Z);
    assert_eq!(h.witness(&[k]).parts, [honest.encode()]);
    f.bits.push(true);
    f.values.push(Z);
    let w = Witness { top: None, parts: vec![f.encode()] };
    both("trie.hash.nonzero", h.root(), h.root_after(&[k]).unwrap(), &[k], &w, Verdict::Junk);
}

/// Under the root of a set, Lemma 8 already puts a leaf on its path. So this attack starts
/// from a root that is the root of no set.
#[test]
fn leaf_off_its_path() {
    let (a, b, k) = ([1, 0, 0, 0], [2, 0, 0, 0], [3, 0, 0, 1 << 63]);
    let mut f = Frame::default();
    f.inner();
    f.hash(&leaf(&a));
    f.end(Some(&b));
    let w = Witness { top: None, parts: vec![f.encode()] };
    both("trie.leaf.path", node(&leaf(&a), &leaf(&b)), node(&leaf(&a), &leaf(&k)), &[k], &w, Verdict::Junk);
}

#[test]
fn a_download_resumes_at_the_first_missing_part() {
    let (mut h, _, k) = setup(5000, 1000);
    let (old, w, new) = (h.root(), h.witness(&k), h.root_after(&k).unwrap());
    let mut c = Check::new(&old, &k);
    assert!(c.needs_top() && !c.top(&w.parts[0]) && c.top(w.top.as_ref().unwrap()));
    for (i, p) in w.parts.iter().enumerate() {
        assert_eq!(c.missing(), Some(i));
        assert_eq!(c.verdict(&new), Verdict::Junk);
        let mut bad = p.clone();
        *bad.last_mut().unwrap() ^= 1;
        let (ok, work) = count(|| c.part(&bad));
        assert!(!ok && work <= 16_448 && c.part(p));
    }
    assert_eq!(c.verdict(&new), Verdict::Valid);
}

/// A key that differs from k first at bit d.
fn beside(k: &Dg, d: usize) -> Dg {
    let mut x = *k;
    x[3 - d / 64] ^= 1 << (63 - d % 64);
    x
}

#[test]
fn frames_above_the_caps_are_refused_unread() {
    let (h, _, k) = setup(5000, 1000);
    let w = h.witness(&k);
    let grown = |f: &[u8], bits: usize| {
        let old = u32::from_le_bytes(f[..4].try_into().unwrap()) as usize;
        let (head, values) = f[4..].split_at(old.div_ceil(8));
        [&(bits as u32).to_le_bytes()[..], head, &vec![0; bits.div_ceil(8) - head.len()], values].concat()
    };
    let mut c = Check::new(&h.root(), &k);
    for (bits, read) in [(TOP_BITS * k.len(), true), (TOP_BITS * k.len() + 1, false)] {
        let (ok, work) = count(|| c.top(&grown(w.top.as_ref().unwrap(), bits)));
        assert!(!ok && (work > 0) == read);
    }
    assert!(c.top(w.top.as_ref().unwrap()) && !c.top(w.top.as_ref().unwrap()));
    for (bits, read) in [(PART_BITS, true), (PART_BITS + 1, false)] {
        let (ok, work) = count(|| c.part(&grown(&w.parts[0], bits)));
        assert!(!ok && (work > 0) == read);
    }
}

/// Groups of keys whose paths run to full depth stay below the caps.
#[test]
fn deepest_frames_fit_the_caps() {
    let mut g = Rng::new(9);
    for (groups, size) in [(64, 1), (16, 65)] {
        let group = |k: Dg| (0..size).map(move |i| [k[0] & !255 | 2 * i, k[1], k[2], k[3]]);
        let keys: Vec<Dg> = (0..groups).flat_map(|_| group(g.dg())).collect();
        let mut h = Holder::load(64, keys.iter().map(|k| beside(k, 255)).collect()).unwrap();
        let (w, new) = (h.witness(&keys), h.root_after(&keys).unwrap());
        assert_eq!(check(&h.root(), &new, &keys, &w), Verdict::Valid);
    }
}

#[test]
fn longest_witness() {
    // Every sibling on a path of 256 levels is nonzero.
    let k: Dg = [0; 4];
    let mut h = Holder::load(64, (0..256).map(|d| beside(&k, d)).collect()).unwrap();
    let (w, new) = (h.witness(&[k]), h.root_after(&[k]).unwrap());
    assert_eq!(check(&h.root(), &new, &[k], &w), Verdict::Valid);
    assert!(w.len() <= 8300, "{}", w.len());
}
