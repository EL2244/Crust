//! Headers under their own identifiers, the size classes, and the steps of a check that come before the proof.
mod common;
use aggregate_vectors::{cases, file};
use aggregate_verify::*;
use common::*;
use core::num::NonZeroU64;

const NO_SYSTEM: Refusal = Refusal::Proof(Failure::Check(Check::SystemByte));

fn text() -> Message {
    Message::new(b"", b"m").unwrap()
}
/// Whether the steps before the proof passed under a system that is loaded.
fn reaches_the_proof<T>(verdict: Result<T, Refusal>) -> bool {
    matches!(verdict, Err(e @ Refusal::Proof(_)) if e != NO_SYSTEM)
}

#[test]
fn open_refuses_malformed_headers() {
    for (form, version, most, open) in LISTED {
        let verdict = |n, weights: &[u64]| opened(open, &header_words(version, n, weights)).err();
        let bad = Some(OpenError::Malformed);
        assert_eq!([verdict(1, &[]), verdict(most, &[]), verdict(2, &[1, 2])], [None; 3], "{form}");
        assert_eq!([verdict(0, &[]), verdict(most + 1, &[]), verdict(1 << 31, &[])], [bad; 3], "{form}");
        assert_eq!([verdict(2, &[0, 2]), verdict(2, &[2, 0]), verdict(2, &[1, 1])], [bad; 3]);
        assert_eq!([verdict(2, &[2]), verdict(2, &[1, 2, 3])], [bad; 2]);
        assert_eq!([verdict(2, &[1 << 63, (1 << 63) - 1]), verdict(2, &[1 << 63, 1 << 63])], [None, bad]);
        for bit in 9..32 {
            let mut words = header_words(version, 3, &[]);
            words[0] |= 1 << bit;
            assert_eq!(opened(open, &words).err(), bad, "bit {bit}")
        }
        // A header past the cap of 15 + 2^16 words is refused before it is hashed.
        let other = Id::trusted(&[0; 64]).unwrap();
        let long = |n: usize| open(&bytes_of(&header_words(version, n as u64, &vec![2; n])), &other).err();
        assert_eq!([long(1 << 16), long((1 << 16) + 1)], [Some(OpenError::WrongId), bad]);
        assert_eq!(open(&[], &other).err(), bad)
    }
}

/// Bytes with k entries that name index 0, and zero words.
fn entries(first: u8, k: usize, width: usize) -> Vec<u8> {
    let entry = [&[0, 1][..], &vec![0; width - 1]].concat();
    [vec![first], entry.repeat(k), vec![0; 8 * 300]].concat()
}

/// Each class at its least and its greatest count of keys: the longest length, the systems, and their bytes.
macro_rules! two_layer_classes {
    ($name:ident, $form:ident, $version:literal, $classes:expr) => {
        #[test]
        fn $name() {
            for (least, most, shard, longest, one, four) in $classes {
                let header = |n| opened($form::open, &header_words($version, n, &[])).unwrap();
                let systems = $form::load_for(&header(least));
                for n in [least, most] {
                    let (h, width) = (header(n), n.min(shard).div_ceil(8) as usize);
                    assert!(systems.serves(&h));
                    assert_eq!(h.max_len(), longest + 4 * width);
                    for first in 0..=255 {
                        let verdict =
                            |k| $form::verify(&systems, &h, &text(), &entries(first, k, width), ANY);
                        match [one, one + 2, four, four + 2].iter().position(|&b| b == first) {
                            Some(i) => assert!(reaches_the_proof(verdict(1 + 3 * (i / 2))), "{first}"),
                            None => assert_eq!(verdict(1).unwrap_err(), NO_SYSTEM),
                        }
                    }
                }
                assert!(!systems.serves(&header(if least == 1 { most + 1 } else { least - 1 })))
            }
        }
    };
}
two_layer_classes!(
    classes_of_two_layer,
    two_layer,
    0x7d,
    [(1, 256, 256, 80_261, 16, 20), (257, 1024, 1024, 82_597, 24, 28), (1025, 16_128, 4032, 84_165, 48, 52)]
);
two_layer_classes!(
    classes_of_ring,
    ring,
    0x77,
    [
        (1, 256, 256, 79_525, 17, 21),
        (257, 1024, 1024, 82_117, 113, 117),
        (1025, 16_320, 4080, 83_445, 25, 121)
    ]
);

#[test]
fn classes_of_the_tree() {
    assert_eq!(tree::DEFAULT_DEPTH, 7);
    for (least, most, words, byte) in [(1, 256, 8951, 157), (257, 1024, 8981, 173), (1025, 16_384, 9011, 205)]
    {
        let header = |n| opened(tree::open, &header_words(0x6f, n, &[])).unwrap();
        let systems = tree::load_for(&header(least));
        for n in [least, most] {
            let (h, width) = (header(n), n.div_ceil(8) as usize);
            assert!(systems.serves(&h));
            assert_eq!(h.max_len(), 2 + width + 8 * words);
            for first in 0..=255u8 {
                let verdict = tree::verify(&systems, &h, &text(), &entries(first, 1, width), ANY, 1);
                let named = first >= byte && first - byte <= 10 && (first - byte) % 2 == 0;
                assert!(
                    if named { reaches_the_proof(verdict) } else { verdict.err() == Some(NO_SYSTEM) },
                    "{first}"
                )
            }
        }
        assert!(!systems.serves(&header(if least == 1 { most + 1 } else { least - 1 })))
    }
}

#[test]
fn classes_near_category_3() {
    for (least, most, words, byte) in [(1, 256, 17_919, 61), (257, 1024, 18_149, 93)] {
        let header = |n| opened(level3::open, &header_words(0x6b, n, &[])).unwrap();
        let systems = level3::load_for(&header(least));
        for n in [least, most] {
            let (h, width) = (header(n), n.div_ceil(8) as usize);
            assert!(systems.serves(&h));
            assert_eq!(h.max_len(), 1 + width + 8 * words);
            for first in 0..=255 {
                let bytes = [&[first][..], &entries(0, 1, width)[2..], &[0; 8 * 3000]].concat();
                let verdict = level3::verify(&systems, &h, &text(), &bytes, ANY);
                let named = first == byte || first == byte + 2;
                assert!(
                    if named { reaches_the_proof(verdict) } else { verdict.err() == Some(NO_SYSTEM) },
                    "{first}"
                )
            }
        }
        assert!(!systems.serves(&header(if least == 1 { most + 1 } else { least - 1 })))
    }
}

#[test]
fn classes_and_caps_for_unregistered_keys() {
    use any_keys::{Key, Message, load, max_len, verify};
    let (systems, key) = (load(), Key::new(&[0; 1952]).unwrap());
    assert!(systems.whole());
    assert_eq!([max_len(1), max_len(4032)], [84_321 + 4, 84_321 + 4 * 504]);
    let classes = [(109, 48, 1), (13, 240, 1), (29, 240, 4), (141, 1008, 1), (169, 1008, 4)];
    let short = Message::new(b"", b"").unwrap();
    for first in 0..=255u8 {
        let Some(&(_, held, k)) = classes.iter().find(|c| first == c.0 || first == c.0 + 2) else {
            assert_eq!(verify(&systems, &[(&key, &short)], &[first, 1]), Err(NO_SYSTEM));
            continue;
        };
        // Each bitmap names all entries: as many as an inner proof holds, and eight more.
        let verdict = |n: usize| {
            let bytes = [vec![first], vec![255; k * n / 8], vec![0; 8 * 300]].concat();
            verify(&systems, &vec![(&key, &short); n], &bytes)
        };
        assert!(reaches_the_proof(verdict(held)), "{first}");
        assert_eq!(verdict(held + 8), Err(Refusal::Bitmap))
    }
    let verdict = |n, bytes: usize| {
        verify(&systems, &vec![(&key, &Message::new(b"", &vec![0; bytes - 2]).unwrap()); n], &[]).unwrap_err()
    };
    assert_eq!([verdict(4032, 2), verdict(4032, 2247)], [Refusal::Length; 2]);
    assert_eq!([verdict(4033, 2), verdict(5000, 2), verdict(4032, 2248)], [Refusal::Unsupported; 3])
}

/// The known answer on an entry at 5,000 keys (scheme, section 12): shard 1, pair list 2, indices 4,032 and 4,999.
#[test]
fn an_entry_names_indices_of_its_shard() {
    let h = opened(two_layer::open, &header_words(0x7d, 5000, &[])).unwrap();
    let (systems, mut b) = (two_layer::load(&[52]), entries(52, 4, 504));
    (b[506], b[507]) = (0x10, 2);
    for at in [1011, 1516] {
        (b[at], b[at + 1], b[at + 121]) = (0x21, 0x01, 0x80)
    }
    let list = |indices: &[u32]| PairList::new(indices.iter().map(|&i| (i, text()))).unwrap();
    let verdict =
        |b: &[u8], last| two_layer::verify_each(&systems, &h, &[list(&[0]), list(&[1]), list(last)], b);
    assert!(reaches_the_proof(verdict(&b, &[4032, 4999])));
    for other in [&[0, 967][..], &[4096, 4999], &[4032], &[4032, 4998, 4999]] {
        assert_eq!(verdict(&b, other).unwrap_err(), Refusal::Cover)
    }
    b[1011 + 122] = 1;
    assert_eq!(verdict(&b, &[4032, 4999]).unwrap_err(), Refusal::Bitmap)
}

/// The products in a need pass 64 bits.
#[test]
fn a_need_on_large_weights() {
    let big = (1 << 63) - 1;
    let h = opened(two_layer::open, &header_words(0x7d, 3, &[big, big, 1])).unwrap();
    let systems = two_layer::load(&[16]);
    let verdict = |bits: u8, need| {
        let mut b = entries(16, 1, 1);
        b[2] = bits;
        two_layer::verify(&systems, &h, &text(), &b, need)
    };
    assert_eq!(verdict(1, Need::MoreThan(1, 2)).unwrap_err(), Refusal::BelowNeed);
    assert!(reaches_the_proof(verdict(5, Need::MoreThan(1, 2))));
    assert_eq!(verdict(5, Need::MoreThan(2, 3)).unwrap_err(), Refusal::BelowNeed);
    assert!(reaches_the_proof(verdict(7, Need::AtLeast(NonZeroU64::MAX))));
    assert_eq!(verdict(3, Need::AtLeast(NonZeroU64::MAX)).unwrap_err(), Refusal::BelowNeed)
}

/// Two results are equal if their lists, indices and messages are.
#[test]
fn signers_compare_and_meet_needs() {
    let signed = Message::new(b"cases", &[0x5e; 32]).unwrap();
    let header = |form, name, open: Open| open(&file(form, "header", name), &id(form, name)).unwrap();
    let (h, systems) = (header("two-layer", "256", two_layer::open), two_layer::load(&[16, 18, 22]));
    let one = |h: &Header, name| {
        two_layer::verify(&systems, h, &signed, &file("two-layer", "aggregate", name), ANY).unwrap()
    };
    let all = cases("two-layer");
    let each = |case: &str| {
        let c = all.get("list_cases").list().iter().find(|c| c.get("case").text() == case).unwrap();
        let bytes = file("two-layer", "aggregate", c.get("aggregate").text());
        two_layer::verify_each(&systems, &h, &pair_lists("two-layer", c), &bytes).unwrap().remove(0)
    };
    let (x, same, own) =
        (one(&h, "16"), each("vector 16 on a pair list of its message"), each("vector 16-each"));
    assert!(x == x.clone() && x == same && same == x && own == own.clone() && x.id() == &h.id());
    assert!(x.indices().eq(own.indices()) && x != own && own != x && own != same);
    let other = header("two-layer", "253", two_layer::open);
    assert!(one(&other, "one") != one(&other, "four"));
    let r = header("ring", "256", ring::open);
    let y = ring::verify(&ring::load(&[17]), &r, &signed, &file("ring", "aggregate", "17"), ANY).unwrap();
    assert!(x.pairs().eq(y.pairs()) && x != y);
    let at_least = |w| Need::AtLeast(NonZeroU64::new(w).unwrap());
    assert!(x.meets(at_least(171)) && x.meets(Need::MoreThan(170, 256)));
    assert!(!x.meets(at_least(172)) && !x.meets(Need::MoreThan(171, 256)) && !x.meets(Need::MoreThan(0, 0)))
}
