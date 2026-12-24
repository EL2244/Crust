//! Tests of the registered form: tree 0, the header, the statement, the claims on C2 and the link's leaves.
#![cfg(not(feature = "gf128"))]
include!("kit/name.rs");
mod parts;

use flat_verify::Refused;
use flat_verify::Serial;
use flat_verify::claims::BitWeights;
use flat_verify::claims::Sample;
use flat_verify::e;
use flat_verify::e::E;
use flat_verify::fp;
use flat_verify::fp::Fp;
use flat_verify::fp::P;
use flat_verify::fq;
use flat_verify::fq::F;
use flat_verify::link::BitClaim;
use flat_verify::link::Generators;
use flat_verify::link::LeafClaim;
use flat_verify::link::Point;
use flat_verify::link::Share;
use flat_verify::link::Side;
use flat_verify::mldsa::KEY_BYTES;
use flat_verify::pins::REGISTERED;
use flat_verify::pins::Rounding;
use flat_verify::planes::Part;
use flat_verify::primes::ct_bytes;
use flat_verify::registered;
use flat_verify::registered::COLUMNS;
use flat_verify::registered::Columns;
use flat_verify::registered::Header;
use flat_verify::registered::KeyTable;
use flat_verify::registered::LEAF_WORDS;
use flat_verify::registered::Leaf;
use flat_verify::registered::RING_COLUMNS;
use flat_verify::registered::Statement;
use flat_verify::registered::encode;
use flat_verify::registered::link;
use flat_verify::registered::opening;
use flat_verify::registered::rounds::after_queries;
use flat_verify::transcript::DIGEST;
use flat_verify::transcript::Digest;
use flat_verify::transcript::list_start;
use parts::*;
use sha2::Digest as _;
use std::array::from_fn;
use std::collections::BTreeSet;

const Q: u64 = fq::Q as u64;
const NAME: [u64; 8] = [5; 8];
/// One SHA-512 call in the outer framing, from label, key, head and body, cut to `N` words.
fn sha<const N: usize>(label: &[u8], key: &[u64; 8], head: u64, body: &[u8]) -> [u64; N] {
    let input = [label, &vec![0; 64 - label.len()], &bytes(key), &head.to_le_bytes(), body].concat();
    let d = sha2::Sha512::digest(input);
    from_fn(|i| u64::from_le_bytes(d.as_chunks().0[i]))
}
/// The digest of a row or node of tree 0, keyed by the name.
fn call(height: usize, index: usize, input: &[u64]) -> Digest {
    let head = index as u64 | (height as u64) << 32 | (input.len() as u64) << 48;
    let label = if cfg!(feature = "gf192") { b"aggregate/flat-142-list" } else { b"aggregate/flat-203-list" };
    sha(label, &NAME, head, &bytes(input))
}
/// The identifier of a header, its bytes padded with zeros to whole words.
fn id(cb: &[u8]) -> Vec<u8> {
    let padded = [cb, &[0; 7]].concat();
    let words: Vec<u64> = padded.as_chunks().0.iter().map(|w| u64::from_le_bytes(*w)).collect();
    bytes(&aggregate_hash::flat_id(&aggregate_hash::One, &words))
}
/// The power `a^e` modulo `m`.
fn power(a: u64, e: u64, m: u64) -> u64 {
    let times = |a: u64, b: u64| (a as u128 * b as u128 % m as u128) as u64;
    (0..64).rev().fold(1, |r, b| times(times(r, r), if e >> b & 1 == 1 { a } else { 1 }))
}
/// The points of a position modulo q and modulo p, as moraine-flat.md, section 8 gives them.
fn points_by_the_text(x: u32) -> (u64, u64) {
    let (k, y) = (x as u64 / 8192, x % 8192);
    let turn = (0..13).map(|b| ((y >> b & 1) as u64) << (12 - b)).sum::<u64>();
    (power(10, k + 1023 * turn, Q), power(3, k + turn * ((P - 1) / 8192), P))
}
#[test]
fn positions_and_points_follow_the_text() {
    let drawn = [0, 8191, 8192, 1022 << 13 | 5, 1023 << 13 | 5, 1024 << 13, u64::MAX];
    let want = [0, 8191, 8192, 1022 << 13 | 5, 5, 8192, 1 << 13 | 8191];
    assert_eq!(drawn.map(registered::position), want);
    for x in (0..200).map(|i| registered::position(mix(i))).chain(want) {
        let (a, b) = registered::points(x);
        assert_eq!((a as u64, b), points_by_the_text(x))
    }
    for (base, m) in [(10, Q), (3, P)] {
        assert_eq!(power(base, (m - 1) / 2, m), m - 1);
        let powers: BTreeSet<u64> = (0..1023).map(|k| power(base, k << 13, m)).collect();
        assert_eq!(powers.len(), 1023)
    }
}
/// A row of tree 0 evaluated field by field from the column values, and all zero from `k = 1,023` on.
fn leaf_by_the_text(n: usize, value: &impl Fn(usize, usize, usize) -> u64, x: u32) -> [u64; LEAF_WORDS] {
    let mut leaf = [0; LEAF_WORDS];
    if x >= 1023 << 13 {
        return leaf;
    }
    let ((at_q, at_p), mut bit) = (points_by_the_text(x), 0);
    for c in 0..COLUMNS {
        let step = |s: u64, z: usize| match c < RING_COLUMNS {
            true => (s * at_q + value(c, z / 64, z % 64)) % Q,
            false => fp::addp(fp::mulp(s, at_p), value(c, z / 64, z % 64)),
        };
        let value = (0..64 << n).rev().fold(0, step);
        for b in 0..if c < RING_COLUMNS { 23 } else { 41 } {
            leaf[bit / 64] |= (value >> b & 1) << (bit % 64);
            bit += 1
        }
    }
    leaf
}
/// Columns of mixed, largest, or zero and largest values, with the function that gives each value.
fn made_up(n: usize, kind: usize) -> (Columns, impl Fn(usize, usize, usize) -> u64) {
    let value = move |c: usize, index: usize, l: usize| {
        let m = if c < RING_COLUMNS { Q } else { P };
        let x = mix((c << 16 | index << 6 | l) as u64);
        [x % m, m - 1, x % 2 * (m - 1)][kind]
    };
    (Columns::from_values(n, value, &Threads), value)
}
/// The node over the 64 rows of a block of tree 0, hashed pair by pair.
fn block_digest(block: usize, leaves: &[[u64; LEAF_WORDS]]) -> Digest {
    let each = leaves.iter().enumerate();
    let mut level: Vec<Digest> = each.map(|(i, l)| call(0, 64 * block + i, l)).collect();
    for height in 1..=6 {
        let pairs = level.as_flattened().chunks(2 * DIGEST).enumerate();
        level = pairs.map(|(i, pair)| call(height, ((64 * block) >> height) + i, pair)).collect()
    }
    level[0]
}
#[cfg(not(feature = "vector"))]
#[test]
fn the_encoder_gives_the_leaves_of_the_text() {
    for (n, kind) in [(6, 0), (6, 1), (6, 2), (8, 0)] {
        let (columns, values) = made_up(n, kind);
        for k in [0, 510, 1022, 1023] {
            let coset = encode::coset_values(&columns, k);
            for y in [0, 63, 8191, mix(k as u64) as usize % 8192] {
                let x = (8192 * k + y) as u32;
                assert!(encode::row(&coset, y) == leaf_by_the_text(n, &values, x), "{n} {kind} {x}");
                let differ = encode::row(&coset, y ^ 1) != encode::row(&coset, y);
                assert!(kind == 1 || k == 1023 || differ, "control");
            }
            let digests = encode::coset_digests(&list_start(&NAME), &columns, k);
            for b in [0, 77, 127] {
                let rows: Vec<_> = (0..64).map(|t| encode::row(&coset, 64 * b + t)).collect();
                assert_eq!(digests[b], block_digest(128 * k + b, &rows));
                assert_ne!(digests[b ^ 1], block_digest(128 * k + b, &rows), "control");
            }
        }
    }
}
#[cfg(feature = "vector")]
#[test]
fn both_encoders_give_the_plain_leaves() {
    use flat_verify::hash;
    use flat_verify::words;
    for (n, kind) in [(6, 0), (6, 1), (6, 2), (8, 0)] {
        let (columns, values) = made_up(n, kind);
        let blocks =
            [0, 1, 127, 128 + 77, 510 * 128 + 64, 1022 * 128 + 127, 1023 * 128, 1, 1023 * 128 + 127, 2];
        let leaves = encode::leaves::<words::Best, hash::Wide>(&columns, &blocks, &Threads);
        assert!(leaves == encode::leaves::<words::Plain, hash::Plain>(&columns, &blocks, &Threads));
        let places: Vec<(usize, usize)> =
            (0..blocks.len()).map(|b| (b, mix(b as u64) as usize % 64)).collect();
        places.iter().chain(&[(0, 0), (5, 63)]).for_each(|(b, y)| {
            let x = 64 * blocks[*b] + *y as u32;
            assert!(leaves[*b][*y] == leaf_by_the_text(n, &values, x), "{n} {kind} {x}");
            let differ = leaves[*b][y ^ 1] != leaves[*b][*y];
            assert!(kind == 1 || x >= 1023 << 13 || differ, "control");
        });
        let jobs = [0, 1, 510, 1022, 1023].iter().map(|k| {
            let one =
                encode::block_digests::<words::Best, hash::Wide, 1>(&list_start(&NAME), &columns, *k..k + 1);
            let two = encode::block_digests::<words::Best, hash::Wide, 2>(
                &list_start(&NAME),
                &columns,
                k / 2..k / 2 + 1,
            );
            assert!(one == two[k % 2 * 128..][..128]);
            let plain = encode::block_digests::<words::Plain, hash::Plain, 1>(
                &list_start(&NAME),
                &columns,
                *k..k + 1,
            );
            assert!(one == plain);
            (*k, one)
        });
        let cosets: std::collections::BTreeMap<usize, Vec<Digest>> =
            jobs.collect::<Vec<_>>().into_iter().collect();
        for (b, leaves) in blocks.iter().zip(&leaves) {
            let b = *b as usize;
            assert_eq!(cosets[&(b / 128)][b % 128], block_digest(b, leaves));
            assert_ne!(cosets[&(b / 128)][(b ^ 1) % 128], block_digest(b, leaves), "control");
        }
        let run =
            encode::block_digests::<words::Best, hash::Wide, 1>(&list_start(&NAME), &columns, 1022..1024);
        assert!(run == [&cosets[&1022][..], &cosets[&1023]].concat());
    }
}
#[test]
fn a_leaf_is_read_mod_both_primes() {
    let ones = Leaf::read(&[u64::MAX; LEAF_WORDS]);
    assert_eq!(ones.ring, [((1 << 23) - 1) % fq::Q; 148]);
    assert_eq!(ones.digest, [((1 << 41) - 1) % P; 128]);
    for bit in 0..64 * LEAF_WORDS {
        let mut words = [0; LEAF_WORDS];
        words[bit / 64] = 1 << (bit % 64);
        let mut want = Leaf::read(&[0; LEAF_WORDS]);
        if bit < 3404 {
            want.ring[bit / 23] = 1 << (bit % 23)
        } else if bit < 8652 {
            want.digest[(bit - 3404) / 41] = 1 << ((bit - 3404) % 41)
        }
        assert_eq!(Leaf::read(&words), want)
    }
}
#[test]
fn derive_refuses_as_hold_does() {
    let refusal = |list: &[&[u8]]| KeyTable::derive_bytes(list, &Serial).err();
    let (key, short) = (&[0; KEY_BYTES][..], &[0; KEY_BYTES - 1][..]);
    assert_eq!(refusal(&[]), Some(Refused::Unsupported));
    assert_eq!(refusal(&[key; 16_385]), Some(Refused::Unsupported));
    assert_eq!(refusal(&[key, short, short]), Some(Refused::KeyLength(1)));
    let long = [&[key; 16_385][..], &[short]].concat();
    assert_eq!(refusal(&long), Some(Refused::KeyLength(16_385)));
    let fixed = |count| KeyTable::derive(&vec![[0; KEY_BYTES]; count], &Serial).err();
    assert_eq!([fixed(0), fixed(16_385)], [Some(Refused::Unsupported); 2]);
    let counts = [0, 1, 64, 65, 256, 257, 1024, 1025, 4096, 4097, 16_384, 16_385];
    let classes = counts.map(registered::log_indices);
    let want = [
        None,
        Some(6),
        Some(6),
        Some(8),
        Some(8),
        Some(10),
        Some(10),
        Some(12),
        Some(12),
        Some(14),
        Some(14),
        None,
    ];
    assert_eq!(classes, want);
}
#[test]
fn wide_labels_keep_all_their_bits() {
    for (count, n) in [(1025usize, 12), (4096, 12), (4097, 14), (16_384, 14)] {
        let label = |i: usize| match i {
            0 | 2 => 5,
            1 => 5 + (1 << (n - 1)),
            _ => mix(i as u64) as usize % (1 << n),
        };
        let mut labels = vec![0u64; (n * count).div_ceil(64)];
        for bit in 0..n * count {
            labels[bit / 64] |= ((label(bit / n) >> (bit % n) & 1) as u64) << (bit % 64)
        }
        let cb = bytes(&[&[count as u64 | 1 << 32][..], &[7; HEAD - 1], &labels].concat());
        let parsed = Header::parse(&id(&cb), &cb).unwrap();
        assert!((0..count).all(|i| parsed.label(i) == label(i)));
        assert_eq!(parsed.bytes(), cb);
        assert!(parsed.apart(&[0, 1]) && !parsed.apart(&[0, 1, 2]))
    }
}
#[test]
fn an_index_past_the_class_is_not_apart() {
    let header = header(12);
    assert!(header.apart(&[0, 63]) && !header.apart(&[0, 64]) && !header.apart(&[usize::MAX]));
    assert_eq!([63, 64].map(|i| header.require_apart(&[i])), [Ok(()), Err(Refused::Address)])
}
#[test]
fn a_header_of_another_form_or_identifier_is_refused() {
    let made = |first: u64, words: usize| bytes(&[vec![first], vec![u64::MAX; words - 1]].concat());
    let parse = |cb: &[u8]| Header::parse(&id(cb), cb).map(|c| (c.keys, c.n));
    let flag = 1 << 32;
    for (first, labels, n) in [
        (1, 0, 6),
        (1024, 0, 10),
        (flag + 1, 1, 6),
        (flag + 32, 3, 6),
        (flag + 33, 4, 6),
        (flag + 65, 9, 8),
        (flag + 1024, 160, 10),
        (flag + 1025, 193, 12),
        (flag + 4096, 768, 12),
        (4097, 0, 14),
        (flag + 16_384, 3584, 14),
    ] {
        let words = HEAD + labels;
        assert_eq!(parse(&made(first, words)), Ok((first as u32 as usize, n)));
        for other in [words - 1, words + 1] {
            assert_eq!(parse(&made(first, other)), Err(Refused::Header))
        }
        let cb = made(first, words);
        assert_eq!(parse(&cb[..cb.len() - 1]), Err(Refused::Header));
        assert_eq!(parse(&[&cb[..], &[0]].concat()), Err(Refused::Header));
    }
    for first in [0, 16_385, flag, 1 << 31 | 1, 2 * flag + 1, 3 * flag + 1, 1 << 63 | 1] {
        for words in [HEAD, HEAD + 1, HEAD + 2] {
            assert_eq!(parse(&made(first, words)), Err(Refused::Header))
        }
    }
    for short in 0..8 {
        assert_eq!(parse(&vec![1; short]), Err(Refused::Header))
    }
    let cb = made(flag + 5, HEAD + 1);
    let good = id(&cb);
    for byte in 0..64 {
        let mut other = good.clone();
        other[byte] ^= 0x80;
        assert_eq!(Header::parse(&other, &cb), Err(Refused::Header));
    }
    for byte in 8..cb.len() {
        let mut other = cb.clone();
        other[byte] ^= 1;
        assert_eq!(Header::parse(&good, &other), Err(Refused::Header))
    }
    for other in [&good[..63], &[&good[..], &[0]].concat(), &[]] {
        assert_eq!(Header::parse(other, &cb), Err(Refused::Header))
    }
}
/// The words of a header before its labels: the first word, the name and the root of tree 0.
const HEAD: usize = 9 + DIGEST;
/// A parsed header with no labels for the given count of keys.
fn header(keys: usize) -> Header {
    let cb = bytes(&[&[keys as u64][..], &[1; HEAD - 1]].concat());
    Header::parse(&id(&cb), &cb).unwrap()
}
#[test]
fn a_statement_fits_its_class() {
    let (rounded, ct) = (&REGISTERED[0], vec![0; ct_bytes(&REGISTERED[0].base) + 8]);
    let refusal = |keys: usize, indices: &[usize], bytes: usize| {
        Statement::new(rounded, &header(keys), &[], indices, [0; 27], &ct[..bytes]).err()
    };
    let (fits, first) = (ct.len() - 8, |s: usize| (0..s).collect::<Vec<_>>());
    for (keys, indices) in [(63, vec![0, 5, 62]), (64, vec![63]), (64, first(54))] {
        assert_eq!(refusal(keys, &indices, fits), None)
    }
    for (keys, indices) in [
        (63, vec![]),
        (63, vec![63, 1, 2]),
        (63, vec![1, 63, 2]),
        (63, vec![1, 2, 63]),
        (65, vec![1, 2, 3]),
        (64, first(55)),
    ] {
        let unsupported = Some(Refused::Unsupported);
        assert_eq!(refusal(keys, &indices, fits), unsupported, "{indices:?}")
    }
    for bytes in [0, fits - 8, fits + 8] {
        assert!(matches!(refusal(64, &[1], bytes), Some(Refused::Proof(_))))
    }
}
#[test]
fn the_claims_on_c2_follow_the_text() {
    let point = |from: u64, len: u64| (from..from + len).map(E::from_k).collect::<Vec<_>>();
    let on_bits = |from: u64| BitClaim {
        slot: point(from, 12),
        word: point(from + 20, 3),
        bit: point(from + 30, 6),
        value: E::from_k(from + 40),
    };
    let sample = Sample { slot: point(100, 12), word: point(120, 3), value: E::from_k(140) };
    let claims = opening::claims(&sample, &on_bits(200), &on_bits(300));
    assert_eq!(claims.len(), 3);
    for (claim, from) in claims.iter().zip([100, 200, 300]) {
        let want = on_bits(from);
        let bits = match &claim.bits {
            BitWeights::Eq(bit) => Some(bit),
            BitWeights::Word => None,
        };
        assert_eq!((&claim.slot, &claim.word), (&want.slot, &want.word));
        assert_eq!(claim.value, want.value);
        assert_eq!(bits, (from > 100).then_some(&want.bit))
    }
}
#[test]
fn the_records_take_the_power_after_the_queries() {
    let (ring, digest) = (F(from_fn(|t| 3 + t as u32)), Fp(from_fn(|t| 5 + t as u64)));
    for queries in [1, 17, 60] {
        let over_f = (0..queries + 1).fold(F::ONE, |a, _| a * ring);
        let over_fp = (0..queries + 1).fold(Fp::ONE, |a, _| a * digest);
        assert_eq!(after_queries(ring, queries), over_f);
        assert_eq!(after_queries(digest, queries), over_fp)
    }
}
#[test]
fn public_words_pad_at_each_edge() {
    use flat_verify::registered::statement::public_words;
    let words = |bytes: usize| public_words(&vec![0; bytes]);
    let with = |set: &[(usize, u64)]| {
        let at = |i: usize| set.iter().filter(|x| x.0 == i).map(|x| x.1).sum();
        Some(from_fn::<u64, 27, _>(at))
    };
    assert_eq!(words(0), with(&[(0, 0x1f), (8, 0x80 << 56)]));
    assert_eq!(words(71), with(&[(8, 0x9f << 56)]));
    let long = (26, u64::MAX);
    assert_eq!(words(72), with(&[(9, 0x1f), (25, 0x80 << 56), long]));
    assert_eq!(words(207), with(&[(25, 0x9f << 56), long]));
    assert_eq!(words(208), None)
}
#[test]
fn each_part_needs_a_weight() {
    let generators = Generators::of(&from_fn(|t| E::from_k(t as u64 + 2)), true, &Serial);
    let entry = [E::from_k(5); 3];
    let parts = |missing: usize| -> Vec<Part> {
        let part = |plane| Part { plane, segment: (plane == missing) as usize, weight: 1 };
        (0..4).map(part).collect()
    };
    let refused = |ring: usize, digest: usize| {
        let side = Side {
            plane: vec![E::from_k(3); 2],
            entry: entry.to_vec(),
            vectors: 1,
            ring: Share { parts: parts(ring), weights: vec![F::ONE], entry: vec![F::ONE; 3] },
            digest: Share { parts: parts(digest), weights: vec![Fp::ONE], entry: vec![Fp::ONE; 3] },
        };
        side.sums(&Serial, &generators).is_err()
    };
    assert!(!refused(4, 4));
    assert!((0..4).all(|place| refused(place, 4) && refused(4, place)))
}
#[test]
fn the_classes_come_in_order() {
    let first = if cfg!(feature = "gf192") { 134 } else { 208 };
    let classes = REGISTERED.each_ref().map(|p| (p.base.n, p.base.digest, p.base.byte as usize));
    let want = [6, 8, 10, 12, 14]
        .map(|n| [(n, Rounding::Rounded, first + n), (n, Rounding::Unrounded, first + n + 32)]);
    assert_eq!(classes[..], *want.as_flattened());
    let class = |keys, s| flat_verify::pins::registered(keys, s).map(|p| p.base.byte as usize - first);
    assert_eq!([class(64, 54), class(64, 55), class(65, 1), class(16_384, 16_367)], [6, 38, 8, 14].map(Some));
    assert_eq!([class(64, 0), class(64, 65), class(16_385, 1)], [None; 3])
}
#[test]
fn the_leaves_of_the_plane_block_follow_the_digits() {
    let mut r = Random(4);
    let (n, slots) = (5, 19);
    let tree = link::Tree { n, r: 3, top: 68, slots };
    let mut element = || E(core::array::from_fn(|_| r.word()));
    let eta: [E; 14] = core::array::from_fn(|_| element());
    let point: Vec<E> = (0..tree.log_words() + 6).map(|_| element()).collect();
    let mut small = |len: usize| -> Vec<F> {
        let one = |_| F(core::array::from_fn(|_| (r.word() % 8_380_417) as u32));
        (0..len).map(one).collect()
    };
    let (slot, coefficient, ring_weights) = (small(n), small(8), small(13));
    let ring = Point { slot, coefficient };
    let (slot, coefficient, weights) = (r.fps(n), r.fps(8), r.fps(32));
    let digest = Point { slot, coefficient };
    let claim = LeafClaim {
        generators: Generators::of(&eta, true, &Serial),
        point: point.clone(),
        value: E::ZERO,
        map: None,
    };
    let entry = [&digest.coefficient[..4], &digest.slot[n - 2..]].concat();
    let on_planes = e::eq_table(&[&point[..2], &point[8..14]].concat());
    let on_entries = e::eq_table(&point[2..8]);
    let side = e::eq_table(&point[point.len() - 2..])[0];
    let plain = |bits: usize| {
        let planes = (0..100).chain([122, 146, 170, 194, 218, 242, 250, 251]);
        let place = |(t, plane): (usize, usize)| {
            let leaf = |x: usize| {
                let f = weights[t / bits] * eq(&entry, x);
                let base: E = eta[9..].iter().zip(f.0).map(|(g, k)| g.pow(k)).product();
                on_entries[x] * base.pow(1 << (t % bits)).plus_one()
            };
            on_planes[plane] * (0..16 * slots.div_ceil(1 << (n - 2))).map(leaf).sum::<E>()
        };
        (side * planes.enumerate().map(place).sum::<E>()).plus_one()
    };
    for (bits, count, other) in [(7, 16, 4), (4, 32, 7)] {
        let block = link::Block {
            ring: &ring,
            ring_weights: &ring_weights,
            digest: &digest,
            digit_weights: &weights[..count],
            digit_bits: bits,
        };
        let alike = link::alike(&Serial, tree, &claim, block).unwrap();
        let second = link::leaf_values(&point, alike, E::ONE).1;
        assert!(second == plain(bits) && second != plain(other))
    }
}
/// The value `eq(point, x)` over `F'`, with bit `b` of `x` paired with coordinate `b`.
fn eq(point: &[Fp], x: usize) -> Fp {
    let factor = |(b, y): (usize, &Fp)| if x >> b & 1 == 1 { *y } else { Fp::ONE - *y };
    point.iter().enumerate().map(factor).fold(Fp::ONE, |a, b| a * b)
}
