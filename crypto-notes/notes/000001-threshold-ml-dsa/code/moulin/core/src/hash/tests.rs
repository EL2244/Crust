use mldsa::keccak::Xof;
use sha3::digest::{Digest as _, ExtendableOutput, Update, XofReader};

use super::*;
use crate::field::{Fp, Fq, P};

/// Inputs whose lengths cross the block sizes of all three rates, at each offset within a word.
fn inputs() -> impl Iterator<Item = Vec<u8>> {
    let lengths = (0..20).chain(60..80).chain(125..145).chain(160..176).chain([255, 256, 257, 1_000, 8_192]);
    lengths.map(|len: usize| (0..len).map(|i| (i * 131 + len) as u8).collect())
}

/// encode_string, written apart from the code under test.
fn string(bytes: &[u8]) -> Vec<u8> {
    let bits = (8 * bytes.len() as u64).to_be_bytes();
    let digits: Vec<u8> = bits[..7].iter().copied().skip_while(|&b| b == 0).chain([bits[7]]).collect();
    [&[digits.len() as u8], &digits[..], bytes].concat()
}

fn out(mut stream: Stream, len: usize) -> Vec<u8> {
    let mut bytes = vec![0; len];
    stream.fill(&mut bytes);
    bytes
}

#[test]
fn hash_is_sha3_512_of_the_encoded_label_and_parts() {
    for x in inputs() {
        let input = [string(b"moulin-view"), string(&x), string(b""), string(&x)].concat();
        assert_eq!(hash("view", &[&x, b"", &x])[..], sha3::Sha3_512::digest(&input)[..], "{}", x.len());
        // Control: an empty part counts.
        assert_ne!(hash("view", &[&x, &x])[..], sha3::Sha3_512::digest(&input)[..]);
    }
}

#[test]
fn shake_agrees_with_a_second_build() {
    for x in inputs() {
        let (mut short, mut long) = (vec![0; 500], vec![0; 500]);
        shake::Shake128::default().chain(&x).chain(b"tail").finalize_xof().read(&mut short);
        shake::Shake256::default().chain(&x).chain(b"tail").finalize_xof().read(&mut long);
        assert_eq!(out(shake(168, &[&x, b"tail"]), 500), short);
        assert_eq!(out(shake(136, &[&x, b"tail"]), 500), long);
        assert_ne!(short, long);
    }
}

#[test]
fn g_is_cshake256_with_the_label_as_customization() {
    for x in inputs() {
        let (mut theirs, mut bytes) = (Xof::cshake256(b"", b"moulin-coin"), vec![0; 500]);
        theirs.absorb(&[string(&x), string(&[7, 0])].concat());
        theirs.finish().squeeze(&mut bytes);
        assert_eq!(out(g("coin", &[&x, &[7, 0]]), 500), bytes, "{}", x.len());
        // Control: another label gives another stream.
        assert_ne!(out(g("string", &[&x, &[7, 0]]), 500), bytes);
    }
}

#[test]
fn prf_is_kmacxof256_with_the_label_as_customization() {
    for x in inputs() {
        let key = [x.len() as u8; 32];
        let (mut theirs, mut bytes) = (Xof::kmac256(&key, b"moulin-echo"), vec![0; 500]);
        theirs.absorb(&[string(b"gate"), string(&x)].concat());
        theirs.finish_kmac_xof().squeeze(&mut bytes);
        assert_eq!(out(prf(&key, "echo", &[b"gate", &x]), 500), bytes, "{}", x.len());
        // Control: another key gives another stream.
        assert_ne!(out(prf(&[!key[0]; 32], "echo", &[b"gate", &x]), 500), bytes);
    }
}

#[test]
fn short_reads_follow_the_stream() {
    let whole = out(g("coin", &[]), 3_000);
    let (mut stream, mut read) = (g("coin", &[]), Vec::new());
    for i in 0..200 {
        read.extend(stream.bytes::<3>());
        read.extend(stream.bytes::<8>());
        let mut some = vec![0; i % 5];
        stream.fill(&mut some);
        read.extend(some);
    }
    assert_eq!(read, whole[..read.len()]);
}

#[test]
fn a_draw_clears_the_high_bits_and_refuses_values_at_the_modulus() {
    let bytes =
        [[0x01, 0xe0, 0x7f], [0x01, 0xe0, 0xff], [0x00, 0xe0, 0xff], [0xff; 3], [5, 0, 0x80]].concat();
    let mut stream = Stream { at: 0, ..Stream::new(Sponge::new(136), Secret::new(bytes)) };
    // The first two triples hold q itself once bit 23 is cleared, and the third holds q - 1.
    assert_eq!([stream.value::<Fq>().value(), stream.value::<Fq>().value()], [8_380_416, 5]);
}

/// G(label, parts) as a second build forms it.
fn g_by_another_crate(label: &str, parts: &[&[u8]], len: usize) -> Vec<u8> {
    let (mut theirs, mut bytes) = (Xof::cshake256(b"", format!("moulin-{label}").as_bytes()), vec![0; len]);
    parts.iter().for_each(|part| theirs.absorb(&string(part)));
    theirs.finish().squeeze(&mut bytes);
    bytes
}

#[test]
fn a_stream_follows_each_byte_of_the_new_bytes_the_hedge_and_the_count() {
    let (new, hedge, count) = ([1; 64], [2; 64], 0x0303_0303_0303_0303);
    let with = |mut bytes: [u8; 64], at: usize| {
        bytes[at] ^= 0x80;
        bytes
    };
    let mut all = vec![first_bytes(new, hedge, count), first_bytes(hedge, new, count)];
    all.extend(
        (0..64).flat_map(|at| {
            [first_bytes(with(new, at), hedge, count), first_bytes(new, with(hedge, at), count)]
        }),
    );
    all.extend((0..8).map(|at| first_bytes(new, hedge, count ^ 0x80 << (8 * at))));
    all.sort();
    assert!(all.len() == 138 && all.is_sorted_by(|a, b| a < b));
    // Control: the same three inputs give the same stream.
    assert_eq!(first_bytes(new, hedge, count), first_bytes(new, hedge, count));
}

#[test]
fn the_streams_of_the_source_have_the_figures_of_another_program() {
    let first = |count| harness::hex(&first_bytes([1; 64], [2; 64], count)[..4]);
    // The second one is the control of the first.
    assert_eq!([0, 258].map(first), ["0c9f6492", "3450b417"]);
}

#[test]
fn draws_run_under_g_with_the_key_as_the_first_part() {
    for x in inputs() {
        let key = [x.len() as u8; 64];
        let theirs = g_by_another_crate("draw", &[&key, &x, &[7, 0]], 500);
        assert_eq!(out(g_under(&key, "draw", &[&x, &[7, 0]]), 500), theirs, "{}", x.len());
        // Controls: Prf under that key and G under another key give other streams.
        assert_ne!(out(prf(&key, "draw", &[&x, &[7, 0]]), 500), theirs);
        assert_ne!(out(g_under(&[!key[0]; 64], "draw", &[&x, &[7, 0]]), 500), theirs);
    }
}

#[test]
fn decode_takes_what_encode_gave_and_nothing_else() {
    let parts: [&[u8]; 3] = [b"", b"x", &[9; 300]];
    let bytes = encode(&parts);
    assert_eq!(**bytes, [string(parts[0]), string(parts[1]), string(parts[2])].concat());
    assert_eq!(decode(&bytes), Some(parts));
    assert_eq!(decode::<2>(&bytes), None, "bytes are left over");
    assert_eq!(decode::<4>(&bytes), None, "a part is missing");
    assert_eq!(decode::<3>(&bytes[..bytes.len() - 1]), None, "the last part is short");
    assert_eq!(decode::<1>(&[1, 8, 7]), Some([&[7][..]]));
    assert_eq!(decode::<1>(&[2, 0, 8, 7]), None, "the length has a leading zero");
    assert_eq!(decode::<1>(&[1, 9, 7]), None, "the length is no whole number of bytes");
    assert_eq!(decode::<1>(&[0]), None, "the length has no digit");
    assert_eq!(decode::<1>(&[9, 0, 0, 0, 0, 0, 0, 0, 0, 8, 7]), None, "the length has nine digits");
}

#[test]
#[should_panic(expected = "only unread streams")]
fn four_refuses_a_stream_that_has_given_a_whole_block() {
    let mut streams = [0, 1, 2, 3].map(|i| g("test", &[&[i]]));
    streams[2].bytes::<136>();
    Four::new(streams);
}

/// fill gives the words of each stream, across the ends of blocks and from any place in a block.
#[test]
fn four_streams_fill_rows_with_their_words() {
    let four = |first: u8| Four::new([0, 1, 2, 3].map(|i| g("test", &[&[first + i]])));
    let filled = |first| {
        let (mut four, mut rows) = (four(first), vec![[0; 4]; 300]);
        let mut rest = &mut rows[..];
        for count in [0, 1, 15, 1, 17, 18, 128, 3, 117] {
            let (now, later) = rest.split_at_mut(count);
            four.fill(now);
            rest = later;
        }
        rows
    };
    let mut each = [0, 1, 2, 3].map(|i| g("test", &[&[i]]));
    let words: Vec<_> =
        (0..300).map(|_| each.each_mut().map(|one| u64::from_le_bytes(one.bytes()))).collect();
    assert_eq!(filled(0), words);
    // Control: other streams give other words.
    assert_ne!(filled(1), words);
}

/// What draws_into gives for each of these streams.
fn side_by_side<F: Scalar>(streams: Vec<Stream>, count: usize) -> Vec<Vec<F>> {
    let (lanes, mut out) = (streams.len(), vec![F::ZERO; streams.len() * count]);
    let starts = Vec::from_iter((0..lanes).map(|lane| lane * count));
    draws_into(streams, count, &mut out, &starts, &vec![true; lanes]);
    (0..lanes).map(|lane| out[lane * count..][..count].to_vec()).collect()
}

#[test]
fn draws_mod_q_side_by_side_are_the_draws_of_each_stream() {
    let stream = |i: usize| g("test", &[&[i as u8]]);
    for (lanes, count) in (0..=4).flat_map(|lanes| [0, 1, 135, 136, 137, 272, 20_000].map(|n| (lanes, n))) {
        let wanted = Vec::from_iter((0..lanes).map(|i| stream(i).values::<Fq>(count).to_vec()));
        assert_eq!(side_by_side::<Fq>((0..lanes).map(stream).collect(), count), wanted, "{lanes} {count}");
    }
    let q = crate::field::Q;
    for place in 0..8 {
        let words = [1 << 23 | 5].repeat(place).into_iter().chain([q, (1 << 23) - 1, 1 << 23 | (q - 1), 7]);
        let bytes = Vec::from_iter(words.flat_map(|x: u32| x.to_le_bytes()[..3].to_vec()));
        let mut four = Four::new(core::array::from_fn(|_| Stream::given(bytes.clone())));
        let kept =
            Vec::from_iter([5].repeat(place).into_iter().chain([q - 1, 7]).map(|x| Fq::reduce(x.into())));
        assert_eq!(side_by_side::<Fq>(vec![Stream::given(bytes.clone())], place + 2), [kept]);
        let mut words = [[0; 4]; 5];
        four.fill(&mut words);
        let read = Vec::from_iter(words.iter().flat_map(|word| word[0].to_le_bytes()));
        assert_eq!(read[3 * place..3 * place + 3], q.to_le_bytes()[..3]);
    }
}

/// The counts end inside a stretch of three blocks, at its end and far past it.
#[test]
fn draws_side_by_side_are_the_draws_of_each_stream() {
    let stream = |i: usize| prf(&[i as u8; 32], "test", &[]);
    for (lanes, count) in
        (0..=4).flat_map(|lanes| [0, 1, 63, 64, 67, 68, 69, 136, 20_000].map(|n| (lanes, n)))
    {
        let wanted = Vec::from_iter((0..lanes).map(|i| stream(i).values::<Fp>(count).to_vec()));
        assert_eq!(side_by_side::<Fp>((0..lanes).map(stream).collect(), count), wanted, "{lanes} {count}");
    }
    // Control: a stream gives its own draws in whichever lane it stands.
    let [a, b] = [[0, 1], [1, 0]].map(|order| side_by_side::<Fp>(order.map(stream).into(), 100));
    assert!(a[0] == b[1] && a[0] != b[0]);
}

#[test]
fn draws_side_by_side_refuse_each_word_from_p_on() {
    let bytes = |words: &[u64]| Vec::from_iter(words.iter().flat_map(|x| x.to_le_bytes()[..6].to_vec()));
    let kept = |words: &[u64]| {
        let low = words.iter().map(|x| x & ((1 << 44) - 1)).filter(|&x| x < P);
        Vec::from_iter(low.map(|x| Fp::from_i64(x as i64)))
    };
    let plain = Vec::from_iter((1..=210).map(|i| i | (i % 16) << 44));
    let mut cases = Vec::new();
    for (at, x) in (0..70).flat_map(|at| [P - 1, P, P + 1, (1 << 44) - 1, 0].map(|x| (at, x))) {
        for high in [0, 15 << 44] {
            let mut words = plain.clone();
            words[at] = x | high;
            cases.push(words);
        }
    }
    for range in [20..25, 43..47, 60..68, 66..70, 0..68, 68..136, 0..140, 135..137] {
        let mut words = plain.clone();
        words[range].fill(P);
        cases.push(words);
    }
    for four in cases.chunks(4) {
        let streams = || Vec::from_iter(four.iter().map(|words| Stream::given(bytes(words))));
        for (got, words) in side_by_side::<Fp>(streams(), 70).iter().zip(four) {
            assert_eq!(got[..], kept(words)[..70]);
        }
        assert!(
            streams().iter_mut().zip(four).all(|(one, words)| one.values::<Fp>(70)[..] == kept(words)[..70])
        );
    }
    let last = cases.last().unwrap();
    assert_eq!(side_by_side::<Fp>(vec![Stream::given(bytes(last))], 140)[0][..], kept(last)[..140]);
}

/// Two streams meet in one row and a third has a row of its own, which begins one place on.
#[test]
fn draws_side_by_side_add_or_take_away_at_their_places() {
    let stream = |i: usize| g("test", &[&[i as u8]]);
    let [a, b, c] = [0, 1, 2].map(|i| stream(i).values::<Fp>(200));
    let row = |adds: [bool; 3]| {
        let mut into = vec![Fp::ONE; 401];
        draws_into((0..3).map(stream).collect(), 200, &mut into, &[0, 0, 201], &adds);
        into
    };
    let first = (0..200).map(|i| Fp::ONE + a[i] - b[i]);
    let wanted = Vec::from_iter(first.chain([Fp::ONE]).chain(c.iter().map(|&x| Fp::ONE - x)));
    assert_eq!(row([true, false, false]), wanted);
    // Control: each sign counts.
    assert!([[false; 3], [true, true, false], [true, false, true]].iter().all(|&adds| row(adds) != wanted));
}

#[test]
fn the_forms_on_owned_parts_give_the_same_bytes() {
    for x in inputs() {
        let owned = [x.clone(), Vec::new(), vec![7; 40]];
        assert_eq!(encode_owned(&owned), encode(&[&x, b"", &[7; 40]]));
        assert_eq!(hash_owned("view", &owned), hash("view", &[&x, b"", &[7; 40]]));
        let found = spans(&encode_owned(&owned), 3).unwrap();
        assert!(found.iter().zip(&owned).all(|(span, part)| span.of(&encode_owned(&owned)) == part));
        // Controls: each part counts.
        assert_ne!(hash_owned("view", &owned[..2]), hash_owned("view", &owned));
        assert!(spans(&encode_owned(&owned), 2).is_none() && spans(&encode_owned(&owned), 4).is_none());
    }
    assert_eq!([63, 64, 65].map(|len| digest(&vec![1; len])), [None, Some([1; 64]), None]);
}

#[test]
#[should_panic(expected = "four lanes")]
fn draws_side_by_side_take_four_streams_at_most() {
    side_by_side::<Fp>((0..5).map(|i| g("test", &[&[i]])).collect(), 1);
}

/// Lane i of the long hash is SHAKE256 of blocks i, i + 4 and so on of all whole rounds of 544 bytes.
#[test]
fn the_long_hash_joins_four_lanes_of_shake256_and_the_rest() {
    let apart = |bytes: &[u8]| {
        let (rounds, rest) = bytes.split_at(bytes.len() / 544 * 544);
        let lane = |i: usize| {
            let (mut xof, mut out) = (shake::Shake256::default(), [0; 64]);
            rounds.chunks(136).skip(i).step_by(4).for_each(|block| xof.update(block));
            xof.finalize_xof().read(&mut out);
            out
        };
        let lanes = [0, 1, 2, 3].map(lane);
        let words = Vec::from_iter(
            (0..8).flat_map(|w| lanes.iter().flat_map(move |lane| lane[8 * w..][..8].to_vec())),
        );
        hash("long", &[&words, rest])
    };
    let bytes = out(g("test", &[]), 2_000);
    for length in [0, 1, 135, 136, 543, 544, 545, 1_087, 1_088, 1_089, 2_000] {
        assert_eq!(hash_long("long", &bytes[..length]), apart(&bytes[..length]), "{length}");
    }
    // Control: each byte counts, in each lane and in the rest.
    for at in (0..2_000).step_by(7) {
        let mut other = bytes.clone();
        other[at] ^= 1;
        assert_ne!(hash_long("long", &other), hash_long("long", &bytes), "{at}");
    }
}

/// The first bytes of the stream of a seed under a hedge and a count.
fn first_bytes(seed: [u8; 64], hedge: [u8; 64], count: u64) -> Vec<u8> {
    out(seeded(&seed, &hedge, count), 32)
}

#[test]
fn a_seeded_stream_is_g_on_the_seed_the_hedge_and_the_count() {
    let theirs =
        |count: u64| g_by_another_crate(labels::SEED, &[&[1; 64], &[2; 64], &count.to_le_bytes()], 32);
    assert_eq!(first_bytes([1; 64], [2; 64], 5), theirs(5));
    // Control: the count enters.
    assert_ne!(first_bytes([1; 64], [2; 64], 6), theirs(5));
}

/// A stream that refuses this many candidates and then gives ones.
fn ones_after<F: Scalar>(refused: usize, count: usize) -> Stream {
    let width = F::BITS.div_ceil(8) as usize;
    let mut bytes = vec![0xff; refused * width];
    for _ in 0..count {
        bytes.push(1);
        bytes.resize(bytes.len() + width - 1, 0);
    }
    Stream::given(bytes)
}

/// How many of count values are ones after such refusals, in the last lane beside a lane that refuses nothing, and on
/// one stream alone.
fn ones<F: Scalar>(count: usize, refused: usize) -> [usize; 2] {
    let beside = side_by_side::<F>(vec![ones_after::<F>(0, count), ones_after::<F>(refused, count)], count);
    assert!(beside[0] == vec![F::ONE; count]);
    let alone = ones_after::<F>(refused, count).values::<F>(count);
    assert!(beside[1].iter().chain(alone.iter()).all(|x| *x == F::ONE || *x == F::ZERO));
    [beside[1].iter().filter(|x| **x == F::ONE).count(), alone.iter().filter(|x| **x == F::ONE).count()]
}

#[test]
fn a_draw_reads_a_bounded_number_of_words_and_then_gives_zeros() {
    let room = (1 << 22) + 1_024;
    for count in [1, 69] {
        // Control: with one refusal fewer the last word gives the last value.
        assert_eq!([ones::<Fp>(count, room - count), ones::<Fq>(count, room - count)], [[count; 2]; 2]);
        let fewer = [ones::<Fp>(count, room - count + 1), ones::<Fq>(count, room - count + 1)];
        assert_eq!(fewer, [[count - 1; 2]; 2]);
    }
    assert_eq!([words_for(1 << 21), words_for((1 << 21) + 1)], [room, room + 2]);
    let draw = |refused: usize| Stream::given([vec![7; refused], vec![2]].concat()).draw::<1>(5, 3);
    assert_eq!([draw(1_026), draw(1_025)], [5, 2]);
    // ExpandA has no bound.
    assert_eq!(ones_after::<Fq>(room, 1).value::<Fq>(), Fq::ONE);
}

#[test]
fn parts_are_read_only_in_the_number_and_lengths_asked() {
    let bytes = encode(&[b"ab", b"c"]);
    assert_eq!([1, 2, 3].map(|most| spans_most(&bytes, most).is_some()), [false, true, true]);
    assert!(spans_as(&bytes, &[2, 1]).is_some() && spans_as(&bytes, &[1, 2]).is_none());
    assert!(
        spans_as(&[&bytes[..], &[0]].concat(), &[2, 1]).is_none() && spans_as(&bytes[1..], &[2, 1]).is_none()
    );
    // The prefixes lie at bytes 0, 1 and 4, 5. Each byte counts, and equal changes do not cancel.
    for places in [&[0][..], &[1], &[4], &[0, 1], &[0, 4]] {
        let mut changed = bytes.to_vec();
        places.iter().for_each(|&at| changed[at] ^= 2);
        assert!(spans_as(&changed, &[2, 1]).is_none(), "{places:?}");
    }
}

#[test]
fn prf_on_owned_parts_is_prf() {
    let owned = [vec![], b"ab".to_vec(), vec![7; 300]];
    let bytes = |mut stream: Stream| stream.bytes::<200>();
    assert_eq!(
        bytes(prf_owned(b"key", "x", &owned)),
        bytes(prf(b"key", "x", &[&owned[0], &owned[1], &owned[2]]))
    );
    // Control: fewer parts give another stream.
    assert_ne!(bytes(prf_owned(b"key", "x", &owned[1..])), bytes(prf_owned(b"key", "x", &owned)));
}
