//! Refusals that no case lists, each beside a twin that passes it, and bytes that must cause no panic.
mod common;
use aggregate_variants_reference::header::{Header, Need, Version, identifier, open};
use aggregate_variants_reference::message::{formed, has_form, is_message};
use aggregate_variants_reference::ring::Ask;
use aggregate_variants_reference::{
    ACCUMULATOR_WORDS, Check, Checked, Refusal, any, failed_checks, level3, ring, tree,
};
use aggregate_vectors::{Json, cases};
use common::*;
use shared::{Checks, bytes_of};

fn opened(version: Version, first: u64, rest: &[u64]) -> Checked<Header> {
    let words = [&[first], &[7; 14][..], rest].concat();
    open(version, &bytes_of(&words), &bytes_of(&identifier(&words)))
}
fn unit(version: Version, n: u64) -> Checked<Header> {
    opened(version, version as u64 + 256 + (n << 32), &[])
}

#[test]
fn headers() {
    for (version, most) in [(Version::Ring, 16_320), (Version::Tree, 16_384), (Version::Level3, 1024)] {
        let byte = version as u64;
        assert!(unit(version, 1).is_ok() && unit(version, most).is_ok());
        let malformed = |h: Checked<Header>| h.err() == Some(Refusal::Malformed);
        assert!(malformed(unit(version, 0)) && malformed(unit(version, most + 1)));
        assert!(malformed(opened(version, byte + 768 + (1 << 32), &[])), "bit 9");
        assert!(malformed(opened(version, byte + 256 + (1 << 32), &[1])), "a word more");
        let weighed = |weights: &[u64]| opened(version, byte + (2 << 32), weights);
        assert!(weighed(&[1, 2]).is_ok() && weighed(&[1, u64::MAX - 1]).is_ok());
        assert!([&[1, 1][..], &[0, 2], &[1, u64::MAX], &[2]].into_iter().all(|w| malformed(weighed(w))));
        let refusal = |bytes: &[u8]| open(version, bytes, &[0; 64]).err().unwrap();
        assert_eq!([refusal(&[]), refusal(&[byte as u8; 9])], [Refusal::Malformed; 2]);
        assert_eq!(
            [refusal(&[0x7d; 8]), refusal(&[byte as u8; 8])],
            [Refusal::UnknownVersion, Refusal::WrongId]
        );
        let most = 8 * (15 + (1 << 16));
        assert_eq!(
            [refusal(&vec![0; most]), refusal(&vec![0; most + 8])],
            [Refusal::UnknownVersion, Refusal::Malformed]
        );
    }
}

#[test]
fn messages() {
    let pure = |context: usize, body: usize| formed(None, &vec![1; context], &vec![2; body]);
    assert!(is_message(&pure(2, 203).unwrap()) && !is_message(&pure(2, 204).unwrap()));
    assert!(has_form(&pure(255, 9000).unwrap()) && pure(256, 0) == Err(Refusal::TooLong));
    assert!(
        has_form(&[0, 3, 1, 2, 3]) && ![&[0, 4, 1, 2, 3][..], &[], &[0], &[2, 0]].into_iter().any(has_form)
    );
    let hashed = |last, length: usize| formed(Some(last), b"ab", &vec![7; length]).is_ok();
    assert!(
        hashed(3, 64)
            && hashed(10, 64)
            && hashed(12, 64)
            && !hashed(1, 64)
            && !hashed(3, 63)
            && !hashed(3, 65)
    );
}

/// With no term list, a call that passes all steps before the proof refuses Unsupported.
#[test]
fn steps_before_the_proof() {
    use Refusal::{BelowNeed, Bitmap, Cover, Length, Proof, Unsupported};
    let (m, one): (&[u8], _) = (&[0, 0], Need::AtLeast(1));
    let bytes = |front: &[u8], words: usize| [front, &vec![0; 8 * words]].concat();
    let bitmap = |length: usize, count: usize| -> Vec<u8> {
        (0..length).map(|i| (0..8).filter(|b| 8 * i + b < count).map(|b| 1 << b).sum()).collect()
    };
    for (n, byte, bw, longest, sent, most) in [
        (256, 21, 32, 79_525, 172, 240),
        (1024, 117, 128, 82_117, 172, 1008),
        (16_320, 121, 510, 83_445, 180, 4080),
    ] {
        let h = unit(Version::Ring, n).unwrap();
        let call = |count: usize, words, need| {
            let front = [vec![byte], [vec![0], bitmap(bw, count)].concat().repeat(4)].concat();
            ring::verify(&h, &[], Ask::One(m, need), &bytes(&front, words), &mut Checks::default())
                .unwrap_err()
        };
        let words = (longest - 5) / 8;
        assert_eq!([call(1, words, one), call(1, words + 1, one)], [Unsupported, Length]);
        assert_eq!([call(1, sent, one), call(1, sent - 1, one)], [Unsupported, Proof(ACCUMULATOR_WORDS)]);
        assert_eq!(call(most, sent, one), Unsupported);
        assert!(most == 4080 || call(most + 1, sent, one) == Bitmap);
        let half = n as usize / 8;
        assert_eq!(
            [call(half, sent, Need::Above(1, 8)), call(half + 1, sent, Need::Above(1, 8))],
            [BelowNeed, Unsupported]
        );
    }
    for (n, byte, most) in [(256, 157, 8951), (1024, 173, 8981), (16_384, 205, 9011)] {
        let (h, front) =
            (unit(Version::Tree, n).unwrap(), [vec![byte, 1], bitmap(n as usize / 8, 1)].concat());
        let call = |words| {
            tree::verify(&h, &[], (m, one, 1), &bytes(&front, words), &mut Checks::default()).unwrap_err()
        };
        assert_eq!(
            [call(most), call(most + 1), call(184), call(183)],
            [Unsupported, Length, Unsupported, Proof(ACCUMULATOR_WORDS)]
        );
    }
    for (n, byte, most) in [(256, 61, 17_919), (1024, 93, 18_149)] {
        let (h, front) =
            (unit(Version::Level3, n).unwrap(), [vec![byte], bitmap(n as usize / 8, 1)].concat());
        let call = |words| {
            level3::verify(&h, &[], (m, one), &bytes(&front, words), &mut Checks::default()).unwrap_err()
        };
        assert_eq!(
            [call(most), call(most + 1), call(2236), call(2235)],
            [Unsupported, Length, Unsupported, Proof(ACCUMULATOR_WORDS)]
        );
    }
    // A malformed message or need, beside a twin that stops at the length.
    for (message, need, refusal) in
        [(m, one, Length), (&[0; 208], one, Unsupported), (m, Need::AtLeast(0), Unsupported)]
    {
        let [r, t, l] = [Version::Ring, Version::Tree, Version::Level3].map(|v| unit(v, 9).unwrap());
        assert_eq!(ring::verify(&r, &[], Ask::One(message, need), &[], &mut Checks::default()), Err(refusal));
        assert_eq!(tree::verify(&t, &[], (message, need, 1), &[], &mut Checks::default()), Err(refusal));
        assert_eq!(level3::verify(&l, &[], (message, need), &[], &mut Checks::default()), Err(refusal));
    }
    // Four entries that name pair lists, and unregistered keys.
    let h = unit(Version::Ring, 8).unwrap();
    let named = |lists: &[&[(usize, &[u8])]], last: u8| {
        let aggregate = bytes(&[21, 0, 1, 0, 1, 16, 2, last, 2], 172);
        ring::verify(&h, &[], Ask::Each(lists), &aggregate, &mut Checks::default()).unwrap_err()
    };
    let two: [&[(usize, &[u8])]; 2] = [&[(0, m)], &[(1, m)]];
    assert_eq!(
        [named(&two, 16), named(&two, 32), named(&two, 0), named(&two[..1], 16)],
        [Unsupported, Cover, Cover, Cover]
    );
    let unregistered = |count: usize, byte: u8, k: usize, words: usize| {
        let aggregate = bytes(&[vec![byte], bitmap(count.div_ceil(8), count).repeat(k)].concat(), words);
        any::verify(&[], &vec![(&[0; 1952][..], m); count], &aggregate, &mut Checks::default()).unwrap_err()
    };
    assert_eq!([unregistered(48, 109, 1, 180), unregistered(49, 109, 1, 180)], [Unsupported, Bitmap]);
    assert_eq!(unregistered(48, 109, 1, 179), Proof(ACCUMULATOR_WORDS));
    assert_eq!([unregistered(8, 169, 4, 10_540), unregistered(8, 169, 4, 10_541)], [Unsupported, Length]);
    // A header of another form, and the cap on blocks.
    let h = unit(Version::Tree, 9).unwrap();
    assert_eq!(ring::verify(&h, &[], Ask::One(m, one), &[], &mut Checks::default()), Err(Unsupported));
    assert_eq!(level3::verify(&h, &[], (m, one), &[], &mut Checks::default()), Err(Unsupported));
    let h = unit(Version::Ring, 9).unwrap();
    assert_eq!(tree::verify(&h, &[], (m, one, 1), &[], &mut Checks::default()), Err(Unsupported));
    let each =
        |lists: &[&[(usize, &[u8])]]| ring::verify(&h, &[], Ask::Each(lists), &[], &mut Checks::default());
    let list: &[(usize, &[u8])] = &[(0, m), (8, m)];
    assert_eq!(
        [each(&[list; 4]), each(&[list; 5]), each(&[]), each(&[&[(9, m)]])].map(Result::unwrap_err),
        [Length, Unsupported, Unsupported, Unsupported]
    );
    let capped = |count: usize, length: usize| {
        any::verify(&[], &vec![(&[0; 1952][..], &vec![0; length][..]); count], &[], &mut Checks::default())
            .unwrap_err()
    };
    assert_eq!(
        [capped(4032, 2247), capped(4032, 2248), capped(4033, 2), capped(1, 1)],
        [Length, Unsupported, Unsupported, Unsupported]
    );
}

/// A change of one bit at a stride is refused, and zeros from some place on cause no panic when the run goes on.
#[test]
fn changed_aggregates() {
    for form in FORMS {
        let all = cases(form);
        let case = all.get("cases").list().iter().find(|c| c.get("verdict").text() == "accept").unwrap();
        let length = aggregate_vectors::changed(form, "aggregate", case).len();
        let with = |changes: String| {
            let Json::Object(fields) = case else { unreachable!() };
            let other = |(k, v): &(String, Json)| {
                (k.clone(), if k == "aggregate_changes" { Json::parse(&changes) } else { v.clone() })
            };
            Json::Object(fields.iter().map(other).collect())
        };
        let flip = |i: usize| {
            run(form, &with(format!("[[\"xor\", {}, {}]]", 97 * i, 1 << (i % 8))), &mut Checks::default())
        };
        assert!(spread(64, length / 97, flip).iter().all(Result::is_err));
        let cut = |i: usize| {
            let case =
                with(format!("[[\"cut\", {}], [\"pad\", {length}]]", length - 8 * i * (length / 8 / 24)));
            failed_checks(|checks| run(form, &case, checks)).unwrap()
        };
        assert!(spread(64, 24, cut)[1..].iter().all(|failed| !failed.is_empty()));
        // Near category 3 a last table of zeros is refused by itself.
        let zeros = with(format!("[[\"cut\", 20001], [\"pad\", {}]]", 33 + 8 * 17_919));
        let failed = failed_checks(|checks| run(form, &zeros, checks));
        assert!(form != "level3" || failed.unwrap().contains(&Check::ZeroFactor));
    }
}
