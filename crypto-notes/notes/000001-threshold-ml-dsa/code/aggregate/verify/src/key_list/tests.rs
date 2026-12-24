//! Signatures and versions on a key list with no table behind it, then Register and Rebuild with tables.
use super::*;
use crate::api::{level3, ring, tree, two_layer};
use crate::register::Serial;
use crate::register::tests::Threads;
use aggregate_vectors::signer;
use alloc::vec;
use harness::stock::{Set, Signer};

type Call = fn(&KeyList, &Message, u32, &[u8]) -> Result<Checked, BadSignature>;
const FORMS: [(Version, Call); 4] = [
    (Version::Module, two_layer::check_signature),
    (Version::Ring, ring::check_signature),
    (Version::Tree, tree::check_signature),
    (Version::Level3, level3::check_signature),
];

fn key(i: usize) -> PublicKey {
    PublicKey::new(signer(1, i).public_key()[..].try_into().unwrap())
}
fn listed(version: Version) -> KeyList {
    let header = Header::from_parts(version, &[0; 7], &[0; 7], &[1, 1]).unwrap();
    KeyList(Arc::new(Inner { header, keys: vec![key(0), key(1)], index: vec![] }))
}

#[test]
fn a_signature_is_checked_under_its_key_message_and_form() {
    let (m, sig) = (Message::new(b"c", b"m").unwrap(), signer(1, 1).sign(b"c", b"m"));
    for (i, (version, _)) in FORMS.into_iter().enumerate() {
        for (j, (_, check)) in FORMS.into_iter().enumerate() {
            assert_eq!(check(&listed(version), &m, 1, &sig).err(), (i != j).then_some(BadSignature::Index))
        }
    }
    let keys = listed(Version::Module);
    let verdict = |m: &Message, index, sig: &[u8]| keys.check_signature(m, index, sig).err();
    assert_eq!(verdict(&m, 2, &sig), Some(BadSignature::Index));
    assert_eq!(verdict(&m, 0, &sig), Some(BadSignature::Signature));
    assert_eq!(verdict(&m, 1, &sig[1..]), Some(BadSignature::Signature));
    assert_eq!(verdict(&Message::new(b"d", b"m").unwrap(), 1, &sig), Some(BadSignature::Signature))
}

#[test]
fn the_cut_of_the_stream_counts_49_draws() {
    let (c, mut stream) = ([3; 48], [0; 264]);
    mldsa::keccak::Xof::shake256().with(&c).finish().squeeze(&mut stream);
    let mut draws = (8..).map(|t| (t, usize::from(stream[t])));
    let end = (207..256).map(|i| draws.find(|x| x.1 <= i).unwrap().0).last().unwrap();
    assert!(ball_fits(&c, end + 1) && !ball_fits(&c, end))
}

/// The twins pass the rule and meet the next refusal, a repeated key.
#[test]
fn rules_before_the_tables() {
    let list = [(key(0), NonZeroU64::MIN), (key(0), NonZeroU64::MIN)];
    let repeated = Some(ListError::Duplicate(0, 1));
    assert_eq!(level3::register(&list, Salt::Hashed, &Serial).err(), Some(ListError::SaltKind));
    assert_eq!(level3::register(&list, Salt::Drawn([0; 56]), &Serial).err(), repeated);
    let ring = listed(Version::Ring);
    assert_eq!(two_layer::rebuild(&list, ring.header(), &Serial).err(), Some(ListError::OtherHeader));
    assert_eq!(ring::rebuild(&list, ring.header(), &Serial).err(), repeated)
}

fn begins(words: &[u64]) -> u64 {
    words[0].swap_bytes()
}
/// The three keys and the salt of the specifications' answers.
fn three() -> (Vec<(PublicKey, NonZeroU64)>, Salt) {
    let key = |i| Signer::from_seed(Set::MlDsa65, &[i; 32]).public_key();
    let list = (0..3).map(|i| (PublicKey::new(key(i)[..].try_into().unwrap()), NonZeroU64::MIN)).collect();
    (list, Salt::Drawn(core::array::from_fn(|i| i as u8)))
}
fn top_and_id(keys: &KeyList) -> [u64; 2] {
    [begins(keys.header().root()), begins(keys.header().id().words())]
}

/// Scheme, section 12.
#[test]
fn three_keys_under_the_module_digest() {
    let (list, salt) = three();
    let keys = two_layer::register(&list, salt, &Threads).unwrap();
    assert_eq!(top_and_id(&keys), [0x6a41_60d1_9d49_0aff, 0x2ced_d44a_14d2_9754])
}

/// Variants, section 4.
#[test]
fn three_keys_under_the_ring_digest() {
    let ((list, salt), top) = (three(), 0xdc69_468b_a86b_f442);
    let answer = |r: Result<KeyList, ListError>| top_and_id(&r.unwrap());
    assert_eq!(answer(ring::register(&list, salt, &Threads)), [top, 0x717c_4b41_0e61_cb3e]);
    assert_eq!(answer(tree::register(&list, salt, &Threads)), [top, 0x4dd1_b891_18cb_641d]);
    assert_eq!(answer(level3::register(&list, salt, &Threads)), [top, 0x81ab_c47b_df2b_c8b6])
}

#[test]
fn rebuild_takes_the_list_of_its_header_alone() {
    let (mut list, salt) = three();
    let keys = ring::register(&list, salt, &Threads).unwrap();
    assert!(ring::rebuild(&list, keys.header(), &Threads).unwrap().header() == keys.header());
    let weight = list[2].1;
    list[2].1 = weight.checked_add(1).unwrap();
    assert_eq!(ring::rebuild(&list, keys.header(), &Threads).err(), Some(ListError::OtherHeader));
    list[2].1 = weight;
    list.swap(0, 1);
    assert_eq!(ring::rebuild(&list, keys.header(), &Threads).err(), Some(ListError::OtherHeader))
}

#[test]
fn rebuild_near_category_3_refuses_a_hashed_salt() {
    let (list, salt) = three();
    let keys = level3::register(&list, salt, &Threads).unwrap();
    assert!(level3::rebuild(&list, keys.header(), &Threads).is_ok());
    let trs = crate::whole_words(trs_of(&list).as_flattened());
    for version in [0, 0x6b, 0x6f, 0x77, 0x79, 0x7d, 0xff] {
        let found = |word: usize, change: u64| {
            let mut words = crate::oracle::list_salt(version, &trs);
            words[word] ^= change;
            salt_is_hashed(&list, &Header::from_parts(Version::Level3, &[0; 7], &words, &[1; 3]).unwrap())
        };
        assert!(found(5, 0) && found(5, 1) && found(5, 31), "the bits that the inner hash leaves out");
        assert!((0..7).all(|word| !found(word, 32)))
    }
    let hashed = sigma_of(Version::Tree, Salt::Hashed, &trs_of(&list)).map(u64::to_le_bytes);
    let keys =
        level3::register(&list, Salt::Drawn(hashed.as_flattened().try_into().unwrap()), &Threads).unwrap();
    assert_eq!(level3::rebuild(&list, keys.header(), &Threads).err(), Some(ListError::OtherHeader))
}

/// The list of 4,033 keys of scheme, section 12.
fn two_shards() -> Vec<(PublicKey, NonZeroU64)> {
    let key =
        |x: u64| core::array::from_fn(|i| if i < 1944 { i as u8 } else { (x >> (8 * (i - 1944))) as u8 });
    (0..4033).map(|x| (PublicKey::new(&key(x)), NonZeroU64::MIN)).collect()
}
#[test]
fn a_hashed_salt() {
    assert_eq!(
        begins(&sigma_of(Version::Module, Salt::Hashed, &trs_of(&two_shards()))),
        0xb56f_aef8_7688_47b3
    )
}
#[test]
#[cfg_attr(not(feature = "vector"), ignore = "16 to 24 minutes")]
fn a_list_of_two_shards() {
    let keys = two_layer::register(&two_shards(), Salt::Hashed, &Threads).unwrap();
    let shards = &keys.0.index[0];
    assert_eq!([begins(&shards[0]), begins(&shards[1])], [0xce98_a2ad_c342_69d7, 0x0eda_8a82_fee2_72e9]);
    assert_eq!(top_and_id(&keys), [0xeff4_b575_ffe2_afb9, 0x4e7c_0cd2_355c_3b41]);
    assert_eq!(keys.path(1).unwrap(), [&shards[0], &keys.0.index[1][1]])
}

/// Inner proof, section 1.
#[test]
fn the_parameters_of_key_tables() {
    let all = [8, 10, 12].map(|ln| par(ln).unwrap());
    assert_eq!(all, [[8, 512, 25, 19, 4, 2, 1], [10, 512, 34, 17, 5, 2, 1], [12, 512, 50, 19, 5, 2, 1]]);
    assert_eq!([71, 72].map(register::signature::stream_cap), [264, 136])
}

#[test]
fn a_short_key_is_named_by_its_index() {
    assert_eq!(listed_or_short(Ok(Err(3))), Err(ListError::Short(3)))
}
