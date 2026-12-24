//! Verdicts on whole lists, and on changed signatures beside those of mldsa.
mod common;

use aggregate_list::{SIGNATURE_BYTES, Signed, check, check_from_bytes, expand};
use common::List;
use harness::stock::{Set, Signer};

fn verdict(list: &List) -> Result<(), usize> {
    let (bytes, signed) = (list.key_bytes(), list.signed());
    let from_bytes = check_from_bytes(&bytes, &signed);
    if let Ok(keys) = expand(&bytes) {
        assert_eq!(check(&keys.iter().collect::<Vec<_>>(), &signed), from_bytes);
    }
    from_bytes
}

#[test]
fn lists_of_each_length_pass() {
    for count in 0..27 {
        assert_eq!(verdict(&List::new(count, count % 2 == 0)), Ok(()));
    }
}

#[test]
fn the_first_false_entry_is_named_at_each_place() {
    type Change = fn(&mut List, usize);
    let changes: [Change; 8] = [
        |list, i| list.signatures[i][47] ^= 0x80,
        |list, i| list.signatures[i][3247] ^= 1,
        |list, i| list.signatures[i][SIGNATURE_BYTES - 1] = 56,
        |list, i| list.signatures[i].push(0),
        |list, i| list.messages[i].push(0),
        |list, i| list.keys[i][0] ^= 1,
        |list, i| list.keys[i][1951] ^= 0x80,
        |list, i| list.keys[i].truncate(1951),
    ];
    for (place, change) in (0..19).flat_map(|place| changes.map(|change| (place, change))) {
        let mut list = List::new(19, true);
        change(&mut list, place);
        assert_eq!(verdict(&list), Err(place));
        if place < 18 {
            changes.iter().for_each(|later| later(&mut list, 18));
            assert_eq!(verdict(&list), Err(place));
        }
    }
    let mut list = List::new(19, true);
    list.messages.swap(17, 18);
    assert_eq!(verdict(&list), Err(17));
}

#[test]
fn keys_of_another_length_are_named() {
    let mut list = List::new(12, false);
    list.keys[9].push(0);
    assert_eq!(expand(&list.key_bytes()).err(), Some(9));
    assert_eq!(verdict(&list), Err(9));
}

#[test]
fn lists_of_unequal_lengths_are_a_fault_of_the_caller() {
    let list = List::new(3, false);
    let (bytes, signed) = (list.key_bytes(), list.signed());
    let keys = expand(&bytes).unwrap();
    let keys: Vec<_> = keys.iter().collect();
    assert!(std::panic::catch_unwind(|| check(&keys, &signed[..2])).is_err());
    assert!(std::panic::catch_unwind(|| check_from_bytes(&bytes, &signed[..2])).is_err());
}

#[test]
fn a_formatted_message_is_taken_as_it_stands() {
    let signer = Signer::from_seed(Set::MlDsa65, &[4; 32]);
    let (key, signature) = (signer.public_key(), signer.sign(b"ctx", b"message"));
    let verdict = |formatted: &[u8]| check_from_bytes(&[&key], &[Signed::internal(formatted, &signature)]);
    assert_eq!(verdict(b"\0\x03ctxmessage"), Ok(()));
    assert_eq!(verdict(b"\0\x02ctxmessage"), Err(0));
}

#[test]
fn contexts_and_lengths_of_messages_may_differ() {
    let signers: Vec<_> = (0..40).map(|i| Signer::from_seed(Set::MlDsa65, &[i; 32])).collect();
    let texts: Vec<_> = (0..40).map(|i| (vec![i as u8; 255 * i / 39], vec![9; 37 * i % 400])).collect();
    let signatures: Vec<_> = signers.iter().zip(&texts).map(|(s, (ctx, m))| s.sign(ctx, m)).collect();
    let keys: Vec<_> = signers.iter().map(Signer::public_key).collect();
    let keys: Vec<_> = keys.iter().map(|key| &key[..]).collect();
    let signed = |shift: usize| -> Vec<_> {
        let at = |i: usize| if i == 21 { &texts[i].0[shift..] } else { &texts[i].0[..] };
        (0..40).map(|i| Signed::new(at(i), &texts[i].1, &signatures[i]).unwrap()).collect()
    };
    assert_eq!(check_from_bytes(&keys, &signed(0)), Ok(()));
    assert_eq!(check_from_bytes(&keys, &signed(1)), Err(21));
    assert!(Signed::new(&[0; 256], b"", &signatures[0]).is_none());
}

/// Each bit of a signature is turned, and each byte of the hints takes each value.
#[test]
fn changed_signatures_get_the_verdict_of_mldsa() {
    let list = List::new(2, true);
    let keys = expand(&list.key_bytes()).unwrap();
    for i in 0..2 {
        let plain = mldsa::PublicKey::expand(mldsa::Set::MlDsa65, &list.keys[i]).unwrap();
        let bits =
            (0..8 * SIGNATURE_BYTES).map(|bit| (bit / 8, list.signatures[i][bit / 8] ^ 1 << (bit % 8)));
        let hints = (3248..SIGNATURE_BYTES).flat_map(|at| (0..=255).map(move |value| (at, value)));
        let mut passed = 0;
        for (at, value) in bits.chain(hints) {
            let mut changed = list.signatures[i].clone();
            changed[at] = value;
            let signed = Signed::new(b"", &list.messages[i], &changed).unwrap();
            let verdict = check(&[&keys[i]], &[signed]).is_ok();
            assert_eq!(verdict, plain.verify(b"", &list.messages[i], &changed), "byte {at}, value {value}");
            passed += usize::from(verdict);
        }
        assert_eq!(passed, SIGNATURE_BYTES - 3248);
    }
}

/// A signer that drops one of its tests makes signatures whose hash fits, so that one test of the verifier alone
/// refuses them.
#[test]
fn a_long_response_or_a_second_form_of_the_hints_is_refused() {
    use mldsa::{MAX_K, MAX_L, encode, hash, ring, round, sample};
    let set = mldsa::Set::MlDsa65;
    let (mut pk, mut sk) = (vec![0; set.pk_len()], vec![0; set.sk_len()]);
    assert!(mldsa::keygen(set, &[3; 32], &mut pk, &mut sk));
    let (key, secret) = (mldsa::PublicKey::expand(set, &pk).unwrap(), encode::sk_decode(set, &sk));
    let (keys, mu) = (expand(&[&pk]).unwrap(), hash::mu(&key.tr, b"", b"m").unwrap());
    let bound = (1 << 19) - 196;
    let mut seen = [0; 3];
    for attempt in 0..4000 {
        let (mut z, mut w1, mut w) = ([[0; 256]; MAX_L], [[0; 256]; MAX_K], [[0; 256]; MAX_K]);
        sample::expand_mask(set, &[5; 64], 5 * attempt, &mut z);
        key.a.times(&z, &mut w1);
        (0..6).for_each(|r| w1[r] = round::high_bits(set, &w1[r]));
        let c_tilde = hash::commitment_hash(set, &mu, &w1);
        let c = sample::challenge(set, &c_tilde);
        (0..5).for_each(|s| ring::add_assign(&mut z[s], &ring::multiply(&c, &secret.s1[s])));
        key.estimate_for(&c, &z, &mut w);
        let h: Vec<_> = (0..6).map(|r| round::differences(&round::high_bits(set, &w[r]), &w1[r])).collect();
        let (norm, mut signature) = (ring::vector_norm(&z, 5), vec![0; set.sig_len()]);
        let fits = (0..6).all(|r| round::use_hints(set, &h[r], &w[r]) == w1[r]);
        if !fits || norm >= 1 << 19 || !encode::sig_encode(set, &c_tilde, &z, &h, &mut signature) {
            continue;
        }
        let verdict =
            |signature: &[u8]| check(&[&keys[0]], &[Signed::new(b"", b"m", signature).unwrap()]).is_ok();
        assert_eq!(verdict(&signature), norm < bound);
        seen[usize::from(norm < bound)] += 1;
        // The same hints with two places in falling order, with a place twice, or with a byte after the last.
        let (first, count) = (signature[3303] as usize, signature[3308] as usize);
        if norm < bound && first >= 2 && count < 55 {
            let mut forms = [signature.clone(), signature.clone(), signature.clone()];
            forms[0].swap(3248, 3249);
            forms[1].copy_within(3248..3302, 3249);
            forms[1][3303..].iter_mut().for_each(|end| *end += 1);
            forms[2][3302] = 1;
            assert!(forms.iter().all(|form| !verdict(form)));
            seen[2] += 1;
        }
    }
    assert!(seen.iter().all(|count| *count > 50), "{seen:?}");
}

/// Under the key with t1 = 0 and the response z = 0 the challenge has no effect, and any hints fit.
#[test]
fn each_byte_of_the_hash_and_a_falling_count_of_hints_are_tested() {
    use mldsa::{MAX_K, encode, hash};
    let (set, pk) = (mldsa::Set::MlDsa65, [0; 1952]);
    let (mut h, mut w1) = ([[false; 256]; MAX_K], [[0; 256]; MAX_K]);
    for (r, place) in [(0, 4), (0, 9), (0, 200), (2, 7)] {
        (h[r][place], w1[r][place]) = (true, 15);
    }
    let c_tilde = hash::commitment_hash(set, &hash::mu(&hash::tr(&pk), b"", b"m").unwrap(), &w1);
    let mut signature = vec![0; SIGNATURE_BYTES];
    assert!(encode::sig_encode(set, &c_tilde, &[[0; 256]; 5], &h, &mut signature));
    let verdict = |signature: &[u8]| {
        let ours = check_from_bytes(&[&pk], &[Signed::new(b"", b"m", signature).unwrap()]).is_ok();
        assert_eq!(ours, mldsa::verify(set, &pk, b"", b"m", signature));
        ours
    };
    assert!(verdict(&signature));
    for (at, change) in (0..48).map(|at| (at, 1)).chain([(3304, 1)]) {
        let mut changed = signature.clone();
        changed[at] ^= change;
        assert!(!verdict(&changed), "byte {at}");
    }
}
