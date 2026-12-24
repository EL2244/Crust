//! Limits, encodings and misuse.

use super::*;
use crate::{MALFORMED, Share, aes, forest};
use mqom::{Params, tree::Use};
use std::panic::{AssertUnwindSafe, catch_unwind};
use tf_mpc::sboxes::{Direct, Sboxes};

fn malformed<T>(result: Result<T>) -> bool {
    matches!((result, MALFORMED), (Err(Error::Abort(found)), Error::Abort(expected)) if found == expected)
}

#[test]
fn a_key_file_with_a_right_checksum_must_have_a_possible_shape() {
    let key = split(&SecretKey::generate(&FAST), 2, 3).unwrap().remove(2);
    let file = key.to_bytes();
    let sealed = |shape: [u8; 3], pair_keys: usize| {
        let body = [&file[..96], &shape, &file[99..163], &vec![0; pair_keys]].concat();
        let sum: [u8; 32] = tagged_hash("tmqom key file", &[b"gf16-fast-ct", &body]).bytes();
        KeyShare::from_bytes(&[&body[..], &sum].concat())
    };
    assert_eq!((file.len(), &file[96..99]), (163 + 96 + 32, &[3, 2, 2][..]));
    assert!(sealed([3, 2, 2], 96).is_ok() && sealed([32, 32, 31], 1024).is_ok());
    assert!(malformed(sealed([3, 2, 3], 96)) && malformed(sealed([3, 2, 4], 96)));
    assert!([64, 95, 97, 128].into_iter().all(|length| malformed(sealed([3, 2, 2], length))));
    for (shape, pair_keys) in [([3, 1, 0], 96), ([3, 4, 0], 96), ([33, 2, 0], 1056)] {
        assert!(refused(sealed(shape, pair_keys)));
    }
}

#[test]
fn a_batch_has_1_to_1024_presignatures() {
    let keys = split(&SecretKey::generate(&FAST), 2, 3).unwrap();
    for (count, allowed) in [(0, false), (1, true), (1024, true), (1025, false)] {
        let agree = |abb: &mut Recorder| {
            let me = abb.net().me();
            request(PartySet::all(3), count).agree(abb, &keys[me]).is_ok()
        };
        assert!(run(3, agree).iter().all(|run| run.0 == allowed));
    }
}

#[test]
fn records_and_public_parts_have_the_stated_form() {
    let keys = split(&SecretKey::generate(&FAST), 2, 3).unwrap();
    let (store, batch) =
        run(3, |abb| prepare(abb, &keys, &request(PartySet::all(3), 1)).unwrap()).remove(0).0;
    let (key, sid, sources) = (keys[0].public_key(), batch[0].sid, crate::sources());
    let record = store.read(sid).unwrap();
    let load = |body: &[u8]| {
        let sum: [u8; 16] = tagged_hash("tmqom record", &[sources[0], sources[1], &sid, body]).bytes();
        let store = MemoryStore::new(&keys[0]);
        store.insert(&[(sid, [body, &sum].concat().into())]).unwrap();
        Record::load(&keys[0], &store, &crate::sources(), sid)
    };
    let body = &record[..437];
    assert!(body[..5] == [7, 0, 0, 0, 2] && load(body).is_ok());
    assert!(malformed(load(&[&body[..4], &[3], &body[5..]].concat())));
    assert!([0, 36, 436].into_iter().all(|length| malformed(load(&body[..length]))));
    assert!(malformed(load(&[body, &[0]].concat())));

    // The name, the signers, the threshold, the single signer's part, and 150 rows for each correction.
    let public = batch[0].to_bytes();
    let parse = |threshold: u8, rows: usize| {
        let bytes = [&public[..36], &[threshold], &public[37..1509], &vec![0; 16 * rows]].concat();
        Presignature::from_bytes(key, &bytes)
    };
    assert!(public[32..37] == [7, 0, 0, 0, 2] && parse(2, 300).is_ok() && parse(3, 150).is_ok());
    for (threshold, rows) in [(1, 450), (4, 0), (2, 299), (2, 301), (3, 300)] {
        assert!(malformed(parse(threshold, rows)));
    }

    store.discard(sid).unwrap();
    assert!(refused(store.read(sid)) && refused(store.discard(sid)));
}

#[test]
fn answers_must_fit_the_presignature() {
    let keys = split(&SecretKey::generate(&FAST), 2, 3).unwrap();
    let batch = run(3, |abb| prepare(abb, &keys, &request(PartySet::all(3), 1)).unwrap()).remove(0).0.1;
    let shares = |rows: usize| [0, 1].map(|party| Share::from_bytes(party, &vec![0; 16 * rows]).unwrap());
    let tickets = |rows| batch[0].tickets(keys[0].public_key(), b"m", &shares(rows));
    assert!(tickets(7).is_ok() && malformed(tickets(6)) && malformed(tickets(8)));
    let mixed = |a, b| [shares(a)[0].clone(), shares(b)[1].clone()];
    assert!([(8, 7), (7, 8)].iter().all(|&(a, b)| malformed(batch[0].tickets(
        keys[0].public_key(),
        b"m",
        &mixed(a, b)
    ))));
    let other = PublicKey { params: SHORT, ..*keys[0].public_key() };
    assert!(refused(batch[0].combine(&other, b"m", &tickets(7).unwrap()[0], &shares(132))));
}

/// The stages under which the measurements report costs.
#[test]
fn costs_are_charged_to_stages() {
    let stages = |net: &mut Net| {
        let mut names: Vec<_> = net.meter().take().into_iter().map(|cost| cost.stage).collect();
        names.dedup();
        names.join(" ")
    };
    let generated = run(3, |abb| (generate(abb, &FAST, 2).unwrap(), stages(abb.net())));
    let (keys, names): (Vec<_>, Vec<_>) = generated.into_iter().map(|run| run.0).unzip();
    assert_eq!(names[0], "setup keygen");
    let confirmed = memory::run(3, |mut net| {
        let key = &keys[net.me()];
        confirm(&mut net, key).map(|()| stages(&mut net))
    });
    assert_eq!(*confirmed[0].as_ref().unwrap(), names[0]);
    let prepared =
        run(3, |abb| (prepare(abb, &keys, &request(PartySet::all(3), 1)).unwrap(), stages(abb.net())));
    let prepared: Vec<_> = prepared.into_iter().map(|run| run.0).collect();
    assert_eq!(
        prepared[0].1,
        "setup agree inputs key-check tree leaves equations open respond outputs store"
    );
    let signed = memory::run(2, |mut net| {
        let (me, (store, batch)) = (net.me(), &prepared[net.me()].0);
        let order = Order { sid: batch[0].sid, quorum: PartySet::all(2), message: b"m" };
        sign(&mut net, &keys[me], store, &batch[0], &order).unwrap();
        stages(&mut net)
    });
    assert_eq!(signed[0], "setup store sign combine");
}

/// Notes the width of each layer.
struct Widths<'a>(Direct<'a>, usize, Vec<usize>);

impl Sboxes for Widths<'_> {
    fn one(&self) -> &[bool] {
        self.0.one()
    }
    fn invert(&mut self, bytes: &Shared) -> Result<Shared> {
        self.2.push(bytes.lanes());
        self.0.invert(bytes)
    }
    fn widest(&self) -> usize {
        self.1
    }
    fn meter(&mut self) -> &mut tf_net::Meter {
        self.0.meter()
    }
}

/// The layers of the five encryptions of `blocks` leaves, given keys for these numbers of trees.
fn layers(blocks: usize, trees: [usize; 5], widest: usize) -> Vec<usize> {
    let uses = [Use::Commit(0), Use::Commit(1), Use::Expand(0), Use::Expand(1), Use::Expand(2)];
    let salt = random();
    let keys: [Vec<_>; 5] =
        std::array::from_fn(|i| (0..trees[i]).map(|e| tree::key(salt, e, uses[i])).collect());
    let mut abb = Clear::alone([0; 32]);
    let shared = abb.constant(&BitMatrix::zero(blocks, 128));
    let mut sboxes = Widths(Direct(&mut abb), widest, Vec::new());
    aes::encrypt(&mut sboxes, &shared, keys).unwrap();
    sboxes.2
}

#[test]
fn a_leaf_takes_708_sboxes_in_layers_of_bounded_width() {
    for (widest, turns) in [(usize::MAX, 1), (80 * 34, 1), (80 * 34 - 1, 2), (80 * 17, 2), (80 * 17 - 1, 3)] {
        let layers = layers(34, [17; 5], widest);
        assert_eq!((layers.len(), layers.iter().sum()), (10 * turns, 708 * 34));
    }
    for (blocks, trees) in [(6, [2; 5]), (8, [2, 2, 2, 2, 1]), (8, [2, 2, 2, 2, 3])] {
        assert!(catch_unwind(AssertUnwindSafe(|| layers(blocks, trees, usize::MAX))).is_err());
    }
}

/// The prices of a round at which another step is masked, or its layers are paired.
#[test]
fn the_price_of_a_round_chooses_the_masked_layers() {
    let params = Params { tau: 2, depth: 3, ..FAST };
    let masked = |price| {
        let expand = |abb: &mut Recorder| {
            let (roots, delta) = (abb.random(2, 128).unwrap(), abb.random(1, 128).unwrap());
            forest::expand(abb, &params, RoundPrice(price), &[Gf128::ONE], &roots, &delta).unwrap();
        };
        run(1, expand)[0].1.masked_products
    };
    let prices = [0, 54, 107, 944, 11536, 23072, 57680, 230720, u32::MAX];
    let products = [0, 10, 20, 30, 25, 20, 19, 15];
    for (range, products) in prices.windows(2).zip(products) {
        assert_eq!([masked(range[0]), masked(range[1] - 1)], [products; 2]);
    }
}

#[test]
fn a_key_for_32_parties_has_the_stated_name_and_a_seed_of_256_bits() {
    let results = run(32, |abb| (abb.net().name(), generate(abb, &FAST, 2).unwrap()));
    let nonces: Vec<_> = results.iter().flat_map(|(_, abb)| abb.drawn[0].clone()).collect();
    let (((channels, key), abb), sources) = (&results[31], crate::sources());
    let terms = [&b"generate"[..], b"gf16-fast-ct", &[2], channels, sources[0], sources[1], &nonces];
    assert_eq!(key.group, tagged_hash("tmqom session", &terms).bytes());
    assert!(abb.shapes()[0] == [(1, 256)] && KeyShare::from_bytes(&key.to_bytes()).is_ok());
}

#[test]
fn pads_and_masks_have_the_stated_form() {
    let key = split(&SecretKey::generate(&FAST), 2, 4).unwrap().remove(3);
    let (label, sid, quorum) = (crate::key::label(key.public_key()), [5; 32], PartySet::new([1, 3]));
    let input = [&[2, 0, 0, 0][..], &[7; 32], &label, &sid, &[3]].concat();
    let pads: [u8; 128] = tagged_hash("tmqom seed PRF", &[&input]).bytes();
    assert_eq!(crate::encode(&Seed([7; 32]).expand(&key, &sid, 16..24)), pads);
    let fields = [&key.pair_keys[1][..], &label, &sid, &[0, 1, 3], &[10, 0, 0, 0], &[9; 32]];
    let mask: [u8; 32] = tagged_hash("tmqom pair PRF", &fields).bytes();
    assert_eq!(key.mask(1, &sid, &[0, 1, 3], quorum, &[9; 32]).bytes(), mask);
}

#[test]
fn a_ticket_is_encoded_whole_and_a_seed_is_wiped() {
    let bytes = Vec::from_iter(0..80);
    assert_eq!(Ticket::from_bytes(&bytes).unwrap().to_bytes(), bytes);
    let mut seed = std::mem::ManuallyDrop::new(Seed([7; 32]));
    // SAFETY: the seed is dropped once, and owns nothing but its bytes.
    unsafe { std::mem::ManuallyDrop::drop(&mut seed) };
    assert_eq!(seed.0, [0; 32]);
}

#[test]
fn short_encodings_are_refused_and_the_least_hashes_are_allotted() {
    let key = split(&SecretKey::generate(&FAST), 2, 3).unwrap().remove(0);
    for length in [0, 15, 16] {
        let store = MemoryStore::new(&key);
        store.insert(&[([0; 32], vec![0; length].into())]).unwrap();
        let record = Record::load(&key, &store, &crate::sources(), [0; 32]);
        assert!(if length < 16 { malformed(record) } else { refused(record) });
    }
    let public = |length| Presignature::from_bytes(key.public_key(), &vec![3; length]);
    assert!([0, 36, 37, 1508, 1509].into_iter().all(|length| malformed(public(length))));

    let sharing = crate::sharing::Sharing { holders: PartySet::all(32), threshold: 5 };
    let mut signers = Vec::from_iter(0..32);
    signers.sort_by_key(|&i| tagged_hash("tmqom allotment", &[&[1; 32], &[i]]).bytes::<16>());
    assert_eq!(Rule::Allot.quorum(&[1; 32], sharing), Some(PartySet::new(signers[..5].to_vec())));
}
