//! What the caller of the aggregate for unregistered keys must know (specification, section 8), through public calls.
use aggregate_vectors::{Text, cases, entries, file};
use aggregate_verify::PreHash;
use aggregate_verify::any_keys::{Key, Message, load, verify};
use attacks_moraine::report;
use shake::Shake256;
use shake::digest::{ExtendableOutput, Update, XofReader};
use std::collections::BTreeSet;

fn shake(parts: &[&[u8]]) -> [u8; 64] {
    let (mut h, mut out) = (Shake256::default(), [0; 64]);
    parts.iter().for_each(|p| h.update(p));
    h.finalize_xof().read(&mut out);
    out
}
/// The words of mu, by which records rise. Entries under different keys or messages differ in them.
fn order(entry: &(Vec<u8>, Text)) -> Vec<u64> {
    let mu = shake(&[&shake(&[&entry.0]), &entry.1.formatted()]);
    mu.as_chunks().0.iter().map(|w| u64::from_le_bytes(*w)).collect()
}
fn message(t: &Text) -> Message {
    let function = match &t.form[..] {
        "pure" => return Message::new(&t.ctx, &t.body).unwrap(),
        "sha512" => PreHash::Sha512,
        "sha3-512" => PreHash::Sha3_512,
        _ => PreHash::Shake256,
    };
    Message::prehashed(&t.ctx, function, t.body[..].try_into().unwrap()).unwrap()
}

/// Item 4. A relay holds an aggregate over four lists and no secret key. It lists one entry once more, moves the
/// places above it up by one, and lets one list name the new place in place of the old one. The reverse change drops
/// the repeat.
#[test]
fn anyone_adds_a_repeat() {
    let (all, systems) = (cases("any-keys"), load());
    let case =
        all.get("cases").list().iter().find(|c| c.get("case").text().starts_with("three inner proofs"));
    let mut listed = entries(all.get("key_seed").number().unwrap(), case.unwrap().get("entries"));
    listed.sort_by_key(order);
    let (bytes, width) = (file("any-keys", "aggregate", "four"), listed.len().div_ceil(8));
    let map =
        |c: usize| bytes[1 + c * width..][..width].iter().rev().fold(0u64, |m, &b| m << 8 | u64::from(b));
    let maps = [0, 1, 2, 3].map(map);
    let check = |listed: &[(Vec<u8>, Text)], maps: [u64; 4]| {
        let held: Vec<_> = listed.iter().map(|e| (Key::new(&e.0).unwrap(), message(&e.1))).collect();
        let sent = maps.iter().flat_map(|m| m.to_le_bytes()[..listed.len().div_ceil(8)].to_vec());
        let sent: Vec<u8> =
            bytes[..1].iter().copied().chain(sent).chain(bytes[1 + 4 * width..].to_vec()).collect();
        let keys: BTreeSet<_> = listed.iter().map(|e| &e.0).collect();
        let verdict = verify(&systems, &held.iter().map(|e| (&e.0, &e.1)).collect::<Vec<_>>(), &sent);
        format!("{} entries under {} keys: {verdict:?}", listed.len(), keys.len())
    };
    report("unregistered, the stored aggregate", &check(&listed, maps), "14 entries under 12 keys: Ok(())");
    let alone = |p: usize| (0..listed.len()).filter(|&q| listed[q] == listed[p]).count() == 1;
    let holders = |p: usize| maps.iter().filter(|m| *m >> p & 1 == 1).count();
    let repeat = |p: usize, change: u64| {
        let mut moved = maps.map(|m| m & ((2 << p) - 1) | m >> (p + 1) << (p + 2));
        let last = (0..4).rfind(|&c| maps[c] >> p & 1 == 1).unwrap();
        moved[last] ^= change << p;
        check(&[&listed[..=p], &listed[p..]].concat(), moved)
    };
    let place = |many: bool| (0..listed.len()).find(|&p| alone(p) && (holders(p) > 1) == many).unwrap();
    report("a repeat of an entry in two lists", &repeat(place(true), 3), "15 entries under 12 keys: Ok(())");
    report("control, an entry in one list", &repeat(place(false), 3), "15 entries under 12 keys: Err(Cover)");
    let both = "15 entries under 12 keys: Err(Proof(Check(Grinding)))";
    report("control, this list names both places", &repeat(place(false), 2), both);
}

/// Item 6. One signer signs a message whose entry takes all but 15 of the blocks of a call. An entry takes 16 or more.
#[cfg(feature = "two")]
#[cfg_attr(not(target_feature = "avx512f"), ignore = "it takes many minutes without AVX-512")]
#[test]
fn a_long_message_fits_with_no_other() {
    use aggregate::any_keys::{Aggregator, MOST_BLOCKS, ParameterSet, Prover, Signed};
    let threads = std::thread::available_parallelism().unwrap();
    let (prover, aggregator) = (Prover::new(8, threads).unwrap(), Aggregator::new(threads).unwrap());
    let entry = |i: usize, length: usize| {
        let (signer, body) = (aggregate_vectors::signer(2, i), vec![7; length]);
        let (pk, sig): ([u8; 1952], [u8; 3309]) =
            (signer.public_key().try_into().unwrap(), signer.sign(b"", &body).try_into().unwrap());
        let (key, message) = (Key::new(&pk).unwrap(), Message::new(b"", &body).unwrap());
        let proof = prover.prove_inner(&[Signed { pk: &pk, message: &message, sig: &sig }]).unwrap();
        let checked = aggregator.check_inner(&[(&key, &message)], &proof);
        (key, message, checked)
    };
    let made = [entry(0, 136 * (MOST_BLOCKS - 31)), entry(1, 8), entry(2, 8)];
    report("CheckInner takes the long message", &made[0].2.is_ok().to_string(), "true");
    let systems = load();
    let joined = |which: &[usize]| {
        let proofs: Vec<_> = which.iter().map(|&i| made[i].2.as_ref().unwrap()).collect();
        let listed: Vec<_> = which.iter().map(|&i| (&made[i].0, &made[i].1)).collect();
        let bytes = aggregator.aggregate(&proofs, ParameterSet::Fast);
        format!("{:?}", bytes.map(|b| verify(&systems, &listed, &b)))
    };
    report("an aggregate of the long and a short message", &joined(&[0, 1]), "Err(TooMany)");
    let listed = [0, 1].map(|i| (&made[i].0, &made[i].1));
    report(
        "Verify on both entries, before it reads a byte",
        &format!("{:?}", verify(&systems, &listed, &[])),
        "Err(Unsupported)",
    );
    report("control, the long message alone", &joined(&[0]), "Ok(Ok(()))");
    report("control, two short messages", &joined(&[1, 2]), "Ok(Ok(()))");
}
