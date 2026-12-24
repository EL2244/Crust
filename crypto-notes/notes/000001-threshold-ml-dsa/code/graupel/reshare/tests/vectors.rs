//! Known answers of resharing: each hash on fixed inputs, and one whole run. WRITE_VECTORS=1 writes the files anew.
#[path = "../../core/tests/common/mod.rs"]
mod common;
#[path = "common/mod.rs"]
mod resharing;

use common::clear::{self, Clear};
use graupel::dealer::deal_with;
use graupel::table::Table;
use graupel_fhe::opening::PRIMES;
use graupel_reshare::{Committee, hash, kem_public_key};
use harness::seed::fixed;
use harness::vectors::Vectors;

fn path(name: &str) -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("vectors").join(name)
}

fn seed<const N: usize>(label: &str) -> [u8; N] {
    fixed(label, 0)
}

#[test]
fn known_answers_of_the_hashes() {
    let mut v = Vectors::open(path("parts.txt"), "The hashes of resharing on fixed inputs. See README.md.");
    let (a, b, key): ([u8; 64], [u8; 64], [u8; 32]) = (seed("digest a"), seed("digest b"), seed("pair key"));
    v.bytes("task of \"request\"", &hash::reshare_task(b"request"));
    v.bytes("id of a, [1, 3], \"nonces\"", &hash::reshare_id(&a, &[1, 3], b"nonces"));
    v.bytes("view of a, \"fresh\"", &hash::reshare_view(&a, b"fresh"));
    v.bytes("handle of a, \"lists\"", &hash::reshare_handle(&a, b"lists"));
    v.digest("weights of a, \"fresh\", 1,000 bytes", &hash::reshare_weights(&a, b"fresh", 1_000));
    v.bytes("stored pair key of key, a, 2, 5", &hash::stored_pair_key(&key, &a, 2, 5));
    v.bytes("record of \"share\", \"keys\"", &hash::record(b"share", b"keys"));
    v.bytes("coin key of b, a, b", &hash::reshare_coin_key(&b, &a, &b)[..]);
    v.bytes(
        "draw of b, 130, \"fresh\", \"nonce\", 4, a, 40 bytes",
        &hash::reshare_draw(&b, 130, b"fresh", b"nonce", 4, &a, 40),
    );
    v.bytes(
        "pair key part of key, 2, 130, a, \"low\", \"high\"",
        &hash::pair_key_part(&key, 2, 130, &a, b"low", b"high"),
    );
    v.bytes(
        "tag of key, a, 2, 130, \"joined\", from 130, b",
        &hash::echo(&key, &a, 2, 130, b"joined", 130, &b),
    );
    v.bytes("tag of key, a, 2, 130, \"dealt\", from 2, a", &hash::echo(&key, &a, 2, 130, b"dealt", 2, &a));
    let point = hash::reshare_point(&key, &a, 2, 130, b"point", 5, 8, PRIMES[5]);
    let point: Vec<String> = point.iter().map(u64::to_string).collect();
    v.text("point of key, a, 2, 130, \"point\", prime 5, 8 values", &point.join(" "));
    v.finish();
}

#[test]
fn known_answers_of_a_resharing() {
    let head = "One resharing from 2 of 3 to 3 of 4 on the engine in the clear. See README.md.";
    let mut v = Vectors::open(path("run.txt"), head);
    let mut dealt = deal_with(2, 3, &seed("run dealer"), &mut |secrets, table| {
        table.extend_from_slice(&clear::part(secrets))
    });
    let table = Table::load_with(&dealt.table, Clear::load).unwrap();
    let hosts: Vec<[u8; 64]> = (0..7).map(|k| fixed("reshare host", k)).collect();
    let committee = |threshold, order, hosts: &[[u8; 64]]| Committee {
        threshold,
        order,
        keys: hosts.iter().map(kem_public_key).collect(),
    };
    let (old, new) = (committee(2, 0, &hosts[..3]), committee(3, 1, &hosts[3..]));
    old.register(&mut dealt).unwrap();
    let sent = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    let (mut meter, log) = (harness::Meter::new(7), sent.clone());
    meter.tamper(move |hop, message| {
        if hop.from_party {
            log.lock().unwrap().push((hop.step, hop.party, message.clone()));
        }
        Some(message)
    });
    let seeds = harness::seed::Seeds::Fixed("vectors");
    let (shares, group) =
        resharing::run(&mut meter, &dealt, &table, &hosts, &[1, 3], &new, seeds, 0).unwrap();
    v.bytes("old committee", &old.hash());
    v.bytes("new committee", &new.hash());
    for (step, party, message) in sent.lock().unwrap().iter() {
        v.digest(&format!("round {}, host {party}", step + 1), message);
    }
    v.digest("new group key", &group.encode());
    for share in &shares {
        v.digest(&format!("stored share of new party {}", share.party()), &share.encode());
    }
    v.digest("report", &shares[0].report());
    v.finish();
}
