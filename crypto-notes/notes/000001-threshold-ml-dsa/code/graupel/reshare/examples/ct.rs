//! One run for the check of secrets (code/ct.sh) on the engine in the clear. The dealer's seed is marked secret, and so
//! is each key share, byte by byte. The harness marks the parties' fresh seeds secret and opens each message that a
//! party sends.
#[path = "../../core/tests/common/mod.rs"]
mod common;
#[path = "../tests/common/mod.rs"]
mod resharing;

use common::clear::{self, Clear};
use graupel::dealer::deal_with;
use graupel::key::{GroupKey, KeyShare};
use graupel::table::Table;
use graupel_reshare::{Committee, kem_public_key};
use harness::Meter;
use harness::seed::{Seeds, fixed};

fn main() {
    let mut dealt = deal_with(2, 3, &ct::secret([7; 64]), &mut |secrets, table| {
        table.extend_from_slice(&clear::part(secrets))
    });
    let hosts: Vec<[u8; 64]> = (0..6).map(|k| fixed("graupel/ct host", k)).collect();
    let old = Committee { threshold: 2, order: 0, keys: hosts[..3].iter().map(kem_public_key).collect() };
    old.register(&mut dealt).expect("the keys are fit");
    // A share's bytes are the public group key and the party's number, then its secrets (the share of the opening key,
    // the pair keys and the coin key), and then 137 public bytes on its committee.
    let secret_from = GroupKey::BYTES + 1;
    for share in dealt.shares.iter_mut() {
        let mut bytes = share.encode();
        let secret_to = bytes.len() - 137;
        for byte in bytes[secret_from..secret_to].iter_mut() {
            *byte = ct::secret(*byte);
        }
        *share = KeyShare::decode(&bytes).expect("a share decodes");
    }
    let table = Table::load_with(&dealt.table, Clear::load).expect("the table loads");
    let new = Committee { threshold: 2, order: 1, keys: hosts[3..].iter().map(kem_public_key).collect() };
    let seeds = Seeds::Fixed("graupel/ct resharing");
    let (shares, _) =
        resharing::run(&mut Meter::new(6), &dealt, &table, &hosts, &[1, 3], &new, seeds, 0).unwrap();
    println!("{} new shares", shares.len());
}
