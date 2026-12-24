//! The memory and the time of the calls that the benchmark leaves out, on one thread. The cells 256, 1024 and 4032
//! register one full shard of each size, on the keys of the examples shard in aggregate-registry and register in
//! aggregate-verify, and 16128 registers the longest list, in four shards. The cell load ties each of the six term
//! lists, check verifies stored aggregates over one inner proof and over four, and inner checks the stored inner proof.
#[path = "../tests/common/mod.rs"]
mod common;
#[path = "../../registry/examples/support/cost.rs"]
mod cost;

use aggregate_reference::aggregate::{Need, verify};
use aggregate_reference::constants::system;
use aggregate_reference::inner::{Tables, check_inner};
use aggregate_reference::register::{Salt, register};
use aggregate_reference::tables::load;
use common::{file, header, signed, small_files, term_list};
use cost::{report, runs};

/// The key of the seed that holds i.
fn key(i: usize) -> [u8; 1952] {
    let (mut seed, mut key, mut secret) = ([0; 32], [0; 1952], [0; 4032]);
    seed[..8].copy_from_slice(&(i as u64).to_le_bytes());
    assert!(mldsa::keygen(mldsa::Set::MlDsa65, &seed, &mut key, &mut secret));
    key
}

fn main() {
    cost::each(&["256", "1024", "4032", "16128", "load", "check", "inner"], "one thread", |cell| match cell {
        "load" => {
            for system in [16, 20, 24, 28, 48, 52] {
                let (list, what) =
                    (term_list(system), format!("tables::load, systems {system} and {}", system + 2));
                assert_eq!(report(&what, runs(), |_| load(&list).unwrap()).serves(), [system, system + 2])
            }
        }
        "check" => {
            for (keys, name) in
                [("256", "16"), ("1024", "24"), ("16128", "48"), ("253", "four"), ("16128", "52")]
            {
                let (list, bytes, message) = (header(keys), file("aggregate", name), signed());
                let (byte, tables) = (bytes[0], [load(&term_list(bytes[0])).unwrap()]);
                let what =
                    format!("verify, {keys} keys, system {byte}, inner proofs {}", system(byte).unwrap().k);
                report(&what, runs(), |_| {
                    verify(&list, &tables, &message, &bytes, Need::AtLeast(1)).unwrap()
                });
            }
        }
        "inner" => {
            let (list, proof, message) = (header("253"), file("inner", "253"), signed());
            let pairs: Vec<(usize, &[u8])> = (0..list.keys()).map(|i| (i, &message[..])).collect();
            let ([kw0, kw1, clear_at], terms) = (small_files(8), term_list(16));
            let loaded = |_| Tables::load(&kw0, &kw1, &clear_at, &terms).unwrap();
            let tables = report("inner::Tables::load, 2^8 slots", runs(), loaded);
            let check = |_| check_inner(&list, &pairs, &proof, &tables).unwrap();
            let covered = report("check_inner, 2^8 slots", runs(), check);
            println!("    {} bytes cover {} keys", proof.len(), covered.len())
        }
        _ => {
            let keys: Vec<_> = (0..cell.parse().unwrap()).map(key).collect();
            let list: Vec<_> = keys.iter().map(|k| (k, 1)).collect();
            let call = |_| register(&list, Salt::Drawn([0; 56])).unwrap();
            let r = report(&format!("Register, {cell} keys"), runs(), call);
            println!("    first digest word {:016x}, identifier {}", r.coms[0][1], harness::hex(&r.id[..8]))
        }
    })
}
