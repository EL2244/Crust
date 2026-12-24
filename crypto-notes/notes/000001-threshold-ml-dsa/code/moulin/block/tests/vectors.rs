//! Known answers of the layout and the maps (vectors/block.txt), and of each round of a whole block on the plain engine
//! (vectors/run.txt, and wide-run.txt at key set 6) and on the lattice engine (vectors/lattice-run.txt).
//! WRITE_VECTORS=1 writes the files afresh.
mod common;

use std::cell::RefCell;
use std::rc::Rc;

use common::block;
use common::unaided::{keygen, lucky, sign};
use harness::seed::Seeds;
use harness::{Meter, stock};
use moulin_block::{BLOCKS, Eighteen, Tables, WIDE_BLOCKS};
use moulin_unaided::Crs;
use moulin_unaided::engine::Plain;
use moulin_unaided::engine::long::{Lattice, Serves};
use sha3::{Digest, Sha3_256};

fn held(file: &str, lines: &str) {
    let path = format!("{}/vectors/{file}", env!("CARGO_MANIFEST_DIR"));
    if std::env::var_os("WRITE_VECTORS").is_some() {
        std::fs::write(&path, lines).unwrap();
    }
    let stored = std::fs::read_to_string(&path).unwrap();
    stored.lines().zip(lines.lines()).for_each(|(stored, formed)| assert_eq!(stored, formed, "{file}"));
    assert_eq!(stored.len(), lines.len(), "{file}");
}

fn line(name: &str, bytes: &[u8]) -> String {
    format!("{name}: {} {}\n", bytes.len(), harness::hex(&Sha3_256::digest(bytes)))
}

/// A key of 2 of 3 on the plain engine, one block on the signers 1 and 3, and one request on eight attempts, whose
/// signatures stock verifiers accept. The block has the first number with a void attempt in both plain runs.
fn run<E: Serves + Send>(set: u8) -> String {
    let (mut meter, mut crs, seeds) = (Meter::new(3), Crs::new(), Seeds::Fixed("vectors"));
    let group = lucky(|n| keygen::<Plain>(&mut meter, &mut crs, (2, 3), set, seeds, n)).unwrap();
    let shares = group.shares.iter().map(|share| line(&format!("share {}", share.index()), &share.write()));
    let (out, mut tables) = (Rc::new(RefCell::new(String::from_iter(shares))), Tables::<Eighteen>::new(crs));
    tables.prepare(&group.committee, &group.key, &[1, 3]).unwrap();
    let kept = out.clone();
    meter.tamper(move |hop, message| {
        let way = if hop.from_party { "from" } else { "to" };
        *kept.borrow_mut() +=
            &line(&format!("{:?} step {} {way} {}", hop.phase, hop.step, hop.party + 1), &message);
        Some(message)
    });
    let mut ready = block::<E, Eighteen>(&mut meter, &tables, &group, &[1, 3], seeds, 3).unwrap();
    let left = ready.coordinator.left();
    *out.borrow_mut() += &format!("void: {:?}\n", Vec::from_iter((0..238).filter(|a| !left.contains(a))));
    let signed = sign(&mut meter, &mut ready, &left[left.len() - 8..], &[0; 8]).unwrap();
    assert!(!signed.is_empty());
    signed.iter().for_each(|s| stock::assert_verifies(group.key.public_key(), b"", &[0; 8], s));
    out.take() + &line("signatures", &signed.concat())
}

#[test]
fn single_steps() {
    held("block.txt", &moulin_block::vectors::lines());
}

#[test]
fn a_block_on_the_plain_engine() {
    held("run.txt", &run::<Plain>(BLOCKS));
}

#[test]
fn a_block_on_the_plain_engine_at_key_set_6() {
    held("wide-run.txt", &run::<Plain>(WIDE_BLOCKS));
}

#[test]
#[ignore = "three minutes and 3 GB"]
fn a_block_on_the_lattice_engine() {
    held("lattice-run.txt", &run::<Lattice>(BLOCKS));
}
