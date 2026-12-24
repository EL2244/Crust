//! Ten parties make a key and sign, while three of them send false shares.
#[path = "../tests/common/mod.rs"]
pub(crate) mod common;
use harness::seed::Seeds;
use harness::{Meter, Phase};
use range_keys::{Shape, card};

pub(crate) fn main() {
    let c = common::committee(10, Seeds::Fresh);
    let mut meter = Meter::new(10);
    let mut made = common::keygen(&mut meter, &c, Shape::new(32), 0).unwrap();
    let key = card::check(&c.group, &made.card).unwrap();
    println!(
        "Ten parties made a key with {} nonces. Its card has {} bytes.",
        made.key.nonces(),
        made.card.len()
    );
    meter.tamper(|hop, mut message| {
        if hop.phase == Phase::Online
            && hop.from_party
            && hop.step > 0
            && hop.party < 3
            && !message.is_empty()
        {
            message[0] ^= 1;
        }
        Some(message)
    });
    for block in 1500..1503u64 {
        let (signature, _) = common::sign(&mut meter, &c, &mut made, &block.to_le_bytes()).unwrap();
        assert!(key.verify(block, b"", &block.to_le_bytes(), &signature));
        let caught: std::collections::BTreeSet<_> = made.shunned.iter().collect();
        println!("Block {block} is signed, and stock verifiers accept. Caught so far: {caught:?}.");
    }
}
