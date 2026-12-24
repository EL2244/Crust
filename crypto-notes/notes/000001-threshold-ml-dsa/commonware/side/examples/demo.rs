//! Seven validators sign each final header beside a scripted chain. A client with the root key alone
//! takes the newest header on two stock signatures.
#[path = "../tests/common/mod.rs"]
mod common;

use chain_side::wire::Form;
use chain_side::{Config, card};
use common::World;
use harness::stock::assert_verifies;

fn main() {
    let mut world = <World>::rooted(7, Config::default(), rand::random());
    world.run(30);
    world.wait(500);
    let (height, signed) = world.first().pop_last().unwrap();
    let (_, card, certificate) = &world.cards[&(signed.card, Form::Rooted)];
    let header = &world.chain[height as usize];
    assert!(card::rooted(world.root_key.as_ref().unwrap(), card, certificate));
    assert!(card::signed(world.config.slots, card, header, &signed.signature));
    let parsed = card::Card::decode(card).unwrap();
    assert_verifies(&parsed.key, b"", &card::on_header(&signed.header), &signed.signature);
    println!("Members {:?} signed the header of height {height}.", parsed.signers);
    println!(
        "It was signed {} ms after finality, on links of 50 ms.",
        signed.at - world.final_at[height as usize]
    );
    let read = card.len() + certificate.len() + header.encode().len() + signed.signature.len();
    println!("A client that holds the root key alone read {read} bytes. The root here is a stand-in.");
}
