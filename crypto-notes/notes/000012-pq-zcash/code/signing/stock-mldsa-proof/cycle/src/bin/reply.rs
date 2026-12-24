//! reply FORM FILE: reads a message (32 bytes) and a device's reply, fills the witness of ml on the test network, and prints
//! chainid, the leaf word that the reply opens, and whether the region's constraints hold with the output H_1033 of that word and
//! the message.
use ledger::net::{tag, Net};
use ml_cycle::ml::*;
use prover::cx::{dval, Cx, Mode};
use prover::hash::{bytes_of, words_from};
use prover::shape::Variant;
use std::sync::Arc;
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let ml = Arc::new(Ml::new(if a[1] == "X" { Form::X } else { Form::Y }));
    let (net, b) = (Net::test(), std::fs::read(&a[2]).unwrap());
    let word = |x: &[u8]| -> [u64; 4] { words_from(x).try_into().unwrap() };
    let hex = |w: &[u64]| bytes_of(w).iter().map(|x| format!("{x:02x}")).collect::<String>();
    let (msg, salt, pk, sig) = (word(&b[..32]), word(&b[32..64]), &b[64..64 + PK_BYTES], &b[64 + PK_BYTES..]);
    let lw = net.h2(KZ, &salt, &ml.kd(&net, pk));
    let out = ml
        .words(pk, &msg, sig)
        .filter(|w| ml.region.holds(w))
        .map(|w| dval(&ml.build(&mut Cx::new(Mode::Witness, &ml.shape(Variant::Seeded)), &net, w, &salt)));
    println!("{} {} {}", hex(&net.chid), hex(&lw), out == Some(net.h2(tag::ROW, &lw, &msg)));
}
