//! The last checks of the registered form's trees, which no changed byte reaches first: each refuses a changed claim.
#![cfg(feature = "gf192")]
include!("kit/name.rs");
mod kit;

use flat_verify::Check;
use flat_verify::e::E;
use flat_verify::object::Object;
use flat_verify::registered::{Header, Statement, link, opening, rounds, statement};
use flat_verify::statement::SALT;
use flat_verify::transcript::Reader;
use flat_verify::{Refusal, Serial, primes};
use harness::unhex;

#[test]
fn each_end_of_the_trees_is_checked() {
    let lines = harness::vectors::read(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/registered.txt"));
    let value = |name: &str| &lines.iter().find(|l| l.0 == name).unwrap().1;
    let (id, header, message) = (&unhex(value("id")), &unhex(value("header")), &unhex(value("message")));
    let (object, run) = (&kit::published(kit::SETS[0]).object, &Serial);
    let header = Header::parse(id, header).unwrap();
    let public = statement::public_words(message).unwrap();
    let (pin, o) = Object::parse_registered(object, header.keys).unwrap();
    header.require_apart(&o.indices).unwrap();
    let pin = &pin;
    let st = Statement::new(pin, &header, o.bitmap, &o.indices, public, o.ct).unwrap();
    let base = &pin.base;
    let mut tr = Reader::keyed(base.byte, &st.words(), &o.proof);
    tr.words(SALT).unwrap();
    tr.read_root().unwrap();
    let _ = (tr.draw_es(base.n), tr.draw_es(base.form.log_words()));
    tr.read_e().unwrap();
    let points = primes::rounds(&mut tr, base).unwrap();
    let places = rounds::places(&mut tr).unwrap();
    let tree = link::Tree::new(pin, st.slots());
    opening::sample(&mut tr, pin).unwrap();
    let folds = rounds::folds(&mut tr, st).unwrap();
    let (ring, digest, grind) = (&folds.ring, &folds.digest, base.grind_roots);
    let link = link::rounds(&mut tr, tree, grind, ring, digest, run).unwrap();
    let sides = rounds::sides(st, &points, &places, &folds, run).unwrap();
    let block = link::Block {
        ring: &points.ring,
        ring_weights: &sides.ring_weights,
        digest: &points.digest,
        digit_weights: &sides.digit_weights,
        digit_bits: base.digits().bits,
    };
    let verdict = |change: fn(&mut link::Link)| {
        let mut l = link.clone();
        change(&mut l);
        link::check_leaves(run, tree, &l.leaves, block, &l.powers, ring, digest, &sides.weights)
    };
    assert_eq!(verdict(|_| ()), Ok(()));
    assert_eq!(verdict(|l| l.leaves.value += E::ONE), Err(Refusal(Check::Leaves)));
    assert_eq!(verdict(|l| l.powers.twisted += E::ONE), Err(Refusal(Check::TwistEnd)));
    assert_eq!(verdict(|l| l.powers.bits.value += E::ONE), Err(Refusal(Check::ExponentBits)));
    assert_eq!(verdict(|l| l.powers.leaves.1 += E::ONE), Err(Refusal(Check::ExponentLeaves)));
}
