//! The last check of the link with no digest, which no changed byte reaches first.
#![cfg(feature = "gf128")]
include!("kit/name.rs");
mod kit;
use flat_verify::object::Object;
use flat_verify::statement::{Hashed, Statement};
use flat_verify::transcript::Reader;
use flat_verify::{Check, Messages, Refusal, Serial, e::E, link, primes};
use kit::*;
#[test]
fn the_leaves_with_no_digest() {
    let v = published(SETS[4]);
    let Verifier::Held(kind, held) = &v.verifier;
    let o = Object::parse(*kind, &v.object, held.keys().len()).unwrap();
    let h = Hashed::new(&Serial, &o.pin, held, &o.indices, Messages::One(&v.message), o.w1, o.ct).unwrap();
    let st = Statement::new(&o.pin, held, o.bitmap, &o.indices, o.w1, o.ct, &h);
    let mut tr = Reader::over(o.pin.byte, &st.words(), o.pin.nonce_bits(), &o.proof).unwrap();
    tr.words(1).unwrap();
    tr.first().unwrap();
    let p = primes::rounds(&mut tr, &o.pin).unwrap();
    let shape = link::Shape::new(&o.pin, st.slots());
    let mut l = link::rounds(&mut tr, shape, o.pin.grind_roots, &p.ring, &p.digest, &Serial).unwrap();
    let s = primes::sides(st, &p, &Serial).unwrap();
    let verdict = |l: &link::Link| {
        link::check_leaves(
            &Serial,
            o.pin.form,
            shape,
            &l.leaves,
            &p.ring,
            &s.ring_weights,
            &p.digest,
            &s.digit_weights,
        )
    };
    assert_eq!(verdict(&l), Ok(()));
    l.leaves.value += E::ONE;
    assert_eq!(verdict(&l), Err(Refusal(Check::Leaves)));
}
