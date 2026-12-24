//! What the host of a party does when stored keys change or requests meet.
use nunatak_stateless::keygen;
use nunatak_stateless::party::Party;

/// The host drops its signer and builds a new one (specs/nunatak-stateless.md, section 14.1, duty 5).
pub fn new_keys(signer: &mut Party, stored: &[u8]) {
    *signer = Party::decode(stored).expect("stored keys");
}

/// A second process on the same store is not told of the change. Its signer holds its keys by value.
pub fn second_process(signer: &mut Party, stored: &[u8]) {
    let _ = (signer, stored);
}

/// Two requests of key generation come at once. The host takes one call at a time (duty 3).
pub fn at_once(maker: &mut keygen::Party, first: &[u8], second: &[u8]) -> [Vec<u8>; 2] {
    [maker.answer(first).expect("a reply"), maker.answer(second).expect("a reply")]
}

/// A delivery and a request come at once, and the host takes the delivery first. It gives the reply to the request.
pub fn delivery_at_once(maker: &mut keygen::Party, delivery: &[u8], request: &[u8]) -> Vec<u8> {
    maker.finish(delivery).expect("the end");
    maker.answer(request).expect("a reply")
}
