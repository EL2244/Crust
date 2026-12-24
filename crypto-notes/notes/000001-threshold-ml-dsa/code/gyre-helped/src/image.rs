//! The image of a key: what this build makes of the public data. Shares of one key give it away under a build that
//! expands A or orders the NTT slots otherwise. So the last MACs of key generation cover the image, and a stored key
//! holds its hash. Each party forms it itself, by apply, vector, slots_of, sigma, the product in F, inner and against.
//! A build that changes the order, form or places of stored or sent values outside these routines has the same
//! image. Such a change takes another version byte and other labels, and the vectors pin the present forms.
use crate::extension::F11;
use crate::hash::bytes_of;
use crate::key::{E_VALUES, N1, Public, against, inner, sigma, vector};
use crate::keycircuit::slots_of;
use crate::shows::apply;
use alloc::vec::Vec;

/// The values of the elements in order.
fn flat(list: &[F11]) -> Vec<u32> {
    let mut values = Vec::with_capacity(11 * list.len());
    for p in 0..list.len() {
        list[p].push_to(&mut values);
    }
    values
}

/// With u the first 1,280 values of t: the vector V on the first 308 values of t, u and A u, then, with V in place of
/// a key K and u in place of s1, the 256 elements of sigma = K * Sigma by slot, the tag <K, V>, and sigma against
/// the transform of the first polynomial of t. Values take three bytes.
pub fn image(public: &Public) -> Vec<u8> {
    let u = &public.t[..N1];
    let mut all = vector(&public.t[..E_VALUES], u, &apply(&public.stock.a, u));
    let (k, base) = (slots_of(&flat(&all)), sigma(public, u));
    let mut products = Vec::with_capacity(256);
    for p in 0..256 {
        products.push(k[p].times(base[p]));
    }
    let tag = inner(&all, &all);
    all.extend_from_slice(&products);
    all.push(tag);
    all.push(against(&products, &public.t_hat[0]));
    bytes_of(&flat(&all))
}
