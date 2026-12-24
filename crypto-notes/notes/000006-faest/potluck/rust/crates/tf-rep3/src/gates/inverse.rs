//! Inversion in the AES field, in four rounds of 4, 2, 4 and 8 bits.

use crate::check::shamir;
use crate::ring::{Buffers, Ring};
use crate::{NEXT, PREV};
use tf_check::gates::inverse::*;
use tf_check::tower::{add, linear, mul, part};
use tf_check::{Transcript, Vector};
use tf_mpc::{Result, Shared};

/// See [`Abb::gf256_inverse`](tf_mpc::Abb::gf256_inverse).
pub fn evaluate(
    ring: &mut Ring,
    [odd, even]: &mut [Buffers; 2],
    transcript: &mut Transcript,
    bytes: &Shared,
) -> Result<Shared> {
    assert_eq!(bytes.rows(), 8);
    let (lanes, bytes) = (bytes.lanes(), bytes.planes());
    let mut layer = transcript.add(&GATE, lanes);

    // The first two rounds give a norm. The product inside it is the norm plus the squares.
    let [prev, next] = ring.reshare::<4>(odd, lanes, |i| {
        let prev = linear(CONJUGATE_BYTE, Vector::load_rows(&bytes[PREV], 0, i));
        let next = linear(CONJUGATE_BYTE, Vector::load_rows(&bytes[NEXT], 0, i));
        let (pair, squares) = (shamir(prev, next), linear(OUTER_SQUARES, prev));
        let (a, b) = (part(pair, 0), part(pair, 4));
        *layer.wire::<4>(i, A) = a;
        *layer.wire(i, B) = b;
        *layer.wire(i, AB) = shamir(squares, linear(OUTER_SQUARES, next));
        add(mul(a, b), squares)
    })?;
    let [prev, next] = ring.reshare::<2>(even, lanes, |i| {
        *layer.wire(i, AB) = add(*layer.wire(i, AB), shamir(prev[i], next[i]));
        let (prev, next) = (linear(CONJUGATE_NORM, prev[i]), linear(CONJUGATE_NORM, next[i]));
        let (pair, squares) = (shamir(prev, next), linear(INNER_SQUARES, prev));
        let (c, d) = (part(pair, 0), part(pair, 2));
        *layer.wire::<2>(i, C) = c;
        *layer.wire(i, D) = d;
        *layer.wire(i, CD) = shamir(squares, linear(INNER_SQUARES, next));
        add(mul(c, d), squares)
    })?;
    let [prev, next] = ring.reshare(odd, lanes, |i| {
        *layer.wire(i, CD) = add(*layer.wire(i, CD), shamir(prev[i], next[i]));
        let s = shamir::<2>(linear(INVERT, prev[i]), linear(INVERT, next[i]));
        *layer.wire(i, S) = s;
        let ([c0, c1], [d0, d1]) = (*layer.wire(i, C), *layer.wire(i, D));
        mul(s, [c0, c1, d0, d1])
    })?;
    let [prev, next] = ring.reshare(even, lanes, |i| {
        let t = shamir(prev[i], next[i]);
        *layer.wire(i, T) = t;
        let ([a0, a1, a2, a3], [b0, b1, b2, b3]) = (*layer.wire(i, A), *layer.wire(i, B));
        mul(t, [a0, a1, a2, a3, b0, b1, b2, b3])
    })?;

    let mut inverses = Shared::zero(2, 8, lanes);
    let planes = inverses.planes_mut();
    for i in 0..prev.len() {
        let pair = shamir(prev[i], next[i]);
        *layer.wire::<4>(i, TA) = part(pair, 0);
        *layer.wire::<4>(i, TB) = part(pair, 4);
        Vector::store_rows::<8>(&mut planes[PREV], 0, i, linear(TO_BYTE, prev[i]));
        Vector::store_rows::<8>(&mut planes[NEXT], 0, i, linear(TO_BYTE, next[i]));
    }
    planes.iter_mut().for_each(|plane| plane.clear_padding());
    Ok(inverses)
}
