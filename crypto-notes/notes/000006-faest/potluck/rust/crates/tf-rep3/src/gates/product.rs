//! Plain products (Araki, Furukawa, Lindell, Nof and Ohara, CCS 2016).

use crate::check::{shamir, shamir_elements};
use crate::ring::Ring;
use crate::{NEXT, PREV};
use tf_check::gates::product::*;
use tf_check::tower::{Sliced, add, linear, mul};
use tf_check::{Transcript, Vector};
use tf_core::BitMatrix;
use tf_mpc::{Field, Product, Result, Shared};
use tf_net::cheat;

/// See [`Abb::mul`](tf_mpc::Abb::mul).
pub fn evaluate(ring: &mut Ring, transcript: &mut Transcript, products: &[Product]) -> Result<Vec<Shared>> {
    let mut sent = Vec::new();
    for product in products {
        let share = own_share(ring, product);
        ring.send_matrix(&share)?;
        sent.push(share);
    }
    let finish = |(product, own): (&Product, BitMatrix)| {
        let received = ring.recv_matrix(ring.next(), own.rows(), own.lanes())?;
        let result = Shared::from_planes(vec![own, received]);
        record(transcript, product, &result);
        Ok(result)
    };
    products.iter().zip(sent).map(finish).collect()
}

/// See [`Abb::mul_masked`](tf_mpc::Abb::mul_masked).
pub fn evaluate_masked(
    ring: &mut Ring,
    transcript: &mut Transcript,
    checked: bool,
    product: &Product,
    mask: &Shared,
) -> Result<BitMatrix> {
    let own = own_share(ring, product);
    let [revealed, from_next] = ring.publish(own.clone() ^ &mask.planes()[PREV], checked)?;
    record(transcript, product, &Shared::from_planes(vec![own, from_next ^ &mask.planes()[NEXT]]));
    Ok(revealed)
}

/// Party `i`'s share `x_i y_i + x_i y_(i+1) + x_(i+1) y_i` of a product, plus a share of zero.
fn own_share(ring: &mut Ring, &Product { field, scalar, vector }: &Product) -> BitMatrix {
    let (rows, lanes) = (vector.rows(), vector.lanes());
    assert!(
        scalar.rows() == field.degree() && rows.is_multiple_of(field.degree()) && scalar.lanes() == lanes
    );
    let [prev, next] =
        [PREV, NEXT].map(|side| ring.pad_matrix(side, rows, lanes, "rep3: the pad of a product"));
    let mut share = prev ^ &next;
    for first in (0..rows).step_by(4) {
        for i in 0..lanes.div_ceil(Vector::LANES) {
            let (x, y) = (load(field, scalar, 0, i), load(field, vector, first, i));
            let terms = add(mul(x[PREV], add(y[PREV], y[NEXT])), mul(x[NEXT], y[PREV]));
            let terms = if field == Field::Gf16 { linear(FROM_TOWER, terms) } else { terms };
            let masked = add(terms, Vector::load_rows(&share, first, i));
            Vector::store_rows(&mut share, first, i, masked);
        }
    }
    cheat::point_words("product share", share.words_mut());
    share.clear_padding();
    share
}

/// Records the claim that `result` is the product.
fn record(transcript: &mut Transcript, &Product { field, scalar, vector }: &Product, result: &Shared) {
    for first in (0..vector.rows()).step_by(4) {
        let mut layer = transcript.add(&GATE, vector.lanes());
        for i in 0..vector.lanes().div_ceil(Vector::LANES) {
            for (wire, value, first) in [(X, scalar, 0), (Y, vector, first), (Z, result, first)] {
                let [prev, next] = load(field, value, first, i);
                *layer.wire(i, wire) = shamir(prev, next);
            }
        }
    }
}

/// Both shares of up to four rows from `first` on, in the basis of the tower.
#[inline(always)]
fn load(field: Field, value: &Shared, first: usize, index: usize) -> [Sliced; 2] {
    let prev = Vector::load_rows(&value.planes()[PREV], first, index);
    let next = Vector::load_rows(&value.planes()[NEXT], first, index);
    if field == Field::Gf16 { [linear(TO_TOWER, prev), linear(TO_TOWER, next)] } else { [prev, next] }
}

/// See [`Abb::gf128_mul`](tf_mpc::Abb::gf128_mul).
pub fn evaluate_large(
    ring: &mut Ring,
    transcript: &mut Transcript,
    x: &Shared,
    y: &Shared,
) -> Result<Shared> {
    assert_eq!(x.rows(), y.rows());
    let [x, y] =
        [x, y].map(|value| shamir_elements(&[PREV, NEXT].map(|plane| value.planes()[plane].to_elements())));
    let result = ring.reshare_elements("product share", x.iter().zip(&y).map(|(&x, &y)| x * y).collect())?;
    let z = shamir_elements(&result);
    transcript.large_products.extend((0..z.len()).map(|i| [x[i], y[i], z[i]]));
    Ok(Shared::from_planes(result.iter().map(|plane| BitMatrix::from_elements(plane)).collect()))
}
