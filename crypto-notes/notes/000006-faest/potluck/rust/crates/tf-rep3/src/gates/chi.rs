//! The chi step of Keccak, in one round of five bits.

use crate::check::shamir;
use crate::ring::{Buffers, Ring};
use crate::{NEXT, PREV};
use tf_check::gates::chi::*;
use tf_check::tower::part;
use tf_check::{Transcript, Vector};
use tf_mpc::{Result, Shared};

/// See [`Abb::chi`](tf_mpc::Abb::chi).
pub fn evaluate(
    ring: &mut Ring,
    buffers: &mut Buffers,
    transcript: &mut Transcript,
    rows: &Shared,
) -> Result<Shared> {
    assert_eq!(rows.rows(), 5);
    let (lanes, rows) = (rows.lanes(), rows.planes());
    let mut layer = transcript.add(&GATE, lanes);

    // Row j of the message is x[j] & x[j + 1].
    let ands = ring.reshare(buffers, lanes, |i| {
        let (prev, next) =
            (Vector::load_rows::<5>(&rows[PREV], 0, i), Vector::load_rows::<5>(&rows[NEXT], 0, i));
        let mut additive = [Vector::ZERO; 5];
        for j in 0..5 {
            *layer.wire(i, GATE.operands[j]) = shamir([prev[j], Vector::ZERO], [next[j], Vector::ZERO]);
            additive[j] = ((prev[j] ^ next[j]) & prev[(j + 1) % 5]) ^ (prev[j] & next[(j + 1) % 5]);
        }
        additive
    })?;

    let mut output = Shared::zero(2, 5, lanes);
    let planes = output.planes_mut();
    for i in 0..ands[PREV].len() {
        *layer.wire::<4>(i, FOUR) = shamir(part(ands[PREV][i], 0), part(ands[NEXT][i], 0));
        *layer.wire::<2>(i, FIFTH) = shamir(part(ands[PREV][i], 4), part(ands[NEXT][i], 4));
        for plane in [PREV, NEXT] {
            let x = Vector::load_rows::<5>(&rows[plane], 0, i);
            let mut sum = x;
            for j in 0..5 {
                sum[j] ^= x[(j + 2) % 5] ^ ands[plane][i][(j + 1) % 5];
            }
            Vector::store_rows(&mut planes[plane], 0, i, sum);
        }
    }
    planes.iter_mut().for_each(|plane| plane.clear_padding());
    Ok(output)
}
