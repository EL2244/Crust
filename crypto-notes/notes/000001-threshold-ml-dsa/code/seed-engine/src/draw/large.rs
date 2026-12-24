//! Regions of residues modulo the large prime, over all sets and at the point 0.
use super::Part;
use super::parts;
use super::run_end;
use super::spread;
use crate::Set;
use crate::ext::Sink;
use crate::keys::Keys;
use crate::keys::Long;
use crate::lanes;
use crate::large;
use crate::long;
use crate::long::Kappa;
use crate::long::Reader;
use crate::program::Plan;
use crate::program::Ring;
use crate::store::Data;
use crate::store::Store;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The sets whose products under 2^113 are added before a reduction.
const SPAN: usize = if cfg!(any(test, feature = "lab")) { 2 } else { MOST };
const MOST: usize = 1 << 14;
const _: () = assert!((MOST as u128) < u128::MAX / (u64::MAX as u128 * large::P as u128));

/// Room for the strings of a stream.
struct Strings(Zeroizing<Vec<u64>>);

impl Sink for Strings {
    #[inline(always)]
    fn take(&mut self, at: usize, bytes: &[u8]) {
        let to = &mut self.0[2 * at..][..bytes.len() / 8];
        for i in 0..to.len() {
            to[i] = lanes::word(bytes, i);
        }
    }
}

/// The product of the factors of the members of a set.
fn product(factors: &[u64], set: Set) -> u64 {
    let (mut left, mut weight) = (set, 1);
    while left != 0 {
        weight = large::mul(weight, factors[left.trailing_zeros() as usize]);
        left &= left - 1;
    }
    weight
}

/// phi_U of this holder for all held sets.
fn weights(keys: &Keys) -> Vec<u64> {
    let (mut factors, mut out) = (Vec::new(), Vec::with_capacity(keys.sets.len()));
    for u in 0..keys.terms.n {
        factors.push(large::phi(1 << u, keys.me));
    }
    for at in 0..keys.sets.len() {
        out.push(product(&factors, keys.sets[at]));
    }
    out
}

/// Puts spares in the place of refused strings. The first string starts at this block.
#[inline(always)]
fn mend(long: Long, key: &Kappa, block: usize, x: &mut [u64]) {
    let mut over = 0;
    for i in 0..x.len() {
        over |= x[i] & !x[i].wrapping_sub(large::ROOM);
    }
    for i in 0..if ct::open(over >> 63) == 1 { x.len() } else { 0 } {
        if ct::open(x[i] >= large::ROOM) {
            x[i] = long::spare_under(long, key, 4 * block + 2 * i, large::ROOM);
        }
    }
}

#[inline(always)]
fn add(sums: &mut [u128], x: &[u64], weight: u64) {
    for i in 0..x.len() {
        sums[i] = sums[i].wrapping_add((x[i] as u128).wrapping_mul(weight as u128));
    }
}

fn shorten(sums: &mut [u128]) {
    for i in 0..sums.len() {
        sums[i] = large::reduce_long(sums[i]) as u128;
    }
}

fn reduce(x: &mut [u64], sums: &[u128]) {
    for i in 0..x.len() {
        x[i] = large::reduce_long(sums[i]);
    }
}

/// The points of a run of blocks, which x holds after the call.
fn run(
    long: Long,
    (streams, weights): (&[Kappa], &[u64]),
    (first, blocks): (usize, usize),
    reader: &mut Reader,
    x: &mut Strings,
    sums: &mut [u128],
) {
    let count = 2 * blocks;
    sums.fill(0);
    for at in 0..streams.len() {
        reader.pour(&streams[at], first, blocks, x);
        mend(long, &streams[at], first, &mut x.0[..count]);
        add(sums, &x.0[..count], weights[at]);
        if (at + 1).is_multiple_of(SPAN) {
            shorten(&mut sums[..count]);
        }
    }
    reduce(&mut x.0[..count], sums);
}

/// Hands a part to the store.
fn put(plan: &Plan, mut p: Part<u64>, store: &mut Store) {
    if plan.nodes[p.wire].ring == Ring::Large6 {
        store.points[p.wire] = Data::Large(large::elements(&p.points));
        p.points.zeroize();
    } else {
        store.points[p.wire] = Data::Wide(p.points);
    }
}

/// Draws region r.
pub fn draw(
    keys: &Keys,
    plan: &Plan,
    (r, wires): (usize, &[usize]),
    streams: &[Kappa],
    reader: &mut Reader,
    store: &mut Store,
) {
    let (region, weights, chunk) = (&plan.regions[r], weights(keys), reader.chunk(true));
    let (blocks, mut from, mut next) = (region.len.div_ceil(2), 0, 0);
    let room = 2 * if blocks < chunk { blocks } else { chunk };
    let (mut x, mut sums) = (Strings(Zeroizing::new(vec![0; room])), Zeroizing::new(vec![0u128; room]));
    let mut all = parts(plan, wires, false, 1, false);
    while from < blocks {
        let to = run_end(chunk, region, from, blocks);
        let at = (region.start + from, to - from);
        run(keys.terms.long, (streams, &weights), at, reader, &mut x, &mut sums);
        next = spread(&mut all, next, &x.0, (1, room), 2 * from, 2 * (to - from));
        from = to;
    }
    while let Some(p) = all.pop() {
        put(plan, p, store);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Products of 2^17 sets under the largest weight pass 2^128 unless they are reduced on the way.
    #[test]
    fn sums_over_many_sets_are_shortened() {
        let key = |i: u32| core::array::from_fn(|b| (i >> (8 * (b % 3))) as u8);
        let streams: Vec<Kappa> = (0..1 << 17).map(key).collect();
        let (mut reader, mut x, mut want) =
            (Reader::new(Long::Aes), Strings(Zeroizing::new(vec![0; 2])), [0; 2]);
        for stream in &streams {
            run(Long::Aes, (&[*stream], &[1]), (3, 1), &mut reader, &mut x, &mut [0; 2]);
            want = [large::sub(want[0], x.0[0]), large::sub(want[1], x.0[1])];
        }
        run(Long::Aes, (&streams, &vec![large::P - 1; 1 << 17]), (3, 1), &mut reader, &mut x, &mut [0; 2]);
        assert_eq!(x.0[..], want);
    }
}
