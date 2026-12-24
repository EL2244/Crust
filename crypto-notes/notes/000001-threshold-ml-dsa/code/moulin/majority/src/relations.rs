//! The relations that a session opens. A relation is a sum of products of shared values plus a shared value. Parties
//! open it with no test, and keep its factors for one check of all relations at the end.
use moulin_core::field::{Fp, weigh};
use moulin_core::secret::Secret;

use crate::extension::K;
use crate::suite::D;

/// A party's points of all relations so far.
#[derive(Default)]
pub struct Relations {
    x: Secret<Vec<Fp>>,
    y: Secret<Vec<Fp>>,
    /// The count of products in each relation.
    products: Vec<u8>,
    /// The linear part of each relation, less its mask. Once it has opened: the opened value less that.
    rest: Secret<Vec<Fp>>,
    /// The sum of products of the relation that is being written, and their count.
    sum: Secret<[u128; 1]>,
    count: u8,
    /// Zeros in the place of padding, which would take along old bytes of the stack.
    #[cfg(not(lean))]
    _fill: [u8; 15],
    /// The values and the masks of the relations that wait for the next round.
    waiting: Secret<Vec<Fp>>,
    masks: Secret<Vec<Fp>>,
}

impl Relations {
    /// No relation yet, with room for this many products.
    pub fn with_room(products: usize) -> Self {
        let mut relations = Self::default();
        relations.x = Secret::new(Vec::with_capacity(products));
        relations.y = Secret::new(Vec::with_capacity(products));
        relations.rest = Secret::new(Vec::with_capacity(products));
        relations
    }

    /// Adds the product x y to the relation that is being written.
    pub fn product(&mut self, x: Fp, y: Fp) {
        self.x.push(x);
        self.y.push(y);
        self.sum[0] = self.sum[0].wrapping_add(x.times(y));
        self.count += 1;
    }

    /// Ends the relation: its products plus v, less a mask, which is 0 for a value that opens as it is.
    pub fn close(&mut self, v: Fp, mask: Fp) {
        self.waiting.push(Fp::reduce_sum(self.sum[0]) + v - mask);
        self.rest.push(v - mask);
        self.masks.push(mask);
        self.products.push(self.count);
        (self.sum[0], self.count) = (0, 0);
    }

    /// The points of the relations that open next.
    pub fn waiting(&mut self) -> Secret<Vec<Fp>> {
        core::mem::take(&mut self.waiting)
    }

    /// Takes what came back for them: an opened value, or a point of a sharing of it. It gives each mask plus that,
    /// which is a point of the relation's value at the degree of the mask.
    pub fn land(&mut self, back: &[Fp]) -> Secret<Vec<Fp>> {
        let (mut out, first) = (core::mem::take(&mut self.masks), self.rest.len() - back.len());
        for j in 0..back.len() {
            self.rest[first + j] = back[j] - self.rest[first + j];
            out[j] = out[j] + back[j];
        }
        out
    }

    /// The count of relations.
    pub fn len(&self) -> usize {
        self.products.len()
    }

    /// Whether there is none.
    pub fn is_empty(&self) -> bool {
        self.products.is_empty()
    }

    /// Joins all relations into one claim <x, y> = z, where relation j, from 0, weighs first r^j.
    pub fn join(self, first: K, r: K) -> Claim {
        let head = if self.rest.is_empty() { Fp::ZERO } else { self.rest[0] };
        let tail = &self.rest[if self.rest.is_empty() { 0 } else { 1 }..];
        let z = Secret::new([first * (K::of(head) + weigh(r, tail, &[]))]);
        Claim { x: self.x, y: self.y, products: self.products, first, r, tail: Secret::new(Vec::new()), z }
    }
}

/// The claim that the inner product of two vectors is z. An entry of the left vector is a factor times the weight of
/// its relation, and readers form it as they go. Further entries in K follow, and then zeros.
pub struct Claim {
    x: Secret<Vec<Fp>>,
    y: Secret<Vec<Fp>>,
    products: Vec<u8>,
    first: K,
    r: K,
    tail: Secret<Vec<K>>,
    /// The claimed value.
    pub z: Secret<[K; 1]>,
}

/// A place in a claim, with the relation there, the count of its products that are left, and its weight times a scale.
#[derive(Clone, Copy)]
pub struct Reader {
    place: usize,
    relation: usize,
    left: usize,
    weight: K,
    scale: K,
}

impl Claim {
    /// A claim with no entry.
    pub fn empty() -> Self {
        Relations::default().join(K::ZERO, K::ZERO)
    }

    /// The count of entries before the zeros.
    pub fn entries(&self) -> usize {
        self.y.len()
    }

    /// Adds an entry to both vectors.
    pub fn push(&mut self, x: K, y: Fp) {
        self.tail.push(x);
        self.y.push(y);
    }

    /// The matrix by which readers step from one relation to the next.
    pub fn step(&self) -> [[Fp; D]; D] {
        self.r.matrix()
    }

    /// One reader for each scale, at the places start, start + stride and so on.
    pub fn readers(&self, start: usize, stride: usize, scales: &[K]) -> Vec<Reader> {
        let (mut out, mut relation, mut end) = (Vec::with_capacity(scales.len()), 0, 0);
        for j in 0..scales.len() {
            let place = start + stride * j;
            while end <= place && relation < self.products.len() {
                end += self.products[relation] as usize;
                relation += 1;
            }
            let (inside, scale) = (place < end, scales[j]);
            let weight = if inside { scale * self.first * self.r.pow(relation as u64 - 1) } else { K::ZERO };
            out.push(Reader { place, relation, left: if inside { end - place } else { 0 }, weight, scale });
        }
        out
    }

    /// The next entries: the left one times the scale, as an element of K times a value, and the right one.
    #[inline(always)]
    pub fn read(&self, at: &mut Reader, step: &[[Fp; D]; D]) -> (K, Fp, Fp) {
        let place = at.place;
        at.place += 1;
        if place >= self.y.len() {
            return (K::ZERO, Fp::ZERO, Fp::ZERO);
        } else if place >= self.x.len() {
            return (at.scale * self.tail[place - self.x.len()], Fp::ONE, self.y[place]);
        }
        while at.left == 0 {
            at.left = self.products[at.relation] as usize;
            at.weight = at.weight.under(step);
            at.relation += 1;
        }
        at.left -= 1;
        (at.weight, self.x[place], self.y[place])
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn relations_have_no_padding_to_wipe() {
        let r = super::Relations::default();
        let small = size_of_val(&r.sum) + size_of_val(&r.count) + size_of_val(&r._fill);
        assert_eq!(size_of_val(&r), 6 * size_of_val(&r.x) + small);
    }
}
