//! The switching keys: their shapes, and the derivation of those that the table leaves out.
//!
//! The circuit uses 22 switching keys. A table holds eight: five that the circuit uses as they are, and three
//! sources. Each party derives the other 17 from these in public. A Galois key for a power of a map is the
//! image of a public constant under the key of the map, taken as many times as the power says. The lower key
//! for relinearization comes from the higher one in the same way. A derived key has at most twice the error
//! of a stored one.
use crate::bgv::{Automorphism, Ciphertext, Context, Halves, PRIMES, SwitchingKey, zeros};
use crate::kernel::product;
use crate::noise::KEY_BOUNDS;
use crate::parallel::*;

/// The shape of a switching key.
pub struct Shape {
    /// The automorphism [e, a, b, c] sends X to X^e, and zeta_5, zeta_7 and zeta_11 to their powers 2^a, 3^b
    /// and 2^c. A key with no map relinearizes or switches to the opening key.
    pub map: Option<[usize; 4]>,
    /// The count of chain primes that the key covers.
    pub level: usize,
    /// The count of special primes that it holds.
    pub special: usize,
    /// The first limb of each digit of the decomposition.
    pub starts: &'static [usize],
}

const fn shape(map: Option<[usize; 4]>, level: usize, special: usize, starts: &'static [usize]) -> Shape {
    Shape { map, level, special, starts }
}

const BY_FIVE: &[usize] = &[0, 5, 10, 15, 20, 25];
const BY_FOUR: &[usize] = &[0, 4, 8];
const BY_THREE: &[usize] = &[0, 3, 6];

/// The shapes of all keys, at the places that the constants below name.
pub const SHAPES: [Shape; 25] = [
    shape(None, 29, 5, BY_FIVE),
    shape(None, 18, 5, &[0, 5, 9, 13]),
    shape(None, 6, 2, &[0, 1, 2, 3, 4, 5]),
    shape(Some([449, 0, 0, 0]), 29, 5, BY_FIVE),
    shape(Some([257, 2, 3, 5]), 29, 5, BY_FIVE),
    shape(Some([129, 0, 0, 0]), 12, 5, BY_FOUR),
    shape(Some([5, 0, 0, 0]), 14, 5, &[0, 4, 8, 11]),
    shape(Some([25, 0, 0, 0]), 13, 5, &[0, 4, 8, 11]),
    shape(Some([113, 0, 0, 0]), 12, 5, BY_FOUR),
    shape(Some([481, 0, 0, 0]), 12, 5, BY_FOUR),
    shape(Some([449, 0, 0, 0]), 12, 5, BY_FOUR),
    shape(Some([385, 0, 0, 0]), 12, 5, BY_FOUR),
    shape(Some([257, 0, 0, 0]), 12, 5, BY_FOUR),
    shape(Some([511, 0, 0, 0]), 12, 5, BY_FOUR),
    shape(Some([1, 2, 0, 0]), 9, 4, BY_THREE),
    shape(Some([1, 0, 0, 1]), 9, 4, BY_THREE),
    shape(Some([1, 0, 0, 2]), 9, 4, BY_THREE),
    shape(Some([1, 0, 0, 3]), 9, 4, BY_THREE),
    shape(Some([1, 0, 0, 4]), 9, 4, BY_THREE),
    shape(Some([1, 0, 0, 5]), 9, 4, BY_THREE),
    shape(Some([1, 0, 2, 0]), 16, 5, &[0, 4, 8, 12]),
    shape(Some([1, 0, 4, 0]), 16, 5, &[0, 4, 8, 12]),
    shape(Some([5, 0, 0, 0]), 29, 5, &[0, 4, 8, 12, 16, 20, 25]),
    shape(Some([1, 0, 0, 1]), 18, 5, &[0, 9]),
    shape(Some([511, 0, 2, 0]), 27, 5, &[0, 9, 17]),
];

/// Relinearization at all levels, and a smaller key for the levels up to 18.
pub const RELINEARIZE: usize = 0;
pub const RELINEARIZE_LOW: usize = 1;
/// From the main key to the opening key.
pub const TO_OPENING: usize = 2;
/// The rotation by 16 slots at the top level, which the generator's inner products use.
pub const ROTATE_16_TOP: usize = 3;
/// The map y -> y^769, which conjugates each slot.
pub const FROBENIUS: usize = 4;
/// The rotation by 96 slots.
pub const ROTATE_96: usize = 5;
/// ROTATE + k, for k below 7, is X -> X^(5^(2^k)). It rotates both cycles of 128 slots of a row by 2^k.
pub const ROTATE: usize = 6;
/// X -> X^-1 swaps the two cycles of a row, and zeta_5 -> zeta_5^-1 swaps the places q and q + 10. Both
/// follow the rotations in this list, since the mixer walks all nine maps in turn.
pub const INVERT_X: usize = ROTATE + 7;
pub const INVERT_ZETA5: usize = ROTATE + 8;
/// SHIFT_ZETA11 + i - 1, for i from 1 to 5, moves the places of each group of ten by i.
pub const SHIFT_ZETA11: usize = 15;
/// NEXT_COSET and NEXT_COSET + 1 read the coset one and two places on.
pub const NEXT_COSET: usize = 20;
/// The three sources serve the loading of a table alone. The first also derives the rotations of the seed
/// rows.
pub const ROTATE_SOURCE: usize = 22;
pub const ZETA11_SOURCE: usize = 23;
pub const INVERT_SOURCE: usize = 24;

/// How one key is derived.
#[derive(Clone, Copy)]
pub struct Derivation {
    /// The key to form, and the stored key from which it comes.
    pub key: usize,
    pub source: usize,
    /// How many times the source is applied.
    pub steps: usize,
    /// The level at which the steps run. The primes between the key's level and this one are divided out at
    /// the end, and with them the noise of the steps. The bound on a derived key's error rests on these
    /// levels.
    pub level: usize,
}

const fn from(key: usize, source: usize, steps: usize, level: usize) -> Derivation {
    Derivation { key, source, steps, level }
}

/// The 17 derived keys.
pub const DERIVED: [Derivation; 17] = [
    from(RELINEARIZE_LOW, RELINEARIZE, 1, 25),
    from(ROTATE_96, ROTATE_16_TOP, 6, 18),
    from(ROTATE, ROTATE_SOURCE, 1, 20),
    from(ROTATE + 1, ROTATE_SOURCE, 2, 19),
    from(ROTATE + 2, ROTATE_SOURCE, 4, 18),
    from(ROTATE + 3, ROTATE_SOURCE, 8, 18),
    from(ROTATE + 4, ROTATE_16_TOP, 1, 18),
    from(ROTATE + 5, ROTATE_16_TOP, 2, 18),
    from(ROTATE + 6, ROTATE_16_TOP, 4, 18),
    from(INVERT_X, INVERT_SOURCE, 3, 22),
    from(SHIFT_ZETA11, ZETA11_SOURCE, 1, 18),
    from(SHIFT_ZETA11 + 1, ZETA11_SOURCE, 2, 18),
    from(SHIFT_ZETA11 + 2, ZETA11_SOURCE, 3, 18),
    from(SHIFT_ZETA11 + 3, ZETA11_SOURCE, 4, 18),
    from(SHIFT_ZETA11 + 4, ZETA11_SOURCE, 5, 18),
    from(NEXT_COSET, INVERT_SOURCE, 4, 27),
    from(NEXT_COSET + 1, INVERT_SOURCE, 2, 27),
];

/// All keys, with no rows yet.
pub fn empty_keys() -> Vec<SwitchingKey> {
    let key = |(at, shape): (usize, &Shape)| SwitchingKey {
        to_opening: at == TO_OPENING,
        map: shape.map.map(|map| Box::new(Automorphism::new(map))),
        level: shape.level,
        special: shape.special,
        starts: shape.starts,
        error: if DERIVED.iter().any(|d| d.key == at) { KEY_BOUNDS.derived } else { KEY_BOUNDS.row },
        rows: vec![],
    };
    SHAPES.iter().enumerate().map(key).collect()
}

/// The rows of keys of one level that share a source and a working level, each with the place of its key.
///
/// A row for the digit g starts as the public pair (0, M g). Here M is the product of the primes from the
/// key's level up to the working level, and g is 1 modulo the primes of the digit and 0 modulo the others.
/// Its phase is M g times the main key. Each step applies the source's map to that phase, and the
/// relinearization key multiplies it by the main key instead.
fn derive_group(cx: &Context, keys: &[SwitchingKey], group: &[Derivation]) -> Vec<(usize, Halves)> {
    let (source, work) = (&keys[group[0].source], group[0].level);
    let (level, special) = (keys[group[0].key].level, keys[group[0].key].special);
    let steps = group.iter().map(|d| d.steps).max().expect("a group has a key");
    let walk = |digit: &Vec<usize>| {
        let mut ct = Ciphertext { c: zeros(work), level: work, factor: 1, e: 1, bound: None };
        for (i, limb) in ct.c[1].iter_mut().enumerate() {
            if digit.contains(&i) {
                // A constant has one value in all slots, which carry the kernel's Montgomery factor.
                let factors = PRIMES[level..work].iter().copied().chain([cx.kernels[i].r()]);
                limb.fill(product(factors, PRIMES[i]) as u32);
            }
        }
        let mut rows = vec![];
        for step in 1..=steps {
            ct = cx.apply(&ct, source);
            for derived in group.iter().filter(|d| d.steps == step) {
                rows.push((derived.key, cx.key_row(&ct, level, special)));
            }
        }
        rows
    };
    keys[group[0].key].digits(level).par_iter().flat_map_iter(walk).collect()
}

/// Derives the keys that the table leaves out, then drops the rows of the three keys that are sources alone.
pub fn derive(cx: &Context, keys: &mut [SwitchingKey]) {
    let shared = |d: &Derivation| (d.source, d.level, SHAPES[d.key].level);
    let mut all = DERIVED;
    all.sort_by_key(shared);
    for group in all.chunk_by(|a, b| shared(a) == shared(b)) {
        for (key, row) in derive_group(cx, keys, group) {
            let number = keys[key].rows.len();
            cx.put_row(&mut keys[key], number, row);
        }
    }
    for source in &mut keys[ROTATE_SOURCE..] {
        source.rows = vec![];
    }
}

#[cfg(test)]
mod listed;
#[cfg(test)]
mod tests;
