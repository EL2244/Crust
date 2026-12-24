//! The test on spare lots at degree e. The seeds fix the values at the slots, so the sums of the parties lie on a
//! polynomial with f free values.
use crate::Digest;
use crate::decode::{evaluate, nearest};
use crate::prepare::label;
use crate::prepare::shape::{Group, LEAF_LEN, SPOT_TESTS, Shape};
use crate::prepare::values::{score, weight_count};
use mldsa::ring::{mul, sub};
use range_keys::share::{inner, inverse, lagrange};
use range_keys::wire::get_values;

/// The weights for the spares of one dealer.
pub fn weights(group: &Group, shape: &Shape, deal: &Digest, dealer: u8) -> Vec<u32> {
    label::spot(deal, dealer, SPOT_TESTS * weight_count(group.width() * shape.spares(), group.width()))
}

/// Appends the sums over the values of the spares, which stand one after the other.
pub fn sums(group: &Group, values: &[u32], weights: &[u32], out: &mut Vec<u32>) {
    for r in 0..SPOT_TESTS {
        out.push(score(values, group.width(), &weights[weight_count(values.len(), group.width()) * r..]));
    }
}

/// The values of the listed lots, one after the other.
pub fn gather(group: &Group, high: &[u32], lots: &[usize]) -> Vec<u32> {
    let mut out = Vec::with_capacity(group.width() * lots.len());
    for j in 0..lots.len() {
        out.extend_from_slice(&high[group.width() * lots[j]..group.width() * (lots[j] + 1)]);
    }
    out
}

/// For each party, the weights from the slots to its point, and the inverse of the product of its gaps to the slots.
pub struct Slots {
    weights: Vec<Vec<u32>>,
    scale: Vec<u32>,
}

impl Slots {
    /// The constants of a group.
    pub fn new(group: &Group) -> Slots {
        let slots = &group.high_base(1)[..group.setting.slots];
        let mut out = Slots { weights: Vec::new(), scale: Vec::new() };
        for l in 1..group.setting.n as u32 + 1 {
            let mut gaps = 1;
            for s in 0..slots.len() {
                gaps = mul(gaps, sub(l, slots[s]));
            }
            out.weights.push(lagrange(slots, l));
            out.scale.push(inverse(gaps));
        }
        out
    }

    /// Clears the marks of the points that miss the nearest polynomial with these values at the slots, or all marks
    /// if there is none.
    pub fn sift(&self, group: &Group, x: &[u32], y: &[u32], slots: &[u32], fits: &mut [bool]) {
        let mut rest = Vec::new();
        for j in 0..x.len() {
            let l = x[j] as usize - 1;
            rest.push(mul(sub(y[j], inner(slots, &self.weights[l])), self.scale[l]));
        }
        let found = nearest(&group.setting, x, &rest, group.setting.f - 1);
        for j in 0..x.len() {
            match &found {
                Some(p) => fits[j] = fits[j] && evaluate(p, x[j]) == rest[j],
                None => fits[j] = false,
            }
        }
    }
}

/// The points that a showing holds, if its leaves give the root and each spare gives its leaf.
pub fn shown(
    group: &Group,
    shape: &Shape,
    pair: &[u8],
    root: &[u8],
    spare: &[usize],
    showing: &[u8],
) -> Option<Vec<u32>> {
    let head = LEAF_LEN * shape.lots(group);
    let each = 32 + group.setting.share_len();
    let mut good = label::root(&showing[..head]) == root;
    let mut points = Vec::new();
    for j in 0..spare.len() {
        let part = &showing[head + each * j..head + each * (j + 1)];
        good = good && label::leaf(pair, part)[..] == showing[LEAF_LEN * spare[j]..LEAF_LEN * (spare[j] + 1)];
        match get_values(&part[32..], group.width()) {
            Ok(values) => points.extend_from_slice(&values),
            Err(_) => good = false,
        }
    }
    if good { Some(points) } else { None }
}
