//! How the entries of a ring lie in blocks.
use crate::base::Ring;
use crate::program::Kind;
use crate::program::Plan;

/// The most entries that the first level may leave from groups. Above it they stay groups for a second level.
const SPREAD: usize = 1024;

/// The counts of a ring.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Layout {
    /// The most lanes of a group of products.
    pub width: usize,
    /// The entries of stars.
    pub stars: usize,
    /// The levels through which groups stay groups, 1 or 2, and the groups of a block in the last of them.
    pub stay: usize,
    pub each: usize,
    pub blocks: Vec<usize>,
}

/// The fewest block counts up to 8 whose product reaches n, as even as they go.
fn least(n: usize) -> Vec<usize> {
    let (mut levels, mut reach) = (0, 1);
    while reach < n {
        (levels, reach) = (levels + 1, 8 * reach);
    }
    let mut out = vec![8; levels];
    let mut again = true;
    while again {
        again = false;
        for i in 0..levels {
            if out[i] > 2 && reach / out[i] * (out[i] - 1) >= n {
                (reach, again) = (reach / out[i] * (out[i] - 1), true);
                out[i] -= 1;
            }
        }
    }
    out
}

impl Layout {
    pub fn of(plan: &Plan, ring: Ring) -> Layout {
        let (mut groups, mut width, mut stars) = (0, 0, 0);
        for i in 0..plan.steps.len() {
            let (step, mut products) = (&plan.steps[i], 0);
            let lift = matches!(step.kind, Kind::Lift { .. });
            if ring == if lift { Ring::Bit } else { step.ring } {
                products += step.form.products.len();
                if let Some(star) = step.form.star {
                    stars += step.count * star.runs;
                }
            }
            if lift && ring == step.ring {
                products += 2;
            }
            if products > 0 {
                groups += products * step.count.div_ceil(ring.degree());
                width = width.max(step.count.min(ring.degree()));
            }
        }
        let stay = 1 + (groups.div_ceil(8) * width > SPREAD) as usize;
        let mut blocks = vec![(groups.max(stars) + 1).clamp(3, 8); stay];
        let each = groups.div_ceil(if stay == 2 { 64 } else { blocks[0] });
        let mut left = 1 + stars.div_ceil(blocks[0]);
        if stay == 2 {
            blocks[1] = groups.div_ceil(8 * each).max(2);
            left = left.div_ceil(blocks[1]);
        }
        blocks.extend_from_slice(&least(left + each * width));
        Layout { width, stars, stay, each, blocks }
    }
}
