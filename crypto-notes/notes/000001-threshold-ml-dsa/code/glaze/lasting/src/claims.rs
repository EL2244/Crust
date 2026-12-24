//! The lanes of the late check and the claims of a call.
use crate::check::Claim;
use crate::layout::Layout;
use crate::pairs::draw_p;
use crate::program::{Record, formulas};
use mldsa::keccak::Xof;
use moulin_core::field::Fp;
use moulin_core::secret::Secret;

/// Lanes of weights in a group of spare slots, in both kinds of proof.
pub const LANES: usize = 5;
/// A number that is no square modulo P.
const SEVEN: Fp = Fp::from_i64(7);

/// The weight of spare slot i of a lane.
pub(crate) fn weight(layout: &Layout, i: usize) -> Fp {
    if i < layout.sevens() { SEVEN } else { Fp::ONE }
}

/// One lane. Its lists run over the sources and then the masks of the coin.
struct Lane {
    /// sc_s.
    scale: Vec<Fp>,
    /// pl(s).
    place: Vec<usize>,
    /// The factors of Lf on these slots and on u, and its constant.
    linear: Vec<Fp>,
    constant: Fp,
}

/// The five lanes of a call, which are public.
pub struct Lanes {
    coin: usize,
    group: usize,
    /// The first slot of the coin, and the first spare slot of each lane.
    first: usize,
    spare: [usize; LANES],
    lanes: Vec<Lane>,
}

/// The words of a lane: one residue for each masked opening and the last one, and one that is not zero for each source.
fn words(layout: &Layout, view: &[u8; 64], lane: usize) -> (Vec<Fp>, Vec<Fp>) {
    let mut x = Xof::labelled(b"glaze-lasting/lane");
    x.absorb_string(view);
    x.absorb_string(&[lane as u8]);
    let (mut s, mut psi, mut omega) = (x.finish(), Vec::new(), Vec::new());
    while psi.len() < layout.masks() + 1 {
        psi.push(draw_p(&mut s));
    }
    while omega.len() < layout.sources() {
        let w = draw_p(&mut s);
        if w != Fp::ZERO {
            omega.push(w);
        }
    }
    (psi, omega)
}

/// Whether a public value has no root. Zero has one.
fn no_square(x: Fp) -> bool {
    x != Fp::ZERO && x.inverse_root().is_none()
}

/// The root below P/2 of a square.
fn root(x: Fp) -> Fp {
    match x.inverse_root() {
        Some(inverse) => inverse * x,
        None => Fp::ZERO,
    }
}

/// The places: the masks whose factor is no square take the first spare slots, the first sources fill up to n_7, and
/// all others take the later slots in order.
fn places(layout: &Layout, odd: &[bool]) -> Vec<usize> {
    let (sources, mut place, mut next) = (layout.sources(), vec![usize::MAX; layout.squares()], 0);
    for j in 0..odd.len() {
        if odd[j] {
            place[sources + j] = next;
            next += 1;
        }
    }
    for s in 0..place.len() {
        if place[s] == usize::MAX {
            place[s] = next;
            next += 1;
        }
    }
    place
}

/// A lane from its words, the formulas of the coin and its opened values.
fn lane(layout: &Layout, forms: &[Fp], squares: &[Fp], opened: &[Fp], psi: &[Fp], omega: &[Fp]) -> Lane {
    let (sources, masks, all) = (layout.sources(), layout.masks(), layout.squares());
    let width = all + 2 + masks;
    // The weighted sum of the formulas, and of the opened values.
    let (mut sum, mut total) = (vec![Fp::ZERO; width], Fp::ZERO);
    for j in 0..masks + 1 {
        for i in 0..width {
            sum[i] = sum[i] + psi[j] * forms[j * width + i];
        }
        total = total + psi[j] * opened[j];
    }
    let mut count = 0;
    for j in 0..masks {
        count += no_square(sum[all + 2 + j]) as usize;
    }
    let times = if count > layout.sevens() { SEVEN } else { Fp::ONE };
    let mut odd = Vec::with_capacity(masks);
    for j in 0..masks {
        odd.push(no_square(times * sum[all + 2 + j]));
    }
    let (place, mut scale, over) = (places(layout, &odd), omega.to_vec(), SEVEN.inv());
    let mut constant = times * (total - sum[all + 1]);
    for s in 0..sources {
        constant = constant + weight(layout, place[s]) * omega[s] * omega[s] * squares[s];
    }
    for j in 0..masks {
        let g = times * sum[all + 2 + j];
        scale.push(root(if odd[j] { g * over } else { g }));
    }
    let mut linear = Vec::with_capacity(all + 1);
    for s in 0..all + 1 {
        linear.push(-(times * sum[s]));
    }
    Lane { scale, place, linear, constant }
}

impl Lanes {
    /// The lanes for coin k and a group, from the view V1.
    pub fn new(layout: &Layout, far: u64, record: &Record, k: usize, group: usize, view: &[u8; 64]) -> Lanes {
        let (forms, mut lanes, mut spare) = (formulas(layout, far, record, k), Vec::new(), [0; LANES]);
        let (squares, opened) =
            (&record.squares[k * layout.sources()..], &record.opened[k * (layout.masks() + 1)..]);
        for l in 0..LANES {
            let (psi, omega) = words(layout, view, l);
            lanes.push(lane(layout, &forms, squares, opened, &psi, &omega));
            spare[l] = layout.spare(group, l, 0);
        }
        Lanes { coin: k, group, first: layout.source(k, 0), spare, lanes }
    }

    /// The count 5 n_q of differences.
    pub fn count(layout: &Layout) -> usize {
        LANES * layout.squares()
    }

    /// The own shares of all differences df, with no pad.
    pub fn shares(&self, slots: &[Fp]) -> Secret<Vec<Fp>> {
        let mut out = Secret::new(Vec::with_capacity(LANES * self.lanes[0].scale.len()));
        for l in 0..LANES {
            let lane = &self.lanes[l];
            for s in 0..lane.scale.len() {
                out.push(lane.scale[s] * slots[self.first + s] - slots[self.spare[l] + lane.place[s]]);
            }
        }
        out
    }

    /// The claims: each difference, the four values of the link, and one equation for each lane.
    pub fn claims(
        &self,
        layout: &Layout,
        record: &Record,
        sums: &[Fp],
        lambda: &[Fp; 4],
        link: &[Fp; 4],
    ) -> Vec<Claim> {
        let (all, mut out) = (layout.squares(), Vec::with_capacity(sums.len() + 4 + LANES));
        for x in 0..LANES * all {
            let (lane, s) = (&self.lanes[x / all], x % all);
            let terms =
                vec![(self.first + s, lane.scale[s]), (self.spare[x / all] + lane.place[s], -Fp::ONE)];
            out.push(Claim { terms, value: sums[x] });
        }
        for j in 0..4 {
            let mu = layout.mu(self.coin / layout.per_block, j);
            out.push(Claim { terms: vec![(mu, Fp::ONE), (self.first + all, lambda[j])], value: link[j] });
        }
        for l in 0..LANES {
            out.push(self.equation(layout, record, sums, l));
        }
        out
    }

    /// The equation of lane l.
    fn equation(&self, layout: &Layout, record: &Record, sums: &[Fp], l: usize) -> Claim {
        let (all, lane) = (layout.squares(), &self.lanes[l]);
        let mut terms = Vec::with_capacity(2 * all + 2);
        let mut value = record.spare[LANES * self.group + l] - lane.constant;
        for s in 0..all + 1 {
            terms.push((self.first + s, lane.linear[s]));
        }
        for s in 0..all {
            let weighed = weight(layout, lane.place[s]) * sums[l * all + s];
            terms.push((self.spare[l] + lane.place[s], -(weighed + weighed)));
            value = value + weighed * sums[l * all + s];
        }
        terms.push((self.spare[l] + all, -Fp::ONE));
        Claim { terms, value }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Formulas whose sum under the first weight has these factors on the squares of the masks.
    fn made(layout: &Layout, g: &[Fp]) -> Lane {
        let (all, masks) = (layout.squares(), layout.masks());
        let mut forms = vec![Fp::ZERO; (masks + 1) * (all + 2 + masks)];
        forms[all + 2..all + 2 + masks].copy_from_slice(g);
        let (psi, omega) = (vec![Fp::ONE; masks + 1], words(layout, &[3; 64], 0).1);
        lane(layout, &forms, &vec![Fp::ONE; layout.sources()], &vec![Fp::ZERO; masks + 1], &psi, &omega)
    }

    #[test]
    fn each_count_of_factors_with_no_root_finds_its_places() {
        for (chain, comb, tree) in
            [(6, 128, false), (6, 128, true), (13, 128, true), (22, 64, true), (23, 128, true)]
        {
            let layout = Layout::new(1, 1, 1, chain, comb, tree).expect("a layout");
            let (sources, masks, sevens) = (layout.sources(), layout.masks(), layout.sevens());
            for (odd, zeros) in (0..=masks).flat_map(|x| [(x, 0), (x, 2)]).filter(|x| x.0 + x.1 <= masks) {
                let square = |j: usize| Fp::from_i64((j as i64 + 2).pow(2));
                let kind = |j: usize| (j * 7 + 3) % masks;
                let factor = |j| match kind(j) {
                    x if x < odd => SEVEN * square(j),
                    x if x < odd + zeros => Fp::ZERO,
                    _ => square(j),
                };
                let g: Vec<Fp> = (0..masks).map(factor).collect();
                let count = g.iter().filter(|x| x.is_non_residue()).count();
                let (lane, times) = (made(&layout, &g), if count > sevens { SEVEN } else { Fp::ONE });
                let mut seen = lane.place.clone();
                seen.sort_unstable();
                assert_eq!(seen, Vec::from_iter(0..layout.squares()));
                let first: Vec<usize> = (0..masks).filter(|&j| (times * g[j]).is_non_residue()).collect();
                for j in 0..masks {
                    let (place, scale) = (lane.place[sources + j], lane.scale[sources + j]);
                    assert!(weight(&layout, place) * scale * scale == times * g[j] && scale.centred() >= 0);
                    assert_eq!(place < sevens, first.contains(&j));
                }
                assert_eq!(
                    Vec::from_iter(first.iter().map(|j| lane.place[sources + j])),
                    Vec::from_iter(0..first.len())
                );
                assert_eq!(lane.place[..sources], Vec::from_iter(first.len()..first.len() + sources));
            }
        }
    }

    #[test]
    fn words_read_view_and_lane() {
        let layout = Layout::new(1, 1, 1, 13, 128, true).expect("a layout");
        let (psi, omega) = words(&layout, &[1; 64], 0);
        assert_eq!((psi.len(), omega.len()), (40, 20));
        assert!(psi != words(&layout, &[1; 64], 1).0 && psi != words(&layout, &[2; 64], 0).0);
    }
}
