//! The lanes of the late check and the claims of a call.
use crate::check::Claim;
use crate::layout::Layout;
use crate::pairs::draw_p;
use crate::program::{Record, crosses, formulas};
use mldsa::keccak::Xof;
use moulin_core::field::Fp;
use moulin_core::secret::Secret;

/// Lanes of weights in a group of spare slots.
pub const LANES: usize = 5;
/// A number that is no square modulo P.
const SEVEN: Fp = Fp::from_i64(7);

/// The weight of spare slot i of a lane.
pub(crate) fn weight(layout: &Layout, i: usize) -> Fp {
    if i < layout.sevens() { SEVEN } else { Fp::ONE }
}

/// One lane. Its lists run over the sources and then the masks of the coin.
struct Lane {
    /// The form of each value, as factors on values of the coin.
    forms: Vec<Vec<(usize, Fp)>>,
    /// pl(s).
    place: Vec<usize>,
    /// The factors of Lf on these values and on u, and its constant.
    linear: Vec<Fp>,
    constant: Fp,
}

/// The five lanes of a call, which are public.
pub struct Lanes {
    coin: usize,
    group: usize,
    /// The terms of each difference, on slots.
    differences: Vec<Vec<(usize, Fp)>>,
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

/// The forms of the sources and the factors psi of their squares, from the factors g of the crosses and the weights.
fn reduced(layout: &Layout, g: &[Fp], w: &[Fp], omega: &[Fp]) -> (Vec<Vec<(usize, Fp)>>, Vec<Fp>) {
    let (n, pairs) = (layout.sources(), crosses(layout));
    // Outside a unit each c is zero, and the crosses of a unit rise in their first source.
    let (mut c, mut forms, mut psi) = (vec![Fp::ZERO; n * n], Vec::new(), Vec::new());
    for s in 0..n {
        forms.push(vec![(s, omega[s])]);
        psi.push(w[s] * omega[s] * omega[s]);
    }
    for x in 0..pairs.len() {
        let ([s, t, _], mut known) = (pairs[x], Fp::ZERO);
        for r in 0..s {
            known = known + w[r] * c[n * r + s] * c[n * r + t];
        }
        let (half, value) = (w[s] * omega[s], g[x] - known - known);
        c[n * s + t] = value * (half + half).inv();
        forms[s].push((t, c[n * s + t]));
        psi[t] = psi[t] + w[s] * c[n * s + t] * c[n * s + t];
    }
    (forms, psi)
}

/// A lane from its words, the formulas of the coin and its opened values.
fn lane(layout: &Layout, formulas: &[Fp], squares: &[Fp], opened: &[Fp], words: &[Fp], omega: &[Fp]) -> Lane {
    let (sources, masks, all) = (layout.sources(), layout.masks(), layout.squares());
    let width = formulas.len() / (masks + 1);
    // The weighted sum of the formulas, and of the opened values.
    let (mut sum, mut total) = (vec![Fp::ZERO; width], Fp::ZERO);
    for j in 0..masks + 1 {
        for i in 0..width {
            sum[i] = sum[i] + words[j] * formulas[j * width + i];
        }
        total = total + words[j] * opened[j];
    }
    let mut count = 0;
    for j in 0..masks {
        count += no_square(sum[all + 2 + j]) as usize;
    }
    let times = if count > layout.sevens() { SEVEN } else { Fp::ONE };
    for i in 0..width {
        sum[i] = times * sum[i];
    }
    let mut odd = Vec::with_capacity(masks);
    for j in 0..masks {
        odd.push(no_square(sum[all + 2 + j]));
    }
    let (place, mut w, over) = (places(layout, &odd), Vec::with_capacity(sources), SEVEN.inv());
    for s in 0..sources {
        w.push(weight(layout, place[s]));
    }
    let (mut forms, psi) = reduced(layout, &sum[all + 2 + masks..], &w, omega);
    let mut constant = times * total - sum[all + 1];
    for s in 0..sources {
        constant = constant + psi[s] * squares[s];
    }
    for j in 0..masks {
        let g = sum[all + 2 + j];
        let scale = root(if odd[j] { g * over } else { g });
        forms.push(vec![(sources + j, scale)]);
    }
    let mut linear = Vec::with_capacity(all + 1);
    for s in 0..all + 1 {
        linear.push(-sum[s]);
    }
    Lane { forms, place, linear, constant }
}

impl Lanes {
    /// The lanes for coin k of the pool and a group, from the record of its block and the view V1.
    pub fn new(layout: &Layout, far: u64, record: &Record, k: usize, group: usize, view: &[u8; 64]) -> Lanes {
        let (formulas, mut lanes) = (formulas(layout, far, record, k), Vec::with_capacity(LANES));
        let mut differences = Vec::with_capacity(Lanes::count(layout));
        let (squares, opened) = (record.squares_of(layout, k), record.opened_of(layout, k));
        for l in 0..LANES {
            let (psi, omega) = words(layout, view, l);
            let lane = lane(layout, &formulas, squares, opened, &psi, &omega);
            for s in 0..layout.squares() {
                let mut terms = vec![(layout.spare(group, l, lane.place[s]), -Fp::ONE)];
                for x in 0..lane.forms[s].len() {
                    terms.push((layout.source(k, lane.forms[s][x].0), lane.forms[s][x].1));
                }
                differences.push(terms);
            }
            lanes.push(lane);
        }
        Lanes { coin: k, group, differences, lanes }
    }

    /// The count 5 n_q of differences.
    pub fn count(layout: &Layout) -> usize {
        LANES * layout.squares()
    }

    /// The own shares of all differences df, with no pad.
    pub fn shares(&self, slots: &[Fp]) -> Secret<Vec<Fp>> {
        let mut out = Secret::new(vec![Fp::ZERO; self.differences.len()]);
        for x in 0..out.len() {
            let terms = &self.differences[x];
            for i in 0..terms.len() {
                out[x] = out[x] + terms[i].1 * slots[terms[i].0];
            }
        }
        out
    }

    /// The claims: each difference, the four values of the link, and one equation for each lane. spare holds all
    /// spare sums of the pool.
    pub fn claims(
        &self,
        layout: &Layout,
        spare: &[Fp],
        sums: &[Fp],
        lambda: &[Fp; 4],
        link: &[Fp; 4],
    ) -> Vec<Claim> {
        let (all, mut out) = (layout.squares(), Vec::with_capacity(sums.len() + 4 + LANES));
        for x in 0..self.differences.len() {
            out.push(Claim { terms: self.differences[x].clone(), value: sums[x] });
        }
        for j in 0..4 {
            let (mu, u) = (layout.mu(self.coin / layout.per_block, j), layout.plain(self.coin));
            out.push(Claim { terms: vec![(mu, Fp::ONE), (u, lambda[j])], value: link[j] });
        }
        for l in 0..LANES {
            let (lane, mut terms) = (&self.lanes[l], Vec::with_capacity(2 * all + 2));
            let mut value = spare[LANES * self.group + l] - lane.constant;
            for s in 0..all + 1 {
                terms.push((layout.source(self.coin, s), lane.linear[s]));
            }
            for s in 0..all {
                let weighed = weight(layout, lane.place[s]) * sums[l * all + s];
                terms.push((layout.spare(self.group, l, lane.place[s]), -(weighed + weighed)));
                value = value + weighed * sums[l * all + s];
            }
            terms.push((layout.spare_plain(self.group, l), -Fp::ONE));
            out.push(Claim { terms, value });
        }
        out
    }
}
