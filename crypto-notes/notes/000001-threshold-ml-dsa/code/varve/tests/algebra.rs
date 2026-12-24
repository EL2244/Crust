//! The field, the decoder, the plan, the tree, and the shift that keeps all that T - 1 votes show.
mod common;
use common::Rng;
use varve::Plan;
use varve::decode::agree;
use varve::field::*;
use varve::open::Points;
use varve::setup::{COIN, TAIL, WIDTH};
use varve::{table, tree};

#[test]
fn reduce_meets_the_remainder() {
    let mut rng = Rng(1);
    let edges = (0..4 * P).chain(u32::MAX - 4 * P..=u32::MAX);
    let multiples = (1..=u32::MAX / P).step_by(97).flat_map(|k| [k * P - 1, k * P, k * P + 1]);
    for x in edges.chain(multiples).chain((0..1_000_000).map(|_| rng.next() as u32)) {
        assert_eq!(reduce(x) as u32, x % P);
    }
    for a in 0..P as u16 {
        assert_eq!(mul(a, inverse(a)), (a != 0) as u16);
        assert_eq!(add(a, sub(0, a)), 0);
    }
}

#[test]
fn packing_is_canonical() {
    let mut rng = Rng(2);
    for n in 0..40 {
        let mut values = rng.values(n);
        if n > 0 {
            values[n - 1] = P as u16 - 1;
        }
        let mut bytes = Vec::new();
        pack(&values, &mut bytes);
        assert_eq!(bytes.len(), packed_len(n));
        assert_eq!(unpack(&bytes, n), Some(values.clone()));
        assert_eq!(unpack(&bytes, n + 1), None);
        assert_eq!(unpack(&[&bytes[..], &[0]].concat(), n), None);
        for i in 0..n {
            let (mut over, mut bytes) = (values.clone(), Vec::new());
            over[i] = P as u16;
            pack(&over, &mut bytes);
            assert_eq!(unpack(&bytes, n), None, "a value from P on");
        }
        if n % 2 == 1 {
            *bytes.last_mut().unwrap() |= 0x10;
            assert_eq!(unpack(&bytes, n), None, "a spare bit");
        }
    }
}

#[test]
fn long_sums_meet_plain_sums() {
    let mut rng = Rng(3);
    for (len, largest) in [(1, false), (255, true), (257, false), (3000, true), (3000, false)] {
        let mut draw = |n: usize| if largest { vec![P as u16 - 1; n] } else { rng.values(n) };
        let (g, x) = (draw(len + 31), draw(len));
        for (i, found) in hankel::<32>(&g, &x).into_iter().enumerate() {
            let sum: u64 = (0..len).map(|j| g[i + j] as u64 * x[j] as u64).sum();
            assert_eq!(found as u64, sum % P as u64);
        }
        let rows: Vec<_> = (0..128).map(|_| draw(len + 5)).collect();
        let (w, which): (Vec<u16>, Vec<usize>) = (draw(128), (0..128).rev().collect());
        for (c, found) in combine(&w, &rows, &which, 5, len).into_iter().enumerate() {
            let sum: u64 = (0..128).map(|k| w[k] as u64 * rows[which[k]][5 + c] as u64).sum();
            assert_eq!(found as u64, sum % P as u64);
        }
    }
}

/// The value at x of the polynomial with these coefficients.
fn horner(coefficients: &[u16], x: u16) -> u16 {
    coefficients.iter().rev().fold(0, |sum, &c| add(mul(sum, x), c))
}

#[test]
fn weights_interpolate_up_to_their_degree() {
    let mut rng = Rng(4);
    let xs = [3, 1, 128, 7, 3328];
    for (count, holds) in [(5, true), (6, false)] {
        let mut polynomial = rng.values(count);
        polynomial[count - 1] = 1;
        let sum = weights(&xs, 0).iter().zip(xs).fold(0, |s, (&w, x)| add(s, mul(w, horner(&polynomial, x))));
        assert_eq!(sum == polynomial[0], holds);
    }
}

/// Rows of n senders on len polynomials, and their values at 0.
fn codeword(rng: &mut Rng, xs: &[u16], degree: usize, len: usize) -> (Vec<Vec<u16>>, Vec<u16>) {
    let polynomials: Vec<_> = (0..len).map(|_| rng.values(degree + 1)).collect();
    let rows = xs.iter().map(|&x| polynomials.iter().map(|p| horner(p, x)).collect()).collect();
    (rows, polynomials.iter().map(|p| p[0]).collect())
}

/// The values at 0 that a decoding gives.
fn opened(degree: usize, need: usize, xs: &[u16], rows: &[Vec<u16>], len: usize) -> Option<Vec<u16>> {
    Points { xs: xs.to_vec(), rows: rows.to_vec(), len }.open(degree, need)
}

#[test]
fn decoding_drops_up_to_f_false_or_silent_senders() {
    let mut rng = Rng(5);
    let len = 5000;
    for f in [1, 2, 3, 8] {
        for liars in 0..=f {
            let silent = f - liars;
            let xs: Vec<u16> = (1 + silent as u16..=3 * f as u16 + 1).collect();
            let (mut rows, zero) = codeword(&mut rng, &xs, f, len);
            let mut false_ones = Vec::new();
            while false_ones.len() < liars {
                let s = if false_ones.is_empty() { 0 } else { rng.below(xs.len()) };
                if !false_ones.contains(&s) {
                    let column = [0, 4095, 4096, len - 1][rng.below(4)];
                    rows[s][column] = add(rows[s][column], 1 + rng.below(3328) as u16);
                    false_ones.push(s);
                }
            }
            let agreed = agree(f, 2 * f + 1, &xs, &rows, len).unwrap();
            assert_eq!(agreed.len(), xs.len() - liars);
            assert!(agreed.iter().all(|s| !false_ones.contains(s)));
            assert_eq!(opened(f, 2 * f + 1, &xs, &rows, len), Some(zero));
        }
    }
}

#[test]
fn decoding_bears_f_false_senders_among_the_first() {
    let mut rng = Rng(9);
    for f in [1, 2, 3, 8, 33, 42] {
        let xs: Vec<u16> = (1..=3 * f as u16 + 1).collect();
        let (rows, zero) = codeword(&mut rng, &xs, f, 50);
        // They lie in one column on another polynomial through f true points, or each in a column of its own.
        for (together, skip) in [(true, 0), (true, 1), (true, f), (false, 0), (false, f)] {
            let mut rows = rows.clone();
            for s in (0..=f).filter(|&s| s != skip) {
                let column = if together { 49 } else { 49 - s };
                let vanishing = xs[f + 1..2 * f + 1].iter().fold(1, |p, &x| mul(p, sub(xs[s], x)));
                rows[s][column] = add(rows[s][column], vanishing);
            }
            let agreed = agree(f, 2 * f + 1, &xs, &rows, 50).unwrap();
            assert_eq!(agreed, [vec![skip], (f + 1..3 * f + 1).collect()].concat());
            assert_eq!(opened(f, 2 * f + 1, &xs, &rows, 50).as_ref(), Some(&zero));
        }
    }
}

#[test]
fn keys_and_pads_follow_each_field_of_the_address() {
    let at = |run: u8, u: usize, j: u16, h: u16, secret: u8| {
        let key = table::short_key(&[run; 48], u, j, h, &[secret; 32]);
        (key, table::pair(&[run; 48], u, j, h, WIDTH, &[secret; 32]))
    };
    let base = at(1, 2, 3, 4, 5);
    assert_eq!(base, at(1, 2, 3, 4, 5));
    let near =
        [at(0, 2, 3, 4, 5), at(1, 258, 3, 4, 5), at(1, 2, 4, 4, 5), at(1, 2, 3, 0, 5), at(1, 2, 3, 4, 6)];
    assert!(near.iter().all(|other| other.0 != base.0 && other.1 != base.1));
}

#[test]
fn hashed_values_lie_below_the_prime_and_reach_it() {
    let values = varve::hash::stream(&[0; 48], 0, 1, 2, &[3; 32], 100_000);
    let largest = |parity: usize| values.iter().skip(parity).step_by(2).max().copied();
    assert_eq!((values.len(), largest(0), largest(1)), (100_000, Some(3328), Some(3328)));
}

#[test]
fn draws_follow_owner_context_purpose_and_index() {
    let at = |seed: u8, owner, context: u8, purpose, index| {
        *varve::source::Source::new(&[seed; 32], owner, &[context; 48]).key(purpose, index)
    };
    let near =
        [at(0, 2, 3, 4, 5), at(1, 3, 3, 4, 5), at(1, 2, 0, 4, 5), at(1, 2, 3, 0, 5), at(1, 2, 3, 4, 261)];
    assert!(near.iter().all(|other| *other != at(1, 2, 3, 4, 5)));
}

#[test]
fn decoding_refuses_too_few_true_senders() {
    let mut rng = Rng(6);
    for f in [1, 2, 3] {
        let xs: Vec<u16> = (1..=3 * f as u16 + 1).collect();
        let (rows, _) = codeword(&mut rng, &xs, f, 9);
        assert!(agree(f, 2 * f + 1, &xs[..2 * f + 1], &rows[..2 * f + 1], 9).is_some());
        assert!(agree(f, 2 * f + 1, &xs[..2 * f], &rows[..2 * f], 9).is_none());
        // With f honest senders silent, the f false ones lie on another polynomial through f honest points.
        let mut moved = rows[..2 * f + 1].to_vec();
        for s in f + 1..2 * f + 1 {
            let vanishing = xs[..f].iter().fold(1, |p, &x| mul(p, sub(xs[s], x)));
            moved[s][8] = add(moved[s][8], vanishing);
        }
        assert!(agree(f, 2 * f + 1, &xs[..2 * f + 1], &moved, 9).is_none());
        let mut many = rows.clone();
        for s in 0..f + 1 {
            many[s][s] = add(many[s][s], 1);
        }
        assert!(agree(f, 2 * f + 1, &xs, &many, 9).is_none());
    }
}

#[test]
fn degree_2f_needs_all_senders() {
    let mut rng = Rng(7);
    for f in [1, 2, 3] {
        let xs: Vec<u16> = (1..=3 * f as u16 + 1).collect();
        let (mut rows, zero) = codeword(&mut rng, &xs, 2 * f, 9);
        assert_eq!(opened(2 * f, xs.len(), &xs, &rows, 9), Some(zero));
        assert!(agree(2 * f - 1, xs.len(), &xs, &rows, 9).is_none());
        rows[f][3] = add(rows[f][3], 1);
        assert!(agree(2 * f, xs.len(), &xs, &rows, 9).is_none());
    }
}

#[test]
fn rows_cover_all_views_in_growing_windows() {
    let plan = Plan { spare: 960, ..Plan::plain(100) };
    assert_eq!((plan.row(0), plan.row(1), plan.row(100)), (None, Some(1), Some(100)));
    assert_eq!(
        (plan.row(101), plan.row(116), plan.row(117), plan.row(118)),
        (Some(101), Some(116), Some(117), Some(117))
    );
    // The first view of each window, from the formula's inverse.
    for spare in 0..960u64 {
        let first = ((16 + spare % 16) << (spare / 16)) - 15 + 100;
        assert_eq!(plan.row(first), Some(101 + spare as usize));
        assert_eq!(plan.row(first - 1), Some(100 + spare as usize));
    }
    for views in [1, 100, 1 << 20] {
        let plan = Plan { spare: 960, ..Plan::plain(views) };
        let last = if views < 16 { None } else { Some(views + 960) };
        assert_eq!(plan.row(u64::MAX), last);
        assert_eq!(plan.row(u64::MAX - 15), Some(views + 960));
    }
    let short = Plan { spare: 17, ..Plan::plain(100) };
    assert_eq!((short.row(118), short.row(119)), (Some(117), None));
    assert_eq!(Plan::plain(100).row(101), None);
}

#[test]
fn pads_and_masks_tile_one_vector() {
    let plan = Plan { views: 20, spare: 3, first: 4, every: 5, count: 3, timely: false };
    let keyed: Vec<_> = (1..=23).filter(|&u| plan.rank(u).is_some()).collect();
    assert_eq!(keyed, [4, 9, 14]);
    for u in 1..=23 {
        assert_eq!(plan.pad_at(u) + plan.pad_len(u), plan.pad_at(u + 1));
        assert_eq!(plan.mask_at(u) + WIDTH, plan.mask_at(u + 1));
    }
    assert_eq!((plan.pad_at(1), plan.pad_at(24)), (0, plan.mask_at(1)));
    assert_eq!(plan.pairs_len(), 2 * WIDTH * 23 + 3 * TAIL);
}

#[test]
fn paths_lead_to_the_top_from_their_own_leaf_alone() {
    for count in 1..=9 {
        let leaves: Vec<_> = (0..count).map(|i| [i as u8 + 1; 48]).collect();
        let nodes = tree::build(&leaves);
        for i in 0..count {
            let path = tree::path(&nodes, i);
            assert_eq!(tree::climb(count, i, leaves[i], &path), Some(nodes[1]));
            assert_ne!(tree::climb(count, i, [0; 48], &path), Some(nodes[1]));
            assert_eq!(tree::climb(count, i, leaves[i], &[&path[..], &[[0; 48]]].concat()), None);
            if count > 1 {
                assert_ne!(tree::climb(count, i ^ 1, leaves[i], &path), Some(nodes[1]));
                assert_eq!(tree::climb(count, i, leaves[i], &path[1..]), None);
            }
        }
    }
}

const PAD: usize = WIDTH + TAIL;

/// The secrets of one keyed row: for each dealer its pad and mask followed by the points at the corrupt members,
/// and for each missing party and helper the pad and mask under the capsule.
#[derive(Clone)]
struct Secrets {
    dealt: Vec<Vec<Vec<u16>>>,
    capsuled: Vec<Vec<Vec<u16>>>,
}

struct Roles {
    n: u16,
    t: usize,
    dealers: Vec<u16>,
    missing: Vec<u16>,
    corrupt: Vec<u16>,
    coin: Vec<u16>,
}

impl Roles {
    fn point(&self, s: &Secrets, dealer: usize, x: u16) -> Vec<u16> {
        let nodes = [&[0], &self.corrupt[..]].concat();
        combine(&weights(&nodes, x), &s.dealt[dealer], &first(nodes.len()), 0, PAD + WIDTH)
    }

    fn column(&self, s: &Secrets, j: u16, x: u16) -> Vec<u16> {
        let rows: Vec<_> = (0..self.t).map(|i| self.point(s, i, x)).collect();
        combine(&weights(&self.dealers[..self.t], j), &rows, &first(self.t), 0, PAD + WIDTH)
    }

    fn tag(&self, pair: &[u16]) -> Vec<u16> {
        table::tag(&self.coin, &pair[..PAD], &pair[PAD..]).to_vec()
    }

    /// All that the corrupt parties see once the parties in shown have voted: their own points, every point of
    /// every opened polynomial, all files, and the pads and masks of shown and of capsules that they can open.
    fn view(&self, s: &Secrets, shown: &[u16]) -> Vec<Vec<u16>> {
        let mut out = Vec::new();
        for (i, &j) in self.dealers.iter().enumerate() {
            out.extend(self.corrupt.iter().map(|&c| self.point(s, i, c)));
            for x in 0..=self.n {
                let (point, mut offset) = (self.point(s, i, x), self.column(s, j, x));
                sub_assign(&mut offset[..PAD], &point);
                out.extend([self.tag(&point), offset[..PAD].to_vec()]);
            }
            if shown.contains(&j) {
                out.push(s.dealt[i][0].clone());
            }
        }
        for (k, &j) in self.missing.iter().enumerate() {
            for h in 1..=self.n {
                let (mut file, pair) = (self.column(s, j, h), &s.capsuled[k][h as usize - 1]);
                out.push(self.tag(&file));
                sub_assign(&mut file, pair);
                out.push(file);
                if shown.contains(&j) || self.corrupt.contains(&h) {
                    out.push(pair.clone());
                }
            }
        }
        out
    }

    /// Adds scale times zeta to a pad, and takes its tag off the mask.
    fn shift(&self, pair: &mut [u16], zeta: &[u16], scale: u16) {
        let step: Vec<_> = zeta.iter().map(|&z| mul(z, scale)).collect();
        add_assign(&mut pair[..PAD], &step);
        sub_assign(&mut pair[PAD..], &hankel::<WIDTH>(&self.coin, &step));
    }

    fn shifted(&self, s: &Secrets, shown: &[u16], zeta: &[u16]) -> Secrets {
        let vanish = |set: &[u16], x: u16| set.iter().fold(1, |p, &i| mul(p, sub(1, mul(x, inverse(i)))));
        let mut out = s.clone();
        for (i, &j) in self.dealers.iter().enumerate() {
            self.shift(&mut out.dealt[i][0], zeta, vanish(shown, j));
        }
        for (k, &j) in self.missing.iter().enumerate() {
            for h in 1..=self.n {
                let scale = mul(vanish(shown, j), vanish(&self.corrupt, h));
                self.shift(&mut out.capsuled[k][h as usize - 1], zeta, scale);
            }
        }
        out
    }
}

#[test]
fn fewer_than_t_points_fit_every_value() {
    let mut rng = Rng(8);
    for (n, missing, corrupt) in [(4, vec![], vec![2]), (4, vec![3], vec![1]), (7, vec![2], vec![1, 6])] {
        let (dealers, f) = (common::all_but(n, &missing), corrupt.len());
        let roles = Roles { n: n as u16, t: n - f, dealers, missing, corrupt, coin: rng.values(COIN) };
        let mut draw = |a: usize, b: usize| -> Vec<Vec<Vec<u16>>> {
            (0..a).map(|_| (0..b).map(|_| rng.values(PAD + WIDTH)).collect()).collect()
        };
        let secrets =
            Secrets { dealt: draw(roles.dealers.len(), f + 1), capsuled: draw(roles.missing.len(), n) };
        let zeta = draw(1, 1)[0][0][..PAD].to_vec();
        let mut moved = roles.column(&secrets, 0, 0)[..PAD].to_vec();
        add_assign(&mut moved, &zeta);
        for (size, hidden) in [(roles.t - 1, true), (roles.t, false)] {
            let mut sets = common::subsets(n, size);
            sets.retain(|set| roles.corrupt.iter().all(|c| set.contains(c)));
            for shown in sets {
                let other = roles.shifted(&secrets, &shown, &zeta);
                let same = roles.view(&secrets, &shown) == roles.view(&other, &shown);
                assert_eq!(same && roles.column(&other, 0, 0)[..PAD] == moved, hidden);
            }
        }
    }
}

#[test]
fn decoding_needs_more_senders_than_the_degree() {
    let rows = [vec![1], vec![2], vec![3]];
    assert!(varve::decode::agree(2, 3, &[1, 2, 3], &rows, 1).is_some());
    assert!(varve::decode::agree(2, 2, &[1, 2], &rows[..2], 1).is_none());
}
