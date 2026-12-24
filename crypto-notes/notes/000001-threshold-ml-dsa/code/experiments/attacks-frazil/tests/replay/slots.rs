//! A batch of one nonce on two views: messages that the coordinator forms itself, false sums, and the key from e_u.
use super::*;
use attacks_frazil::forges;
use frazil::key::Group;
use mldsa::ring;

/// The value at the point x of the polynomial that is 1 at the point one and 0 at all slots above 0.
fn off_slots(p: &Profile, x: u8, one: u8) -> gr::Element {
    let e = p.small();
    (1..p.slots).fold(gr::ONE, |y, slot| {
        let gap = |a: u8| gr::sub(&gr::lift(a), &gr::lift(p.slot(slot)));
        gr::mul(e, &y, &gr::mul(e, &gap(x), &gr::inverse(e, &gap(one))))
    })
}

/// The bundles of round r: first byte, bits of a value and count of points.
fn bundles(p: &Profile, plan: &Plan, r: usize) -> Vec<(usize, usize, usize)> {
    let (m, all, rings) = (p.small().m, plan.sent_at(plan.places_in(r)[0], 0).start, plan.ring_bundles(r));
    let mut from = all - rings.iter().map(|x| wire::bytes(m * x.1, x.0)).sum::<usize>();
    let mut out = vec![(0, 1, 8 * from / m)];
    for (bits, points) in rings {
        out.push((from, bits, points));
        from += wire::bytes(m * points, bits);
    }
    out
}

/// The messages of all holders in round r, from those at hand. If slot 0 alone is filled, those of N - slots + 1 holders
/// fix all others. None if there are fewer.
pub fn all(p: &Profile, plan: &Plan, r: usize, on: Vec<(usize, Vec<u8>)>) -> Option<Messages> {
    let (e, n, need) = (p.small(), p.n, p.n + 1 - p.slots);
    if on.len() < need {
        return None;
    }
    let panel = on[..need].iter().fold(0, |s, x| s | 1 << x.0);
    let formed = |l: usize| {
        let mut out = Vec::new();
        for (from, bits, points) in bundles(p, plan, r) {
            let (mut sum, len) = (vec![0; e.m * points], wire::bytes(e.m * points, bits));
            for (j, message) in &on[..need] {
                let at = l as u8 + 1;
                let by = gr::mul(e, &gr::lagrange(e, panel, *j, at), &off_slots(p, at, *j as u8 + 1));
                gr::add_scaled(
                    e,
                    &mut sum,
                    &values(&message[from..from + len], e.m * points, bits),
                    &by,
                    bits,
                );
            }
            out.extend(packed(&sum, bits));
        }
        out
    };
    Some((0..n).map(|l| on.iter().find(|x| x.0 == l).map_or_else(|| formed(l), |x| x.1.clone())).collect())
}

/// Changes the messages that the coordinator adds up, so that the reply at a place moves by these numbers. The place
/// starts at this lane of its bundle.
pub fn shift(
    p: &Profile,
    plan: &Plan,
    (at, first): (Place, usize),
    by: &[(usize, u64)],
    bits: usize,
    sent: &mut Messages,
) {
    let e = p.small();
    if p.slots == 1 {
        let part = &mut sent[0][plan.sent_at(at, 0)];
        let mut v = values(part, 8 * part.len() / bits, bits);
        by.iter().for_each(|&(lane, gap)| v[lane] = v[lane].wrapping_add(gap));
        return part.copy_from_slice(&packed(&v, bits));
    }
    let (from, _, points) = bundles(p, plan, plan.round(at)).into_iter().find(|x| x.1 == bits).unwrap();
    for (j, message) in sent.iter_mut().enumerate() {
        let part = &mut message[from..from + wire::bytes(e.m * points, bits)];
        let (mut v, turned) =
            (values(part, e.m * points, bits), gr::columns(e, &off_slots(p, j as u8 + 1, 0)));
        for (&(lane, gap), c) in by.iter().flat_map(|x| (0..e.m).map(move |c| (x, c))) {
            let (plane, point) = ((first + lane) / points, (first + lane) % points);
            v[c * points + point] = v[c * points + point].wrapping_add(turned[plane][c].wrapping_mul(gap));
        }
        part.copy_from_slice(&packed(&v, bits));
    }
}

/// Five false squares in round 1, which move place 0 of polynomial y of x_1 by twice 9^y, up or down. v holds the true
/// squares.
pub fn false_squares(p: &Profile, plan: &Plan, (square, v): (Public, &[u64]), sent: &mut Messages) {
    let bits = p.ring(0);
    let gap = |y: usize| moved_square(v[256 * y], 2 * 9u64.pow(y as u32), bits).wrapping_sub(v[256 * y]);
    let by: Vec<_> = (0..5).map(|y| (256 * y, gap(y))).collect();
    shift(p, plan, (plan.place_of_public(square), 0), &by, bits, sent);
}

/// Whether e_u on both views gives the key. Their gap holds the five polynomials of s_1(1/X) as digits, up to five signs.
pub fn gap_signs(g: &Group, first: &[u64], second: &[u64]) -> bool {
    let shift = 64 - g.profile.ring(0);
    let mut rest: Vec<i64> =
        (0..256).map(|i| ((first[i].wrapping_sub(second[i]) as i64) << shift >> shift) / 2).collect();
    let mut digits = Vec::new();
    for _ in 0..5 {
        let digit: Vec<i64> = rest.iter().map(|x| (x + 4).rem_euclid(9) - 4).collect();
        rest.iter_mut().zip(&digit).for_each(|(x, d)| *x = (*x - d) / 9);
        digits.extend((0..256).map(|i| if i == 0 { digit[0] } else { -digit[256 - i] }));
    }
    (0..32).any(|signs: i64| {
        let signed = |(i, x): (usize, &i64)| ring::reduce_signed(x * (1 - 2 * (signs >> (i / 256) & 1)));
        forges(g.pk(), g.t(), &digits.iter().enumerate().map(signed).collect::<Vec<_>>())
    })
}
