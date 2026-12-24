//! On one slot e_o, which is o - E_lo less a drawn value, opens again, on false squares under all lifted bits of o and E_lo.
use super::*;
use frazil::view::Name;
use seed_engine::large::{self, P};

/// A kit lives modulo 2^22.
const BITS: usize = 22;

/// For each kit of the recorded batch a guess of its mask modulo P / 4, from one resumption of each hit member of the
/// panel of e_o. Each lifted bit b becomes 5 b - 2, so e_o moves by 4 (o - E_lo) and a constant. The mask of the kit
/// adds e_o to the value under it, so it is o - E_lo scaled to P, up to the errors of the scaled pieces.
pub fn guesses(w: &World, x: &Record, roles: Roles) -> Vec<u64> {
    let (p, plan, l) = (w.p, &x.plan, &x.layout.kits[0]);
    let (last, place, count) = (x.round(l.shown), plan.place_of_public(l.shown), plan.count(l.covered));
    let view = |j: usize, bent: bool| {
        let mut replies = x.to(j, last);
        let lifts = l.circle.iter().enumerate().chain(l.low.iter().enumerate()).filter(|_| bent);
        for (square, bits) in lifts.filter_map(|(i, y)| Some((y.square?, BITS - i))) {
            let moved = |&v: &u64| moved_square(v, -2i64 as u64, bits);
            let all: Vec<_> = x.public(square, bits)[..count].iter().map(moved).collect();
            put(&mut replies[1], plan, (square, j), &all, bits);
        }
        replies
    };
    let panel = senders(plan, place, p.n);
    let ((unit, by), mut sum) = (factors(&p, panel, roles), vec![0u64; count]);
    for j in members(roles.hit & panel) {
        let term =
            |sent: &[u8], bent| x.unpadded(w, (place, j), (sent, &view(j, bent)), roles.cheaters, BITS);
        let (new, old) = (term(&x.resume(w, j, &view(j, true)), true), term(&x.sent[last][j], false));
        (0..count).for_each(|i| sum[i] = sum[i].wrapping_add(new[i].wrapping_sub(old[i])));
    }
    for (c, by) in members(roles.cheaters).into_iter().zip(&by) {
        let points = |bent| x.inside(w, c, &view(c, bent), |run, _| run.wide(l.covered).to_vec());
        let change: Vec<_> = points(true).iter().zip(points(false)).map(|(a, b)| a.wrapping_sub(b)).collect();
        sum.iter_mut().zip(gr::first(p.small(), &change, by)).for_each(|(s, k)| *s = s.wrapping_sub(k));
    }
    // A term holds coordinate 0 alone, so this coordinate of the first factor must be odd.
    assert_eq!(unit[0] & 1, 1);
    let guess = |s: &u64| {
        let four_times = s.wrapping_mul(odd_inverse(unit[0])).wrapping_sub(2 << l.low.len()) & gr::mask(BITS);
        ((four_times as u128 / 4 * P as u128) >> BITS) as u64
    };
    sum.iter().map(guess).collect()
}

/// The judge gives the gaps to the true masks modulo P / 4, in steps of P / 2^22.
pub fn gaps(w: &World, x: &Record, guesses: &[u64]) -> Vec<u64> {
    let (batch, panel) = (x.last(), w.p.arc(0, w.p.f + 1));
    let gap = |(index, guess): (usize, &u64)| {
        let point = |j: usize| w.parties[j].kit(&Name { batch, index }).unwrap().1.mask;
        let mask = members(panel).into_iter().map(|j| large::mul(point(j), large::lagrange(panel, j)));
        let gap = large::sub(mask.fold(0, large::add), *guess) % (P / 4);
        gap.min(P / 4 - gap).div_ceil(P >> BITS)
    };
    guesses.iter().enumerate().map(gap).collect()
}
