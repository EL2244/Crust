//! The spread rule (Lean: SpreadQuorum). A quorum of t > r signers is shared over the groups of a payment, r to a group.
//! The head row of S holds (root, hv, z, and of the group before: z, rest, first blind, other handles; t, b, b before).
use crate::checks::*;
use crate::device::{Quorum, Request};
use crate::history::Row;
use crate::net::{tag, Net};
use crate::statement::*;
use crate::wallet::Plan;
use crate::word::*;

const SPREAD: u8 = 211;

fn place(r: &Row) -> u64 {
    bits(r.path.iter().map(|s| s.0))
}

/// zeta of group k, whose signers sit at places up to b.
fn zeta(net: &Net, z: W, k: u64, b: u64) -> W {
    net.h(SPREAD, &[z, [k, b, net.p.r as u64, 0]])
}

/// The checks (57) to (64), in place of check_quorum.
pub fn check(net: &Net, x: &SPub, w: &SWit) -> Verdict {
    let (head, rows) = w.auth.split_first().ok_or(SHAPE)?;
    let ([root, hv, z, z_prev, rest_prev, blind], handles) = head.ws.split_first_chunk::<6>().map(|y| (*y.0, y.1)).ok_or(SHAPE)?;
    let (t, b, b_prev, r) = (head.ns[0], head.ns[1], head.ns[2], net.p.r as u64);
    let (wide, up) = (r < t, 0 < x.j);
    let first = if wide { x.j.wrapping_mul(r) } else { 0 };
    net.need(slot(57), w.avk == policy(net, t, root, hv))?;
    net.need(slot(62), !wide || w.gamma == net.gamma(zeta(net, z, x.j, b), w.lo, w.hi))?;
    let before = (if up { x.j } else { w.hi }).wrapping_sub(1);
    let gamma = net.gamma(zeta(net, z_prev, before, b_prev), w.lo, w.hi);
    let rk = net.rk(gamma, std::iter::once(net.ak(w.avk, blind)).chain(handles.iter().copied()));
    net.need(slot(63), !wide || x.prev == net.h(tag::CELL, &[rk, rest_prev]))?;
    net.need(slot(64), !wide || t <= w.hi.wrapping_mul(r))?;
    net.need(slot(61), !(wide && up && first < t) || b_prev < place(&rows[0]))?;
    let mut seat = 0;
    for (i, row) in rows.iter().enumerate() {
        net.need(slot(58), net.climb(tag::MEMBER, net.h(tag::KEYLEAF, &row.ws), &row.path) == root)?;
        net.need(slot(59), i == 0 || first + i as u64 >= t || seat < place(row))?;
        seat = place(row);
    }
    net.need(slot(60), first + rows.len() as u64 >= t || seat <= b)
}

/// The rows of a narrow account: the further words of the head row are free.
pub fn widen(net: &Net, mut rows: Vec<Row>) -> Vec<Row> {
    rows[0].ws.resize(5 + net.p.c, ZERO);
    rows[0].ns.resize(3, 0);
    rows
}

/// Host, for a wide account: binds the plan's groups to the seats that will sign, and gives the rows of each group.
pub fn spread(net: &Net, plan: &Plan, quorum: &Quorum, seats: &[usize]) -> (Plan, Vec<Vec<Row>>) {
    let (q, r) = (&plan.request, net.p.r);
    let seat = |n: usize| seats[n.min(seats.len() - 1)];
    let bound = |k: usize| seat(r * k + r - 1) as u64;
    let mut groups = q.groups.clone();
    for (k, g) in groups.iter_mut().enumerate() {
        g.zeta = zeta(net, g.zeta, k as u64, bound(k));
    }
    let openings: Vec<Opening> = groups.iter().map(|g| g.opening(net, plan.avk, q.lo as u64, q.hi() as u64)).collect();
    let rows = |k: usize| {
        let j = (if k == 0 { groups.len() } else { k }) - 1;
        let mut rows = quorum.rows(net, &(r * k..r * k + r).map(seat).collect::<Vec<_>>());
        let before = &q.groups[j];
        rows[0].ws.truncate(2);
        rows[0].ws.extend([q.groups[k].zeta, before.zeta, openings[j].rest(net), before.betas[0]]);
        rows[0].ws.extend(before.betas[1..].iter().map(|b| net.ak(plan.avk, *b)));
        rows[0].ns = vec![quorum.t, bound(k), bound(j)];
        rows
    };
    let all = (0..groups.len()).map(rows).collect();
    let mut head = q.head.clone();
    head.descriptors = openings.iter().map(|o| o.descriptor(net)).collect();
    let request = Request { head, groups, ..q.clone() };
    (Plan { request, prev: *openings.last().unwrap(), ..plan.clone() }, all)
}
