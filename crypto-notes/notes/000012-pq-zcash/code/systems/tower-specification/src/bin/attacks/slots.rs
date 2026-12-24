//! Traces against the virtual actions LOCK and STEP, and against the spread rule.
use crate::kit::*;
use crate::{tr, Attack, Trace};
use ledger::checks::*;
use ledger::device::Quorum;
use ledger::history::Row;
use ledger::lockstep::{self, blank, grant};
use ledger::net::{tag, Net};
use ledger::statement::*;
use ledger::word::*;

/// The same ledger with LOCK and STEP, where a LOCK lives for `age` epochs.
fn with_slot(age: u64, f: impl Fn(&Ch, &[Nt]) -> Outcome + 'static) -> Attack {
    Box::new(move |c, _| {
        let mut net = c.net.clone();
        net.p.lock_age = age;
        world(&net).and_then(|(c, n)| f(&c, &n))
    })
}

fn row(lock: bool, y: W, ns: [u64; 4]) -> Row {
    Row { ws: vec![num(3), num(4), y, ZERO], ns: ns.to_vec(), bs: vec![lock], ..blank() }
}

/// The thief's actions, of which the last becomes the virtual action r. Its path is that of the leaf y of r.
fn virtual_last(c: &Ch, tick: u64, acts: &[Act], r: Row, q: Opt, f: impl Fn(&mut VWit) + 'static) -> Tx {
    let (chain, i) = (c.clone(), acts.len() - 1);
    let make = move |_: usize, w: &mut VWit| {
        let (net, len, p) = (&chain.net, chain.at(tick), &mut w.pos[i]);
        (p.virt, p.row) = (true, r.clone());
        p.row.ws[3] = net.climb(lockstep::NODE, grant(net, p.ak, w.e, &r), &r.path);
        p.path = chain.ar.path(net, len, &r.ws[2]).unwrap_or(p.path.clone());
        let keyed: Vec<_> = w.pos.iter().map(|p| p.keyed(net, true)).collect();
        w.history = chain.ar.history(net, len, &keyed).unwrap_or(w.history.clone());
        f(w);
    };
    c.mk(tick, &[ce(Thief, acts)], &Opt { edit: edit(make).edit, ..q })
}

/// A STEP with the numbers (w, i), on note 4 as its parent if `mined` and on a word that is no leaf otherwise.
fn step(mined: bool, w: u64, i: u64, f: fn(&mut VWit)) -> Attack {
    with_slot(16, move |c, n| {
        let parent = if mined { c.cm(&n[4]) } else { num(5) };
        c.fin(virtual_last(c, 3, &[Sp(n[3], 0), Out(Thief, 0, 5)], row(false, parent, [0, w, i, 0]), Opt::default(), f))
    })
}

/// One LOCK with birth epoch b is opened at tick 3, and again at a later tick.
fn lock_twice(b: u64, tick: u64) -> Attack {
    with_slot(16, move |c, n| {
        let open = |c: &Ch, tick, note| virtual_last(c, tick, &[Sp(note, 0), Out(Thief, 0, 5)], row(true, ZERO, [b, 0, 0, 0]), Opt::default(), |_| ());
        let c = c.add(&[open(c, 3, n[3])])?.to(tick);
        c.fin(open(&c, tick, n[4]))
    })
}

/// A group under the spread rule: the seats of its two rows, the bound in its descriptor, the bound that its proof
/// claims, and the bound that it claims for the group before.
type Part = ([usize; 2], u64, u64, u64);

/// The account needs 3 of 4 members, and the thief holds seats 0 and 1. Does S hold for every group on its keys alone?
fn spread(parts: &'static [Part], f: fn(&mut Vec<Row>)) -> Attack {
    Box::new(move |c, _| {
        let mut net = c.net.clone();
        net.p.spread = true;
        ring(&net, parts, f, 2)
    })
}

fn ring(net: &Net, parts: &[Part], f: fn(&mut Vec<Row>), held: u64) -> Outcome {
    let q = Quorum { t: 3, members: (0..4).map(|i| (num(10 + i), num(i))).collect(), hv: num(5) };
    let (avk, hi, betas) = (q.avk(net), parts.len() as u64, vec![num(6); net.p.c]);
    let gamma = |k: usize| net.gamma(net.h(211, &[num(7), [k as u64, parts[k].1, net.p.r as u64, 0]]), 0, hi);
    let descriptor = |k: usize| net.h(tag::CELL, &[net.rk(gamma(k), betas.iter().map(|b| net.ak(avk, *b))), num(8)]);
    for (k, part) in parts.iter().enumerate() {
        let mut auth = q.rows(net, &part.0);
        auth[0].ws.truncate(2);
        auth[0].ws.extend([num(7), num(7), num(8), betas[0]]);
        auth[0].ws.extend(betas[1..].iter().map(|b| net.ak(avk, *b)));
        auth[0].ns = vec![q.t, part.2, part.3];
        f(&mut auth);
        let x = SPub { a: descriptor(k), j: k as u64, txid: num(9), prev: descriptor((k + parts.len() - 1) % parts.len()) };
        let w = SWit { avk, gamma: gamma(k), rest: num(8), betas: betas.clone(), lo: 0, hi, auth };
        if named(check_s(net, &x, &w))?.iter().any(|y| (10 + held..14).contains(&y.0[0])) {
            return Err("sSig".into());
        }
    }
    Ok(())
}

/// Honest uses of both slots pass with all checks on.
pub fn controls(c: &Ch, n: &[Nt]) -> bool {
    let mut net = c.net.clone();
    net.p.spread = true;
    let lock = with_slot(16, |c, n| {
        let c = c.to(13);
        c.fin(virtual_last(&c, 13, &[Sp(n[3], 0), Out(Thief, 0, 5)], row(true, ZERO, [0; 4]), Opt::default(), |_| ()))
    });
    step(true, 2, 2, |_| ())(c, n).is_ok() && lock(c, n).is_ok() && ring(&net, &[([0, 1], 1, 1, 2), ([2, 2], 2, 2, 1)], |_| (), 3).is_ok()
}

pub fn traces() -> Vec<Trace> {
    let free = Opt { w: Some(0), cap: 0, fee: 0, ..Opt::default() };
    let grounds = move |c: &Ch, _: &[Nt]| {
        let net = c.net.clone();
        c.fin(virtual_last(c, 3, &[Out(Thief, 0, 5), Out(Thief, 0, 6)], row(false, ZERO, [0; 4]), free.clone(), move |w| {
            (w.pos[1].spend, w.pos[1].by_cm, w.by_u) = (true, true, false);
            w.ground = w.pos[1].cm(&net, ZERO);
            w.rho = net.h(tag::RHO, &[w.tau, w.ground]);
        }))
    };
    vec![
        tr("virtual", "ground from a virtual action", &[KIND], with_slot(16, grounds)),
        tr("virtual", "value burnt in a virtual action", &[VZERO], with_slot(16, |c, n| {
            c.fin(virtual_last(c, 3, &[Sp(n[3], 0), Out(Thief, 50, 5)], row(false, ZERO, [0; 4]), Opt::default(), |_| ()))
        })),
        tr("virtual", "lock opened twice in an epoch", &[P0, P1], lock_twice(0, 4)),
        tr("virtual", "lock opened again, no history", &[COVER], lock_twice(0, 13)),
        tr("virtual", "lock born in the future", &[slot(32)], lock_twice(u64::MAX, 13)),
        tr("virtual", "lock past its life", &[slot(33)], with_slot(2, |c, n| {
            let c = c.to(13);
            c.fin(virtual_last(&c, 13, &[Sp(n[3], 0), Out(Thief, 0, 5)], row(true, ZERO, [0; 4]), Opt::default(), |_| ()))
        })),
        tr("virtual", "step with no grant", &[slot(34)], step(true, 2, 2, |w| w.pos[1].row.ws[3] = num(77))),
        tr("virtual", "step with no parent", &[PATH], step(false, 2, 2, |_| ())),
        tr("virtual", "step not above its parent", &[slot(35)], step(true, 2, 0, |_| ())),
        tr("virtual", "step beyond its width", &[slot(36)], step(true, 2, 3, |_| ())),
        tr("virtual", "width of eight", &[slot(37)], step(true, 8, 8, |_| ())),
        tr("virtual", "slot number of 33 bits", &[slot(38)], with_slot(16, |c, _| {
            let mut r = row(false, num(5), [0, 2, 1 << 32, (1 << 32) - 1]);
            r.ws[3] = c.net.climb(lockstep::NODE, grant(&c.net, num(1), 0, &r), &r.path);
            named(lockstep::check(&c.net, num(1), 0, &r))
        })),
        tr("spread", "t read as 2", &[slot(57)], spread(&[([0, 1], 1, 1, 1)], |r| r[0].ns[0] = 2)),
        tr("spread", "outside key", &[slot(58)], spread(&[([0, 1], 1, 1, 2), ([2, 2], 2, 2, 1)], |r| {
            r[1..].iter_mut().filter(|y| y.ws[0] == num(12)).for_each(|y| y.ws[0] = num(700))
        })),
        tr("spread", "member twice in a group", &[slot(59)], spread(&[([0, 0], 0, 0, 1), ([1, 1], 1, 1, 0)], |_| ())),
        tr("spread", "seat above the group's bound", &[slot(60)], spread(&[([0, 1], 0, 0, 1), ([1, 1], 1, 1, 0)], |_| ())),
        tr("spread", "member again in the next group", &[slot(61)], spread(&[([0, 1], 1, 1, 1), ([1, 1], 1, 1, 1)], |_| ())),
        tr("spread", "own bound not the descriptor's", &[slot(62)], spread(&[([0, 1], 0, 1, 1), ([1, 1], 1, 1, 0)], |_| ())),
        tr("spread", "earlier bound not the descriptor's", &[slot(63)], spread(&[([0, 1], 1, 1, 1), ([1, 1], 1, 1, 0)], |_| ())),
        tr("spread", "too few groups", &[slot(64)], spread(&[([0, 1], 1, 1, 1)], |_| ())),
    ]
}
