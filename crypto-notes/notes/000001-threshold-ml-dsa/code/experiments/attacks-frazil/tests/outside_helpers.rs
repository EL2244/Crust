//! Frazil for outside signers: helpers whose salt repeats or who are copied, and stores that are read. Pair keys, set-up,
//! key generation and batches are those of the crates. The adversary is the coordinator, with its record and the stores
//! of the cheaters. No play takes a message or asks a signer.
#[path = "../../../frazil/tests/common/mod.rs"]
mod common;
mod outside_rig;
mod replay;

use attacks_frazil::{each, inverse, outcome, solve};
use frazil::batch::Layout;
use frazil::key::GROUP_BYTES;
use harness::seed::fixed;
use mldsa::keccak::Stream;
use mldsa::{Poly, Set::MlDsa65, ring};
use outside_rig::{Cell, Key, Messages, SEEDS, gain, key, made_up};
use outside_tables::Helper;
use outside_tables::key::Keygen;
use outside_tables::order::Order;
use outside_tables::profile::set;
use outside_tables::streams::{self, Label};
use replay::slots::{all, false_squares, gap_signs};
use replay::{chain, pad, values};
use seed_engine::keys::sets;
use seed_engine::name::Request;
use seed_engine::program::members;
use seed_engine::relay::Relay;
use seed_engine::{Set, fq, hash, wire};

/// A batch of one nonce on two views. The good helpers in astray see false squares, and all others the true ones. Then
/// the cheaters and the hit helper run again on the false squares, up to e_u. The hit helper is a new process, or the
/// same one after it has given up the batch. With no hit, the last message of this helper on the true
/// squares fills its place.
fn split(x: &Key, (cheaters, hit, astray): (Set, Set, Set), same: bool) -> &'static str {
    let (p, order) =
        (x.p.inner, Order { counts: [1, 0, 0], short: true, turn: 0, signers: (1 << x.p.t) - 1 });
    let (mut w, salt): (Vec<_>, _) = ((0..p.n).map(|a| x.helper(a)).collect(), |h: &mut Helper, a| {
        h.salt(&SEEDS.get("salt", a, 1)).unwrap()
    });
    let salts: Vec<_> = w.iter_mut().enumerate().map(|(a, h)| salt(h, a)).collect();
    let request = x.request(&order, &salts, &made_up(x.p.t));
    let (layout, plan) = Layout::new(&p, &x.keys[0].terms, &order.inner(), 0).unwrap();
    let (shown, square) = (layout.nonces[0].shown, layout.nonces[0].lifts[0][0].square.unwrap());
    let [mut first, mut second] = [(); 2].map(|_| Relay::new(plan.clone(), &request.name(&[])));
    let (request, last) = (request.encode(), plan.round(plan.place_of_public(shown)));
    let step = |w: &mut Vec<Helper>, who: Set, replies: &Messages| -> Vec<_> {
        members(who).into_iter().map(|a| (a, w[a].step(&replies[a]).unwrap())).collect()
    };
    let (mut sent, mut bent, mut aside): (Messages, _, _) =
        (w.iter_mut().map(|h| h.join(&request).unwrap()).collect(), Vec::new(), Vec::new());
    for r in 0..last {
        let replies = first.round(&sent).unwrap();
        if r == 1 {
            false_squares(&p, &plan, (square, first.public_wide(square)), &mut sent);
        }
        bent.push(second.round(&sent).unwrap());
        let away = astray * (r > 0) as Set;
        aside = step(&mut w, away, &bent[r]);
        let Some(next) = all(&p, &plan, r + 1, step(&mut w, p.all() & !away, &replies)) else {
            return "the first view lacks a sender";
        };
        sent = next;
    }
    first.round(&sent).unwrap();
    for a in members(cheaters | hit) {
        if same && hit >> a & 1 == 1 {
            w[a].abandon();
        } else {
            w[a] = x.helper(a);
        }
        // A helper refuses the bytes of its newest salt, so other bytes come between.
        w[a].salt(&[7; 64]).unwrap();
        salt(&mut w[a], a);
        w[a].join(&request).unwrap();
    }
    let mut on = bent.iter().map(|replies| step(&mut w, cheaters | hit, replies)).last().unwrap();
    on.append(&mut aside);
    on.extend((hit == 0).then(|| (x.p.h, sent[x.p.h].clone())));
    let Some(other) = all(&p, &plan, last, on) else { return "the second view lacks a sender" };
    second.round(&other).unwrap();
    gain(gap_signs(x.record.group(), first.public_wide(shown), second.public_wide(shown)))
}

#[test]
fn on_slots_one_hit_helper_opens_e_u_twice() {
    let play = |&cell: &Cell| {
        let x = key(cell);
        let (p, h) = (x.p.inner, x.p.h);
        let play = |hit, same| split(&x, (p.arc(0, h), hit, p.arc(2 * h + 1, h)), same);
        format!(
            "{}, h cheaters, one resumption: a copy gives {}, and a salt that repeats later gives {}. Control, no hit: {}",
            x.title(),
            play(1 << h, false),
            play(1 << h, true),
            play(0, false)
        )
    };
    outcome("outside-batch", &each(&[(4, 1, 3, 2), (7, 2, 3, 3), (10, 3, 3, 3), (13, 4, 3, 3)], play));
}

/// The round in which t opens.
const LAST: usize = 15;

/// Row i of A as a matrix over the integers modulo q.
fn rows_of(rho: &[u8; 32]) -> impl Fn(usize) -> Vec<u32> + use<> {
    let a = mldsa::sample::expand_a(MlDsa65, rho);
    let column = |l: usize| {
        let (mut e, mut t) = ([[0; 256]; 5], [[0; 256]; 6]);
        e[l][0] = 1;
        a.times(&e, &mut t);
        t
    };
    let all: [[Poly; 6]; 5] = core::array::from_fn(column);
    move |i| {
        let entry = |v: &Poly, x, r| if x <= r { v[r - x] } else { ring::sub(0, v[256 + r - x]) };
        (0..1280).map(|c| entry(&all[c / 256][i / 256], c % 256, i % 256)).collect()
    }
}

/// Piece k of t on the recorded replies with this rho, from the message of the copy and the points of the cheaters. The
/// copy is a member of the panel, and the cheaters in the panel take off their pads with it.
fn piece(x: &Key, k: usize, (cheaters, hit): (Set, Option<usize>), rho: &[u8; 32]) -> Vec<u32> {
    let ((plan, l), p) = (x.host.layout(), x.p.inner);
    let (at, count, panel) = (plan.place_of_public(l.t[k].1), plan.count(l.t[k].0), p.arc(k, p.f + 1));
    let replies = |a: usize| {
        let mut all: Messages = x.replies[..=LAST].iter().map(|r| r[a].clone()).collect();
        all[LAST][plan.reply_at(plan.place_of_public(l.rho), a)].copy_from_slice(rho);
        all
    };
    let (nodes, mut sum) = (cheaters | hit.map_or(0, |j| 1 << j), vec![0; count]);
    let mut add = |a, points: &[u32], by| {
        let by = ring::mul(fq::lagrange(nodes, a), by);
        sum.iter_mut().zip(points).for_each(|(s, y)| *s = ring::add(*s, ring::mul(by, *y)));
    };
    for c in members(cheaters) {
        let (fresh, all, mut points) = (SEEDS.get("keygen", c, x.run), replies(c), Vec::new());
        let mut party = frazil::keygen::Keygen::named(&p, &x.keys[c], &x.stand_in, &fresh).unwrap().0;
        all[..LAST].iter().for_each(|reply| drop(party.step(&x.keys[c], reply).unwrap()));
        let mut read = |l: &_, run: &mut seed_engine::run::Run| {
            let l: &frazil::keygen::Layout = l;
            points = run.residues(l.t[k].0).to_vec();
        };
        party.step_with(&x.keys[c], &all[LAST], &mut read).unwrap();
        add(c, &points, 1);
    }
    if let Some(j) = hit {
        let (mut party, all) =
            (Keygen::new(&x.keys[j], &x.pairs[j], &SEEDS.get("keygen", j, x.run)).unwrap().0, replies(j));
        let sent = all.iter().fold(Vec::new(), |_, reply| party.step(&x.keys[j], reply).unwrap());
        let rid = Request::decode(&all[0]).unwrap().name(&[]);
        let view = (1..LAST).fold(rid, |g, r| chain(&g, r, &all[r + 1]));
        let mut term: Vec<_> =
            values(&sent[plan.sent_at(at, j)], count, 23).iter().map(|&v| v as u32).collect();
        for c in members(cheaters & panel) {
            let draw = |s: &mut Stream, len| (0..8 * len / 23).map(|_| hash::below_q(s)).collect::<Vec<_>>();
            let pad = pad(plan, (at, &view), (&x.keys[c], j), draw);
            term.iter_mut()
                .zip(pad)
                .for_each(|(v, y)| *v = if j < c { ring::sub(*v, y) } else { ring::add(*v, y) });
        }
        add(j, &term, inverse(fq::lagrange(panel, j)));
    }
    sum
}

/// The least count of false values of rho, up to 5 M / 6, after which piece k of t gives the key.
fn least(x: &Key, k: usize, roles: (Set, Option<usize>)) -> String {
    let (g, from, most) = (x.record.group(), 1536 * k / x.p.m, (5 * x.p.m).div_ceil(6));
    let (a, t, mut m, mut b) =
        (rows_of(g.pk()[..32].try_into().unwrap()), g.t().as_flattened(), Vec::new(), Vec::new());
    for count in 1..=most {
        let rho = fixed::<32>("rho", count as u64);
        let other = rows_of(&rho);
        for (i, value) in (from..).zip(piece(x, k, roles, &rho)) {
            m.push(other(i).into_iter().zip(a(i)).map(|(x, y)| ring::sub(x, y)).collect());
            b.push(ring::sub(value, t[i]));
        }
        if m.len() >= 1280 && solve(m.clone(), b.clone()).is_some_and(|s| x.signs(&s)) {
            return format!("the key from {count}");
        }
    }
    format!("no key from {most}")
}

#[test]
fn a_copy_and_the_cheaters_open_t_on_a_false_rho() {
    let play = |&(cell, k): &(Cell, usize)| {
        let x = key(cell);
        let (p, h) = (x.p.inner, x.p.h);
        let (j, cheaters) = ((k + h) % p.n, p.arc(k, h));
        // A good helper stands between the cheaters and the copy.
        let pieces =
            || (1..=h + 1).map(|at| least(&x, at, (p.arc(0, h), Some(h + 1)))).collect::<Vec<_>>().join(", ");
        let apart = match p.n {
            3 => "among three each pair fills a panel".into(),
            _ => format!("a copy that fills no panel, on each piece that it sends: {}", pieces()),
        };
        format!(
            "{}, key generation, resumptions on a false rho. A copy and h cheaters fill a panel: {}. Controls: no copy, \
             {}; {}",
            x.title(),
            least(&x, k, (cheaters, Some(j))),
            least(&x, k, (cheaters, None)),
            apart
        )
    };
    let all = [((3, 1, 3, 2), 0), ((4, 1, 3, 2), 1), ((5, 2, 4, 3), 3), ((7, 2, 3, 3), 2)];
    outcome("outside-keys", &each(&all, play));
}

/// The value at the point -1 of the polynomials through the points of s_1 in the shares of these helpers.
fn from_shares(x: &Key, read: Set) -> bool {
    let mut s = vec![0; 1280];
    for a in members(read) {
        let points = wire::take_residues(&x.shares[a].encode()[GROUP_BYTES + 161..][..3680], 1280).unwrap();
        let by = fq::lagrange_at(read, a, 1);
        s.iter_mut().zip(points).for_each(|(s, y)| *s = ring::add(*s, ring::mul(by, y)));
    }
    x.signs(&s)
}

/// The rows of the enrolment of a set, plus all streams of this enrolment that the read holders and helpers can form. Their
/// pair keys come from the stores of read.
fn from_rows(x: &Key, read: &Key, signers: Set, (holders, helpers): (Set, Set)) -> bool {
    let (p, kid, mut s) = (&x.p, x.record.kid(), x.enrolled(signers as u64).s1.clone());
    let senders = &p.enrollers(signers as u64)[..p.keepers()];
    for (&a, i) in senders.iter().flat_map(|a| members(signers).into_iter().map(move |i| (a, i))) {
        let (j, mut r) = (p.m + i, vec![0; 1280]);
        let known = [(holders >> i & 1, j, a), (helpers >> a & 1, a, j)].into_iter().find(|y| y.0 == 1);
        if let Some((_, own, other)) = known {
            let (key, by) = (read.pairs[own].layer_key(kid, other), fq::lagrange_at(set(senders), a, 1));
            streams::mix_q(
                &mut streams::stream(&key, &Label::Enrol(*kid, signers as u64), streams::LONG, a, j),
                &mut r,
                true,
            );
            s.iter_mut().zip(r).for_each(|(s, y)| *s = ring::add(*s, ring::mul(by, y)));
        }
    }
    x.signs(&s)
}

#[test]
fn stores_of_helpers_or_holders_give_the_key() {
    let play = |&cell: &Cell| {
        let x = key(cell);
        let (p, count) =
            (x.p, |all: Vec<bool>| format!("{} of {}", all.iter().filter(|y| **y).count(), all.len()));
        let helpers = |size| count(sets(p.m, size, 0).into_iter().map(|s| from_shares(&x, s)).collect());
        let whole = count(sets(p.n, p.t, 0).into_iter().map(|s| from_rows(&x, &x, s, (s, 0))).collect());
        let beside = |s: Set| {
            sets(p.m, p.h, 0).into_iter().map(|c| from_rows(&x, &x, s, (s & (s - 1), c))).collect::<Vec<_>>()
        };
        let other = Key::new(cell, x.run + 1);
        let later = count(sets(p.n, p.t, 0).into_iter().map(|s| from_rows(&other, &x, s, (s, 0))).collect());
        format!(
            "{}. The key from shares: {} sets of h + 1 helpers, {} sets of h. From pair keys and the rows of an enrolment: \
             {whole} sets of T holders ({later} for a later key on these pair keys), and {} cases of T - 1 of them beside h helpers",
            x.title(),
            helpers(p.h + 1),
            helpers(p.h),
            count(sets(p.n, p.t, 0).into_iter().flat_map(beside).collect())
        )
    };
    outcome("outside-stores", &each(&[(3, 1, 3, 2), (4, 1, 3, 2), (5, 2, 4, 3), (7, 2, 3, 3)], play));
}
