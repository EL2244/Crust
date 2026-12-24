//! Lies in a batch, on seeds on which the honest batch passes. Most work with a rule of the engine dropped and fail
//! with all rules, and some pass, as the proofs allow.
#[allow(dead_code)]
#[path = "common/clear.rs"]
mod clear;
#[allow(dead_code)]
#[path = "common/deal.rs"]
mod deal;
#[path = "common/record.rs"]
mod record;
#[allow(dead_code)]
#[path = "common/rig.rs"]
mod rig;

use clear::Clear;
use mldsa::{Q, ring};
use nunatak_cores::Abort;
use nunatak_cores::items::{Name, Order};
use nunatak_cores::layout::{Fresh, Layout, Slot};
use nunatak_cores::profile::{BETA, CORE, Form, Profile};
use rig::{End, Moves, Rig};
use seed_engine::lab::Data;
use seed_engine::program::{Place, Plan, Wire, members};
use seed_engine::run::Run;
use seed_engine::{hash, rule, wire};
use std::sync::Mutex;

type Party<'a> = &'a (dyn Fn(usize, bool, &Layout, &mut Run) + Sync);
type Replies<'a> = &'a dyn Fn(usize, &Layout, &Plan, &mut [Vec<u8>]);

const HONEST: Party = &|_, _, _, _| {};
const TRUE: Replies = &|_, _, _, _| {};

struct Played {
    rig: Rig,
    order: Order,
    end: End,
    dither: Vec<i64>,
}

impl Played {
    fn passed(&self) -> bool {
        self.end.made.iter().all(|x| x.is_ok())
    }

    fn failed(&self) -> bool {
        self.end.made.iter().all(|x| matches!(x, Err(Abort::Test)))
    }

    fn clear(&self) -> Clear {
        clear::open(&self.rig, &self.order, &self.end, 0)
    }

    fn false_lifts(&self) -> (usize, usize) {
        self.clear().false_lifts(&self.rig, &self.dither)
    }
}

fn on(mut rig: Rig, order: Order, rules: u64, party: Party, replies: Replies) -> Played {
    let dither = Mutex::new(Vec::new());
    let both = |j, after, l: &Layout, run: &mut Run| {
        party(j, after, l, run);
        clear::note_dither(&dither, j, after, l, run);
    };
    let end = rig.play(
        &order,
        Moves { rules, party: &both, replies: &mut |r, l, plan, all| replies(r, l, plan, all) },
    );
    Played { rig, order, end, dither: dither.into_inner().unwrap() }
}

/// One attempt on new items. Parties with even numbers sign.
fn play(form: Form, f: usize, rules: u64, party: Party, replies: Replies) -> Played {
    let rig = Rig::new(form, f, 2 * f + 1, 3);
    let order = rig.fresh(1);
    on(rig, order, rules, party, replies)
}

/// The lie fails under all rules. It gives the run without the rule, which passes.
fn needs(rule: u64, form: Form, f: usize, party: Party, replies: Replies) -> Played {
    assert!(play(form, f, 0, HONEST, TRUE).passed() && play(form, f, 0, party, replies).failed());
    let without = play(form, f, rule, party, replies);
    assert!(without.passed());
    without
}

/// A rig after a first batch, and an order that carries all items of its attempt.
fn carried(form: Form, party: Party) -> (Played, Order) {
    let first = play(form, 1, 0, party, TRUE);
    let batch = first.end.seen.as_ref().unwrap().digest;
    let attempts = vec![(0..4).map(|index| Some(Name { batch, index })).collect()];
    let order = Order { signers: first.rig.signers, approvers: 0, attempts };
    (first, order)
}

/// Changes the bytes of a place in the replies to the listed parties.
fn alter(
    plan: &Plan,
    place: Place,
    round: usize,
    all: &mut [Vec<u8>],
    to: &[usize],
    with: impl Fn(&mut [u8]),
) {
    for &v in to.iter().filter(|_| round == plan.round(place)) {
        with(&mut all[v][plan.reply_at(place, v)]);
    }
}

fn residues(bytes: &mut [u8], with: impl Fn(usize, u32) -> u32) {
    let (old, mut new) = (wire::take_residues(bytes, bytes.len() * 8 / 23).unwrap(), Vec::new());
    wire::put_values(&mut new, &old.iter().enumerate().map(|(l, &x)| with(l, x)).collect::<Vec<_>>(), 23);
    bytes.copy_from_slice(&new);
}

fn number(run: &Run, bits: &[Wire], lane: usize) -> u32 {
    bits.iter()
        .enumerate()
        .map(|(i, &w)| ((run.known_bits(w)[lane / 64] >> (lane % 64) & 1) as u32) << i)
        .sum()
}

fn enter(run: &mut Run, bits: &[Wire], values: &[u32]) {
    for (i, &w) in bits.iter().enumerate() {
        let mut plane = vec![0u64; values.len().div_ceil(64)];
        values.iter().enumerate().for_each(|(l, x)| plane[l / 64] |= ((x >> i & 1) as u64) << (l % 64));
        *run.values_mut(w) = Data::Words(plane);
    }
}

/// Dealer number i enters other bits for its summand of the blocks, with arcs that fit them.
fn redeal(run: &mut Run, new: &Fresh, i: usize, with: impl Fn(u32) -> u32) {
    let lanes = run.plan().count(new.xi[i]);
    let bits: Vec<u32> = (0..lanes).map(|l| with(number(run, &new.inputs[i][..23], l))).collect();
    let arcs: Vec<u32> = bits.iter().map(|b| ((b >> 10).wrapping_sub(*b) & 15) >> 1).collect();
    enter(run, &new.inputs[i][..23], &bits);
    enter(run, &new.inputs[i][23..], &arcs);
}

fn dealt(i: usize, j: usize, after: bool, l: &Layout, run: &Run) -> bool {
    after && run.done() == 0 && l.roles.order[i] == j
}

fn handed(run: &mut Run, place: Place) -> &mut Vec<u32> {
    let Data::Residues(terms) = run.handed_mut(place) else { panic!("terms") };
    terms
}

#[test]
fn a_false_tie_moves_the_cut() {
    for (form, f) in [(Form::Exact, 1), (Form::Coarse, 4)] {
        let party: Party = &|j, after, l, run| {
            if dealt(0, j, after, l, run) {
                redeal(run, l.slots[0].blocks.as_ref().unwrap(), 0, |b| (b + (1 << 18)) % (1 << 23));
            }
        };
        assert!(needs(rule::LINK_SUMS, form, f, party, TRUE).false_lifts().1 > 5);
    }
}

#[test]
fn lies_fail_in_each_slot_of_the_exact_form() {
    lies_fail_in_each_slot(Form::Exact);
}

#[test]
fn lies_fail_in_each_slot_of_the_coarse_form() {
    lies_fail_in_each_slot(Form::Coarse);
}

/// False ties, arcs, products and roundings, and in the exact form false pieces of masks and squares.
fn lies_fail_in_each_slot(form: Form) {
    let p = Profile::packed(form, 3, 3).unwrap();
    let play = |rules, party: Party, replies: Replies| {
        let rig = Rig::of(p);
        let order = rig.fresh(1);
        on(rig, order, rules, party, replies)
    };
    assert!(play(0, HONEST, TRUE).passed());
    let needs = |rule, party: Party, replies: Replies| {
        assert!(play(0, party, replies).failed() && play(rule, party, replies).passed());
    };
    let to: Vec<usize> = (0..p.n).collect();
    for s in 0..p.slots {
        let tie: Party = &|j, after, l, run| {
            if dealt(0, j, after, l, run) {
                redeal(run, l.slots[s].blocks.as_ref().unwrap(), 0, |b| (b + (1 << 18)) % (1 << 23));
            }
        };
        needs(rule::LINK_SUMS, tie, TRUE);
        let flip = |w: fn(&Slot) -> Wire, signer: bool| {
            move |j: usize, after: bool, l: &Layout, run: &mut Run| {
                if dealt(if signer { p.n - p.t() } else { 0 }, j, after, l, run) {
                    let Data::Words(bits) = run.values_mut(w(&l.slots[s])) else { panic!() };
                    bits[0] ^= 0xff;
                }
            }
        };
        needs(rule::CLAIMS, &flip(|x| x.blocks.as_ref().unwrap().inputs[0][23], false), TRUE);
        let lie = |place: fn(&Slot, &Plan) -> Place, with: fn(&mut [u8])| {
            let to = &to;
            move |round: usize, l: &Layout, plan: &Plan, all: &mut [Vec<u8>]| {
                alter(plan, place(&l.slots[s], plan), round, all, to, with)
            }
        };
        let product = |x: &Slot, plan: &Plan| plan.place_of(*x.blocks.as_ref().unwrap().kept.last().unwrap());
        needs(rule::KEPT_ROWS, HONEST, &lie(product, |b| b[0] ^= 0xff));
        let g = |x: &Slot, plan: &Plan| plan.place_of_public(x.nonces.as_ref().unwrap().g[1]);
        needs(rule::OPEN_ROWS, HONEST, &lie(g, |b| b[0] ^= 0xff));
        if form == Form::Coarse {
            continue;
        }
        needs(rule::LINK_SUMS, &flip(|x| x.masks.as_ref().unwrap().pieces[0].1.inputs[0], true), TRUE);
        let square = |x: &Slot, plan: &Plan| plan.place_of_public(x.masks.as_ref().unwrap().joint.unwrap().1);
        needs(
            rule::OPEN_ROWS,
            HONEST,
            &lie(square, |b| residues(b, |l, x| ring::mul(x, 1 + 3 * (l == 0) as u32))),
        );
        // A reply that is no square stops the batch at once.
        let none = lie(square, |b| residues(b, |l, x| ring::mul(x, 1 + 9 * (l == 0) as u32)));
        let stopped = play(rule::OPEN_ROWS, HONEST, &none);
        assert!(stopped.failed() && stopped.end.seen.is_none());
    }
}

#[test]
fn the_smaller_preimage_is_allowed() {
    let moved = Mutex::new(0);
    let party: Party = &|j, after, l, run| {
        if let Some(i) = (0..2).find(|&i| dealt(i, j, after, l, run)) {
            let smaller = |b: u32| (b.is_multiple_of(1024) && b > 0) as u32;
            redeal(run, l.slots[0].blocks.as_ref().unwrap(), i, |b| {
                *moved.lock().unwrap() += smaller(b);
                b - smaller(b)
            });
        }
    };
    let played = play(Form::Exact, 2, 0, party, TRUE);
    assert!(played.passed() && played.false_lifts() == (0, 0) && *moved.lock().unwrap() > 0);
}

#[test]
fn ties_of_two_dealers_cancel_under_one_weight() {
    // One dealer enters each residue plus 2^20, and the other each residue less 2^20.
    let party: Party = &|j, after, l, run| {
        if let Some(i) = (0..2).find(|&i| dealt(i, j, after, l, run)) {
            redeal(run, l.slots[0].blocks.as_ref().unwrap(), i, |b| {
                let x = ring::add(b - (b >> 10), [1 << 20, Q - (1 << 20)][i]);
                (x + x / 1023).min((1 << 23) - 1)
            });
        }
    };
    needs(rule::TIE_WEIGHTS, Form::Coarse, 2, party, TRUE);
}

#[test]
fn a_false_arc_needs_the_own_claims() {
    let party: Party = &|j, after, l, run| {
        if dealt(0, j, after, l, run) {
            let Data::Words(arc) = run.values_mut(l.slots[0].blocks.as_ref().unwrap().inputs[0][23]) else {
                panic!()
            };
            arc[0] ^= 0xff;
        }
    };
    assert_eq!(needs(rule::CLAIMS, Form::Exact, 1, party, TRUE).false_lifts(), (0, 8));
}

#[test]
fn false_carries_and_products_need_the_rows_of_kept_places() {
    let replies: Replies = &|round, l, plan, all| {
        let highest = *l.slots[0].blocks.as_ref().unwrap().kept.last().unwrap();
        alter(plan, plan.place_of(highest), round, all, &[0, 1, 2], |b| b.fill(!b[0]));
    };
    assert!(needs(rule::KEPT_ROWS, Form::Exact, 1, HONEST, replies).false_lifts().1 > 50);
}

#[test]
fn a_false_or_split_rounding_of_the_nonce_fails() {
    let lie = |to: &'static [usize]| {
        move |round: usize, l: &Layout, plan: &Plan, all: &mut [Vec<u8>]| {
            let place = plan.place_of_public(l.slots[0].nonces.as_ref().unwrap().g[1]);
            alter(plan, place, round, all, to, |b| b[0] ^= 3);
        }
    };
    for form in [Form::Exact, Form::Coarse] {
        assert_eq!(needs(rule::OPEN_ROWS, form, 1, HONEST, &lie(&[0, 1, 2])).false_lifts().0, 2);
        assert!(play(form, 1, rule::OPEN_ROWS, HONEST, &lie(&[2])).failed());
    }
}

/// m' as the values in the clear give it, at its largest.
fn largest_mask(played: &Played) -> i64 {
    let excess = played.clear().excess(&played.rig);
    (0..CORE).map(|l| (excess[l] - played.dither[l]) / 16).max().unwrap()
}

#[test]
fn a_false_term_or_sum_of_the_exact_difference_fails() {
    let party: Party = &|j, after, l, run| {
        if j == 2 && after && run.done() == 0 {
            handed(run, l.difference.0).iter_mut().for_each(|x| *x = ring::add(*x, 300));
        }
    };
    let played = needs(rule::LINK_SUMS, Form::Exact, 1, party, TRUE);
    assert!(largest_mask(&played) > 300 && played.rig.p.mask_sums().1 < 300);
    let lie = |to: &'static [usize]| {
        move |round: usize, l: &Layout, plan: &Plan, all: &mut [Vec<u8>]| {
            alter(plan, l.difference.0, round, all, to, |b| residues(b, |_, x| ring::add(x, 300)));
        }
    };
    assert!(largest_mask(&needs(rule::LINK_SUMS, Form::Exact, 1, HONEST, &lie(&[0, 1, 2]))) > 300);
    assert!(play(Form::Exact, 1, rule::LINK_SUMS, HONEST, &lie(&[0])).failed());
}

#[test]
fn any_bits_of_a_mask_name_a_value_in_range() {
    // A signer enters ones for all inputs of v in m' and moves its term by the same amount, or by one more.
    for more in [0, 1] {
        let party: Party = &|j, after, l, run| {
            if j == 2 && after && run.done() == 0 {
                let weighed = &l.slots[0].masks.as_ref().unwrap().pieces[1].1.weighed()[..4];
                let bits: Vec<Wire> = weighed.iter().map(|x| x.0).collect();
                let value = |n: u32| (0..4).map(|i| (n >> i & 1) * weighed[i].1).sum::<u32>();
                let moved: Vec<u32> = (0..CORE).map(|l| value(15) - value(number(run, &bits, l))).collect();
                enter(run, &bits, &[15; CORE]);
                let terms = handed(run, l.difference.0);
                terms.iter_mut().zip(moved).for_each(|(x, d)| *x = ring::add(*x, d + more));
            }
        };
        let played = play(Form::Exact, 1, 0, party, TRUE);
        assert!(if more == 0 {
            largest_mask(&played) == played.rig.p.mask_sums().1
        } else {
            played.failed()
        });
    }
}

#[test]
fn a_false_square_gives_a_joint_mask_out_of_range() {
    let lie = |factor: u32| {
        move |round: usize, l: &Layout, plan: &Plan, all: &mut [Vec<u8>]| {
            let place = plan.place_of_public(l.slots[0].masks.as_ref().unwrap().joint.unwrap().1);
            let to: Vec<usize> = (0..13).collect();
            alter(plan, place, round, all, &to, |b| {
                residues(b, |l, x| if l == 0 { ring::mul(x, factor) } else { x })
            });
        }
    };
    let played = needs(rule::OPEN_ROWS, Form::Exact, 6, HONEST, &lie(4));
    let low = played.clear().excess(&played.rig)[0] - played.dither[0];
    assert!(low % 16 != 0 || low < 0 || low > 16 * played.rig.p.mask_sums().1);
    // A reply that is no square stops the batch at once, and a zero takes a spare and then fails its row.
    let stopped = play(Form::Exact, 6, rule::OPEN_ROWS, HONEST, &lie(10));
    assert!(stopped.failed() && stopped.end.seen.is_none());
    needs(rule::OPEN_ROWS, Form::Exact, 6, HONEST, &lie(0));
}

/// The places whose lift is false though x lies inside the window by a margin of 16 beta on each side.
fn inside(played: &Played, clear: &Clear) -> usize {
    let (ranges, q) = (played.rig.p.places().1, Q as i64);
    let place = |l: usize| {
        let x = (clear.x[l] as i64 - clear.rest[l], ranges[l].block);
        let within = x.0 >= x.1.1 + 16 * BETA && x.0 < q - x.1.0 - 16 * BETA;
        within && clear::lift(clear.x[l], played.dither[l], 16, clear.w1[l]) != clear.x[l] as i64
    };
    (0..CORE).filter(|&l| place(l)).count()
}

#[test]
fn an_index_from_the_coordinator_would_move_the_cut() {
    // No message carries J in the exact form. If all took other digits, the verdict would pass.
    let party: Party = &|_, after, l, run| {
        if after && run.done() == run.plan().ready_public(l.slots[0].j[0]) {
            let flipped = run.public_bits(l.slots[0].j[12]).iter().map(|x| !x).collect();
            run.give_public(l.slots[0].j[12], flipped);
        }
    };
    let (honest, moved) = (play(Form::Exact, 1, 0, HONEST, TRUE), play(Form::Exact, 1, 0, party, TRUE));
    assert!(inside(&honest, &honest.clear()) == 0 && moved.passed() && inside(&moved, &moved.clear()) > 100);
}

#[test]
fn a_coarse_index_lies_on_its_grid() {
    let longer: Replies = &|round, l, plan, all| {
        for v in (0..3).filter(|_| round == plan.round(l.difference.0)) {
            let end = plan.reply_at(l.difference.0, v).end;
            all[v].splice(end..end, [0; CORE / 8]);
        }
    };
    let refused = play(Form::Coarse, 1, 0, HONEST, longer);
    assert!(refused.end.made.iter().all(|x| matches!(x, Err(Abort::Malformed))));
    // Any index on the grid passes and keeps the lifts true. One cell beside the grid does not.
    let other: Replies = &|round, l, plan, all| {
        alter(plan, l.difference.0, round, all, &[0, 1, 2], |b| {
            b.iter_mut().rev().take(1700).for_each(|x| *x ^= 0x5a)
        });
    };
    let played = play(Form::Coarse, 1, 0, HONEST, other);
    let mut clear = played.clear();
    assert!(played.passed() && inside(&played, &clear) == 0);
    clear.x.iter_mut().for_each(|x| *x = (*x + 16 * ((Q - 1) >> 10)) % Q);
    assert!(inside(&played, &clear) > 5);
}

#[test]
fn a_false_coarse_term_is_a_known_shift() {
    let party: Party = &|j, after, l, run| {
        if j == 0 && after && run.done() + 1 == run.plan().round(l.difference.0) {
            handed(run, l.difference.0).iter_mut().for_each(|x| *x = ring::add(*x, 100_000));
        }
    };
    let played = play(Form::Coarse, 1, 0, party, TRUE);
    assert!(played.passed() && played.false_lifts() == (0, 0));
    let excess = played.clear().excess(&played.rig);
    assert!(excess.iter().all(|e| (e / 16 - 100_000).abs() < 21_000));
}

#[test]
fn a_void_stands_in_all_views() {
    let void = |replies: Replies| {
        let (first, order) = carried(Form::Coarse, HONEST);
        let key = seed_engine::keys::Keys::decode(&first.rig.keys[0].encode()).unwrap();
        // The cut place is the first place of round 1, so its pad is the first value of the stream.
        let party: Party = &|j, after, l, run| {
            if j == 0 && after && run.done() == 0 {
                let pad = hash::below_q(&mut key.pair_stream(2, "seed-engine/pad", &[&[1, 0], &run.rid()]));
                handed(run, l.difference.0)[0] = ring::sub(Q - 1, pad);
            }
        };
        on(first.rig, order, 0, party, replies)
    };
    let played = void(TRUE);
    assert!(played.end.seen.as_ref().unwrap().attempts[0].0);
    assert!(clear::parts(&played.rig, &played.end, 0).iter().all(|a| a.void));
    let dropped: Replies =
        &|round, l, plan, all| alter(plan, l.difference.0, round, all, &[1, 2], |b| b[0] = 0);
    assert!(void(dropped).failed());
}

#[test]
fn an_old_dither_would_show_carries() {
    for form in [Form::Exact, Form::Coarse] {
        let share = |old: bool| {
            let kept = Mutex::new(vec![Vec::new(); 3]);
            let keep: Party = &|j, after, l, run| {
                if !after && run.done() == 0 {
                    let both = |&w: &Wire| (run.bits(w).to_vec(), run.known_bits(w).to_vec());
                    kept.lock().unwrap()[j] = l.slots[0].dithers.iter().map(both).collect();
                }
            };
            let (first, order) = carried(form, keep);
            let before = first.clear();
            let again: Party = &|j, after, l, run| {
                let now = old && !after && run.done() == 0;
                for (&w, x) in l.slots[0].dithers.iter().zip(&kept.lock().unwrap()[j]).filter(|_| now) {
                    *run.points_mut(w) = Data::Words(x.0.clone());
                    *run.values_mut(w) = if x.1.is_empty() { Data::None } else { Data::Words(x.1.clone()) };
                }
            };
            let second = on(first.rig, order, 0, again, TRUE);
            // W is the top of the core plus the dither plus a carry, so under one dither two values differ by a carry.
            let (now, w) =
                (second.clear(), |c: &Clear, l: usize| (0..4).map(|e| c.w[e][l] << e).sum::<u32>());
            (0..CORE).filter(|&l| (w(&now, l) + 17 - w(&before, l)) % 16 < 3).count()
        };
        assert!(share(true) == CORE && share(false) < CORE / 4);
    }
}

#[test]
fn a_known_dither_would_show_where_the_block_wraps() {
    // The opened value is x - 16 e modulo q for e = c s_2. With U', w_1 gives the lift modulo 16, and so each wrap, which
    // shows the sign of e. Without the dither of one signer the guess is blind.
    let own = Mutex::new(Vec::new());
    let party: Party = &|j, after, l, run| {
        if j == 0 {
            clear::note_dither(&own, j, after, l, run);
        }
    };
    let played = play(Form::Coarse, 1, 0, party, TRUE);
    let (clear, own, q) = (played.clear(), own.into_inner().unwrap(), Q as i64);
    let right = |dither: &[i64]| {
        let place = |l: usize| {
            let (lift, e) =
                (clear::lift(clear.x[l], played.dither[l], 16, clear.w1[l]), [q / 32, -q / 32][l % 2]);
            let opened = (lift - 16 * e).rem_euclid(q);
            (dither[l] - clear.w1[l] - opened).rem_euclid(16) == ((lift - 16 * e - opened) / q).rem_euclid(16)
        };
        (0..CORE).filter(|&l| place(l)).count()
    };
    assert_eq!(played.false_lifts().1, 0);
    assert!(right(&played.dither) == CORE && right(&own) < CORE / 8);
}

#[test]
fn one_mask_for_two_tags_shows_a_form_in_the_key() {
    // The coordinator reads the replies of loose places. Under one mask their difference is a form in K_v.
    let shows = |rules| {
        let rig = Rig::new(Form::Coarse, 1, 3, 3);
        let order = rig.fresh(2);
        let played = on(rig, order, rules, HONEST, TRUE);
        let parts = [0, 1].map(|k| clear::parts(&played.rig, &played.end, k));
        let (_, _, [.., key], _) = played.rig.shares[members(played.rig.signers)[0]].opened();
        let form = |k| {
            let clear = clear::open(&played.rig, &played.order, &played.end, k);
            let (mut a, mut b) = (clear::polys::<5>(&clear.xi), clear::polys::<6>(&clear.core));
            a.iter_mut().chain(&mut b).for_each(ring::ntt);
            let slots: Vec<_> = (0..256).map(|s| nunatak_cores::key::slot(&a, &b, s)).collect();
            seed_engine::fq::F::dot(key, &slots)
        };
        parts[0][0].shown.0.minus(&parts[1][0].shown.0) == form(0).minus(&form(1))
    };
    assert!(shows(rule::LOOSE_MASKS) && !shows(0));
}

#[test]
fn a_shifted_tag_passes_the_batch_and_no_longer_fits() {
    let replies: Replies =
        &|round, l, plan, all| alter(plan, l.tags[0].bits.0, round, all, &[0], |b| b[0] ^= 1);
    let played = play(Form::Exact, 1, 0, HONEST, replies);
    let mine = clear::parts(&played.rig, &played.end, 0);
    assert!(!played.clear().tagged(&played.rig, &mine, 0) && played.clear().tagged(&played.rig, &mine, 1));
}

#[test]
fn an_item_in_another_part_is_refused() {
    let (first, mut order) = carried(Form::Exact, HONEST);
    order.attempts[0].swap(1, 2);
    let played = on(first.rig, order, 0, HONEST, TRUE);
    assert!(played.end.made.iter().all(|x| matches!(x, Err(Abort::Used))));
    let (first, order) = carried(Form::Exact, HONEST);
    assert!(on(first.rig, order, 0, HONEST, TRUE).passed());
}

/// Each signer knows the three carried bits of its own dither, and no other party knows them.
#[test]
fn a_carried_bit_keeps_its_owner() {
    let (first, order) = carried(Form::Exact, HONEST);
    let (signers, seen) = (seed_engine::program::members(order.signers), Mutex::new(0));
    let look: Party = &|j, after, l, run| {
        for (i, &w) in l.slots[0].carried[0].iter().enumerate().filter(|_| after && run.done() == 0) {
            assert_eq!(run.known_bits(w).is_empty(), signers[i / 3] != j);
            *seen.lock().unwrap() += 1;
        }
    };
    assert!(on(first.rig, order, 0, look, TRUE).passed());
    assert_eq!(*seen.lock().unwrap(), 3 * 6);
}
