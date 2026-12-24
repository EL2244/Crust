//! Repeated bytes, a copied process and T stores give the engine key of glaze-lasting, and this key opens the coins of
//! recorded pools. In pools all parties run the crate on the form for use, with a dealt key and dealt stores, at 5 of 5.
//!
//! Party 0 is honest. The coordinator and the four other signers are corrupt, and they repeat their own bytes. A start
//! of party 0 on its old bytes and count repeats noise, masks and pieces of tosses, as a copy does. So the first run
//! shows the matrix G of the next ones. There party 1 adds a shift to its samples and commits to masks that cancel G
//! times the shift, and all tests of party 0 pass. Two shares of a product then differ by twice the shift times the
//! phase. A shift by 2^57 gives the phase modulo P, and one by 2^116 gives the rest. The key takes 32 samples.
#![cfg(feature = "lasting")]
#[allow(dead_code)]
#[path = "lasting_pool/desk.rs"]
mod desk;
#[allow(dead_code)]
#[path = "lasting_pool/moves.rs"]
mod moves;
#[path = "lasting_pool/openings.rs"]
mod openings;

use attacks_glaze::report;
use desk::{Run, Seat, World, each};
use glaze::params::UNITS_PER_LN2;
use glaze_joined::sign::Approval;
use glaze_lasting::code;
use glaze_lasting::coordinator::{Block, commit_request};
use glaze_lasting::layout::Layout;
use glaze_lasting::matrix::Matrix;
use glaze_lasting::params::{COLUMNS, DEGREE, FREE, Form, product_bits};
use glaze_lasting::program::comb;
use glaze_lasting::ring::{self, Vectors};
use glaze_lasting::zq::{self, Zq};
use moulin_core::field::{Fp, P};
use moulin_core::pack::read_values;
use moulin_mpc::ring::I192;
use moulin_mpc::wire::Vector;
use moves::{agree, over_p, part, term, whole, zero};

const RANK: usize = 32;
const SET: [usize; 5] = [0, 1, 2, 3, 4];
/// The steps of 2^57 in the two shifts.
const SHORT: u128 = 1;
const LONG: u128 = 1 << 59;

fn layout(w: &World, blocks: usize, groups: usize) -> Layout {
    let row = &w.group.row;
    Layout::new(row.core.per_block, blocks, groups, row.core.chain, row.comb, true).expect("a layout")
}

fn minus_q() -> Fp {
    -Fp::reduce_wide((1 << 88) % P as u128 * (1 << 44) - zq::FOLD as u128)
}

/// What cheaters keep of a run up to the products.
struct Branch {
    run: Run,
    g: Matrix,
    vectors: Vectors,
    /// The sample of party 0 with no pad, the sum of all samples and the shift of each sample.
    bare: Vec<Zq>,
    ct: Vec<Zq>,
    by: Vec<Zq>,
    /// The products of party 0 as sent, and the cheaters' shares of the pad on them.
    sent: Vec<u64>,
    pad: Vec<Zq>,
    /// The cheaters' shares of all slots, summed.
    theirs: Vec<Fp>,
}

/// A pool up to the products, on a count and a byte for each party.
fn branch(
    w: &World,
    seats: &mut [Seat],
    shape: &Layout,
    coins: [(u64, u8); 5],
    moved: Option<(u128, &Matrix)>,
) -> Result<Branch, String> {
    let (request, n) = (w.request(&seats[1], shape.blocks, shape.groups), shape.plan(5).opened.len());
    let cheaters = Vec::from_iter((1..5).map(|i| w.pairs(i)));
    let ended =
        |seats: &[Seat], why| format!("{why:?}, marks {:?}", seats[0].loaded.marked().expect("written"));
    let mut run = Run::start(seats, &request, |p| coins[p]);
    run.upto(seats, 1).map_err(|why| ended(seats, why))?;
    let (at, sid, mut by) = (256 + 48 * shape.blocks + 64, run.hub.public().sid, vec![Zq::ZERO; n / DEGREE]);
    if let Some((steps, g)) = moved {
        let (digest, (samples, handed)) =
            (seats[1].signer.seen().1, run.open()[1][at..].split_at_mut(n * 75 / 8));
        by = moves::shift(samples, n, steps);
        let mask = |(r, x): (usize, Zq)| seats[1].signer.session().moved(r, -x);
        let gains = Vec::from_iter(moves::projected(g, &by).into_iter().enumerate().map(mask));
        let add = |d: &mut [Zq]| {
            gains.iter().for_each(|(row, gain)| (0..COLUMNS).for_each(|c| d[COLUMNS * row + c] += gain[c]))
        };
        for (other, part) in [0, 2, 3, 4].into_iter().zip(handed.chunks_mut(handed.len() / 4)) {
            moves::rehand(&cheaters[0], other, (1, &digest), part, add, &[]);
        }
    }
    let shares = Vec::from_iter(seats[1..].iter_mut().map(|x| x.signer.seen().0[0].clone()));
    run.upto(seats, 5).map_err(|why| ended(seats, why))?;
    let (digest, g) = (seats[1].signer.seen().1, Matrix::read(&run.toss(1), n));
    let vectors = Vectors::new(seats[1].loaded.name(), &sid, n / DEGREE, RANK);
    // The process of party 1 would refuse its own shift. Party 2 hands it an opening that fits, on the digits of party 1.
    let (rows, other) = ((48 + 10 * shape.groups).div_ceil(12), &mut seats[2]);
    let on = (zq::lagrange(&SET, 2, 0), &other.loaded.facing(1).0.tags, other.signer.session().inner().0[7]);
    let (chi, mut tags) = moves::early(&vectors, &g, &run.toss(2), on, rows);
    let more = code::complete(&[Zq::ZERO; FREE], -zq::dot(&chi, &moves::projected(&g, &by)));
    let (digits, size) = (&seats[1].loaded.facing(2).1.held.digits, run.open()[2].len() / 4);
    (FREE..COLUMNS).for_each(|c| tags[c] += Zq::from_u64(digits[c] as u64) * more[c]);
    moves::reopen(&cheaters[1], 1, &digest, &mut run.open()[2][size..2 * size], &more, tags);
    run.upto(seats, 6).map_err(|why| ended(seats, why))?;
    let all = Vec::from_iter(run.sent[1].iter().map(|m| moves::samples(&m[at..], n)));
    let (pads, bits) = (zero(&cheaters, "glaze-lasting/sample", &sid, n), product_bits(5));
    Ok(Branch {
        bare: (0..n).map(|i| whole(all[0][i], 1) + pads[i]).collect(),
        ct: (0..n).map(|i| whole(all.iter().map(|m| m[i]).sum(), 5)).collect(),
        sent: Vector { count: n, bits, modulus: 1 << bits }.read_words(&run.sent[6][0]),
        pad: zero(&cheaters, "glaze-lasting/product", &digest, n),
        theirs: (0..n).map(|i| shares.iter().fold(Fp::ZERO, |sum, x| sum + x[i])).collect(),
        run,
        g,
        vectors,
        by,
    })
}

/// For each coefficient, twice the shift times the phase, over P, up to the rounding of two shares.
fn gap(first: &Branch, other: &Branch) -> Vec<Zq> {
    let (bits, over) = (product_bits(5), over_p());
    let one = |i: usize| {
        let (by, top) =
            (other.by[i / DEGREE], if i.is_multiple_of(DEGREE) { other.by[i / DEGREE] } else { Zq::ZERO });
        let known = (by + by) * (first.ct[i] - first.bare[i]) + by * top + first.pad[i] - other.pad[i];
        term(other.sent[i].wrapping_sub(first.sent[i]) & ((1 << bits) - 1), bits) - known * over
    };
    (0..first.sent.len()).map(one).collect()
}

/// The phase modulo P, from a short shift.
fn low(first: &Branch, short: &Branch) -> Vec<Fp> {
    let factor = minus_q() * Fp::reduce(1 << 58).inv();
    gap(first, short).into_iter().map(|x| Fp::reduce(part(x, P)) * factor).collect()
}

/// The samples of party 0 less their whole phase, from the phase modulo P and a long shift.
fn keyed(first: &Branch, low: &[Fp], long: &Branch) -> Vec<Zq> {
    let one = |(i, (x, low)): (usize, (Zq, &Fp))| {
        let (low, by) = (Zq::from_u64(low.value()), long.by[i / DEGREE]);
        let high = part(x - (by + by) * low * over_p(), 1 << 15) as i64;
        first.bare[i] - low - Zq::from_i64((high + (1 << 14)) % (1 << 15) - (1 << 14)) * Zq::from_u64(P)
    };
    gap(first, long).into_iter().zip(low).enumerate().map(one).collect()
}

/// The engine key from the weighted shares in the stores of these parties, and a further term.
fn key_from(disks: &[[Vec<u8>; 2]], parties: &[usize], set: &[usize], mut sum: Vec<Zq>) -> Vec<i64> {
    for &j in parties {
        // The share follows a head of 198 bytes, and it is read with no key and no list of marks.
        let share = zq::unpack(&disks[j][0][198..][..zq::bytes(sum.len())], sum.len()).expect("a share");
        let weight = zq::lagrange(set, set.iter().position(|&x| x == j).expect("a member"), 0);
        sum.iter_mut().zip(share).for_each(|(x, s)| *x += weight * s);
    }
    let small = |x: I192| if x.above(I192::pow2(8)) == 0 { x.low_i64() } else { i64::MAX };
    sum.iter().map(|x| small(x.centred())).collect()
}

/// A pool in which all follow the steps, up to Score on six blocks. From the relayed bytes and a key: the values read
/// for coins that are values of the coin, and the summed scores that are read right.
fn recorded(w: &World, key: &[i64]) -> String {
    let (mut seats, shape, row) = (w.seats(), layout(w, 6, 1), w.group.row.core);
    let (request, n) = (w.request(&seats[0], 6, 1), shape.plan(5).opened.len());
    let mut run = Run::start(&mut seats, &request, |p| (9, p as u8 + 11));
    run.upto(&mut seats, request.rounds()).expect("a pool");
    let public = run.hub.public();
    let all = Vec::from_iter(run.sent[1].iter().map(|m| moves::samples(&m[256 + 6 * 48 + 64..], n)));
    let vectors = Vectors::new(seats[0].loaded.name(), &public.sid, n / DEGREE, RANK);
    let keyed = moves::inner(&vectors, &Vec::from_iter(key.iter().map(|&x| Zq::from_i64(x))));
    let phase = |i: usize| (whole(all.iter().map(|m| m[i]).sum(), 5) - keyed[i]).centred().low_i64();
    let slots = ring::slots(&Vec::from_iter((0..n).map(phase)));
    let (mut found, mut truth) = (Vec::new(), Vec::new());
    for b in 0..6 {
        let cells =
            each(&mut seats, |_, x| x.signer.commit(&x.loaded, &commit_request(&public, b), &[7; 32]));
        let cells = Vec::from_iter(cells.into_iter().map(|x| x.expect("cells")));
        let mut block = Block::new(&w.group, &public, b, &cells).expect("a block");
        let (approved, ask) =
            (Approval { key: &w.group.digest, set: &SET, message: b"m" }, block.reveal_request());
        let seeds = each(&mut seats, |_, x| x.signer.reveal(&x.loaded, &ask, &approved).expect("a seed"));
        assert!(block.take_seeds(b"m", &seeds));
        let ask = block.score_request((0..2).map(|k| block.steer(k)).collect());
        let scores = each(&mut seats, |_, x| x.signer.score(&x.loaded, &ask, &[8; 32]).expect("scores"));
        for k in 0..2 {
            let sum = scores.iter().fold(Fp::ZERO, |x, s| x + read_values::<Fp>(s)[k]);
            let share = |x: &mut Seat| Fp::reduce(x.signer.block_view(b).1[k].to_u64());
            found.push(sum - slots[shape.plain(2 * b + k)]);
            truth.push(seats.iter_mut().fold(sum, |x, s| x - share(s)));
        }
    }
    let last = read_values::<Fp>(&run.replies.last().expect("replies")[0]);
    let (step, far) = (UNITS_PER_LN2, w.group.follows.far);
    let on = |x: u64| comb(shape.index).contains(&x);
    let is_coin = |e: u64| on(e.wrapping_sub(far)) || on(e % step) && e / step < row.chain as u64;
    let coins = (0..12).filter(|&k| is_coin((last[k] + slots[shape.plain(k)]).value())).count();
    format!("coins {coins} of 12, summed scores {}", agree(&found, &truth))
}

/// Seats with new processes for the cheaters alone.
fn kept(w: &World, seats: &mut Vec<Seat>) {
    seats.truncate(1);
    seats.extend((1..5).map(|i| w.seat(i)));
}

fn end(x: Result<Branch, String>) -> String {
    x.err().unwrap_or("products leave".into())
}

/// A pool of 88 blocks has 32 samples on coins alone. The first run is honest to its end. In the second one the opened
/// squares change too, and the openings of both runs then show all slots, which are the phase modulo P.
#[test]
fn one_repeat_on_a_large_pool_gives_the_engine_key() {
    let w = World::new(Form::LATE);
    let (shape, coins, count) = (layout(&w, 88, 1), [1, 2, 3, 4, 5].map(|x| (0, x)), RANK * DEGREE);
    let mut seats = w.seats();
    let mut first = branch(&w, &mut seats, &shape, coins, None).expect("a run");
    let truth = seats[0].signer.seen().0[0][..count].to_vec();
    let old = openings::opened(&mut first.run, &mut seats, &shape, None);
    seats = w.seats();
    let mut second = branch(&w, &mut seats, &shape, coins, Some((LONG, &first.g))).expect("a run");
    let new = openings::opened(&mut second.run, &mut seats, &shape, Some((&old.0, minus_q())));
    let slots = openings::slots(&shape, w.group.follows.far, &old, &new);
    let own = Vec::from_iter((0..count).map(|i| slots[i] - first.theirs[i]));
    report("one repeat: shares of slots", &agree(&own, &truth), "8192 of 8192");
    let mut right = keyed(&first, &ring::from_slots(&own), &second);
    right.resize(first.bare.len(), Zq::ZERO);
    let key = key_from(&w.disks, &SET[1..], &SET, moves::solve(&[(&first.vectors, right)], RANK));
    report("one repeat: engine key", &agree(&key, &w.engine_key), "8192 of 8192");
    report("this key on a recorded pool", &recorded(&w, &key), "coins 12 of 12, summed scores 12 of 12");
    let mut other = key.clone();
    other[0] += 1;
    report("control, one entry moved", &recorded(&w, &other), "coins 0 of 12, summed scores 0 of 12");
}

/// Pools of five blocks and two groups have four samples. Party 1 changes its bytes for eight names, which take turns,
/// so one process of party 0 serves all starts.
#[test]
fn repeats_on_small_pools_give_the_engine_key() {
    let w = World::new(Form::LATE);
    let (shape, mut seats) = (layout(&w, 5, 2), w.seats());
    let mut start = |name: usize, own: (u64, u8), last: u8, moved: Option<(u128, &Matrix)>| {
        kept(&w, &mut seats);
        branch(&w, &mut seats, &shape, [own, (0, 10 + name as u8), (0, 3), (0, 4), (0, last)], moved)
    };
    let first = Vec::from_iter((0..8).map(|k| start(k, (0, 1), 5, None).expect("a run")));
    let mut again = |steps| Vec::from_iter((0..8).map(|k| start(k, (0, 1), 5, Some((steps, &first[k].g)))));
    let (short, long) = (again(SHORT), again(LONG));
    let read = |k: usize| {
        let (short, long) = (short[k].as_ref().expect("a run"), long[k].as_ref().expect("a run"));
        (&first[k].vectors, keyed(&first[k], &low(&first[k], short), long))
    };
    let key = key_from(&w.disks, &SET[1..], &SET, moves::solve(&Vec::from_iter((0..8).map(read)), RANK));
    report("24 starts of one process on one count: engine key", &agree(&key, &w.engine_key), "8192 of 8192");
    let moved = Some((LONG, &first[7].g));
    report("control, the last name at once", &end(start(7, (0, 1), 5, moved)), "State, marks []");
    report("control, the next count", &end(start(7, (1, 1), 5, moved)), "Early, marks []");
    report("control, new bytes", &end(start(7, (0, 9), 5, moved)), "Early, marks []");
    report("control, new bytes at party 4", &end(start(7, (0, 1), 9, moved)), "Early, marks []");
}

/// Files of stores at 2 of 4. They are read with no key and no list of marks, so bytes that outlast a drop serve too.
#[test]
fn any_t_stores_give_the_engine_key() {
    let members = glaze_lasting::deal::members(2, 4, &[1; 32]);
    let (stores, key) = glaze_lasting::deal::stores(Form::LATE, &members, &[2; 32]);
    let disks = Vec::from_iter(stores.into_iter().map(|s| [s.write().0.to_vec(), Vec::new()]));
    let from = |set: &[usize]| agree(&key_from(&disks, set, set, vec![Zq::ZERO; RANK * DEGREE]), &key);
    report("stores 0 and 1", &from(&[0, 1]), "8192 of 8192");
    report("stores 2 and 3", &from(&[2, 3]), "8192 of 8192");
    report("control, store 1 alone", &from(&[1]), "0 of 8192");
}
