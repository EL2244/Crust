//! The session and Check: true values, the bytes of the proof's table, and each test refused beside a twin that passes.
#[allow(dead_code)]
#[path = "common/session.rs"]
mod common;
use common::{Honest, Play, Run, Seat, World, plan, run};
use glaze_lasting::check::{self, Claim};
use glaze_lasting::draws::{Draws, mod_p, near};
use glaze_lasting::error::Abort;
use glaze_lasting::matrix::Matrix;
use glaze_lasting::pairs::Pairs;
use glaze_lasting::params::Form;
use glaze_lasting::session::{Plan, Session};
use glaze_lasting::store::Loaded;
use glaze_lasting::zq::{self, Zq};
use moulin_core::field::{Fp, P};
use moulin_mpc::ring::I192;
use moulin_mpc::wire::Vector;

const SET: [usize; 3] = [0, 2, 3];
const SLOTS: usize = 512;

fn world() -> World {
    World::new(Form::small(2, 3), 3, 5, 1)
}

fn true_squares(x: &Run) {
    let (a, mut opened) = (x.slots(), x.seats[0].opened.iter());
    for i in 0..a.len() {
        let held = x.seats.iter().fold(Fp::ZERO, |sum, s| sum + s.session().squares()[i]);
        let value = if x.plan.opened[i] { *opened.next().expect("an opened square") } else { held };
        assert_eq!(value, a[i] * a[i], "slot {i}");
    }
    assert!(opened.next().is_none() && x.seats.iter().all(|s| s.opened == x.seats[0].opened));
    let mut sorted: Vec<u64> = a.iter().map(|v| v.value()).collect();
    sorted.sort_unstable();
    sorted.dedup();
    assert_eq!(sorted.len(), a.len());
}

fn accepted(x: &mut Run, w: &mut World, group: usize) {
    let claims = x.claims(40);
    assert!(x.check(w, group, &|_| claims.clone(), &mut |_| ()).iter().all(Result::is_ok));
}

#[test]
fn honest_sessions_give_true_squares_and_accept_true_claims() {
    let mut w = World::new(Form::small(3, 2), 2, 6, 3);
    for (number, set) in [&[1, 4][..], &[0, 2, 5], &[0, 1, 2, 3], &[0, 1, 2, 3, 4, 5]].into_iter().enumerate()
    {
        for lanes in [5, 3] {
            let mut x =
                run(&mut w, set, &plan(768, 3, lanes), number as u64, 6, &mut Honest).expect("a session");
            true_squares(&x);
            for group in [2, 0, 1] {
                assert_eq!(x.seats[1].session().covers_left(group), [true; 3]);
                accepted(&mut x, &mut w, group);
                assert_eq!(x.seats[1].session().covers_left(group), [false; 3]);
            }
        }
    }
    assert!((0..6).all(|j| w.marked(j).is_empty()));
}

#[test]
fn the_full_form_runs_on_the_bytes_of_the_table() {
    let mut w = World::new(Form::LATE, 3, 4, 5);
    let mut x = run(&mut w, &[0, 1, 3], &plan(3072, 1, 5), 0, 6, &mut Honest).expect("a session");
    true_squares(&x);
    accepted(&mut x, &mut w, 0);
    let sent: Vec<usize> = x.bytes.iter().map(|b| b[0]).collect();
    let handed = |residues: usize, more| 2 * ((residues * 132).div_ceil(8) + more);
    let upload = 2 * 128 + 3072 * 75 / 8 + handed(31 * 5 + 9, 32);
    assert_eq!(sent, [64, upload, 64 + 64, 438, 64 + 64, handed(23, 96), 3072 * 46 / 8]);
    assert_eq!([check::bytes(5), check::bytes(3)], [1106 + 96, 1073 + 96]);
}

/// A change of the last member's message, or of all replies, in one round.
struct Change<F, G>(F, G);

impl<F: FnMut(usize, &mut [Seat], &mut Vec<u8>), G: FnMut(usize, &mut Vec<u8>)> Play for Change<F, G> {
    fn messages(&mut self, round: usize, seats: &mut [Seat], messages: &mut [Vec<u8>]) {
        (self.0)(round, seats, messages.last_mut().expect("a message"));
    }

    fn replies(&mut self, round: usize, _: &[Seat], replies: &mut [Vec<u8>]) {
        replies.iter_mut().for_each(|r| (self.1)(round, r));
    }
}

/// Adds to the values of a vector at this place of the bytes.
fn add(bytes: &mut [u8], at: usize, form: Vector, by: impl Fn(usize) -> i128) {
    let old = form.read_wide(&bytes[at..at + form.len()]);
    let (new, mut out): (Vec<u128>, _) =
        (old.iter().enumerate().map(|(i, &x)| (x as i128 + by(i)) as u128).collect(), vec![]);
    form.write_wide(&mut out, &new);
    bytes[at..at + form.len()].copy_from_slice(&out);
}

/// The run ends in this round, with this refusal at the first two places, and marks as named.
fn ends(w: &World, x: Result<Run, common::Stop>, round: usize, why: Abort, marked: &[usize]) {
    let (at, said) = x.err().expect("the run ends");
    assert_eq!((at, said[0], said[1]), (round, Some(why), Some(why)));
    assert!(SET[..2].iter().all(|&j| w.marked(j) == marked));
}

/// The sum of samples moves by so many units at one place, and the sum z by its true projection if asked.
fn shifted(w: &mut World, units: i128, projected: bool) -> Result<Run, common::Stop> {
    let toss = std::cell::RefCell::new(None);
    let note = |_, seats: &mut [Seat], _: &mut Vec<u8>| *toss.borrow_mut() = seats[0].toss.clone();
    let lie = |round, reply: &mut Vec<u8>| {
        if round == 1 {
            add(reply, 3 * 256, Vector::integers(SLOTS, 77), |i| units * (i == 5) as i128);
        }
        if round == 3 && projected {
            let unit: Vec<i64> = (0..SLOTS).map(|i| ((i == 5) as i64) << 57).collect();
            let column = Matrix::read(toss.borrow().as_ref().expect("toss 1"), SLOTS).times(&unit);
            add(reply, 0, Vector::integers(48, 75), |r| units * column[r]);
        }
    };
    run(w, &SET, &plan(SLOTS, 1, 5), 0, 6, &mut Change(note, lie))
}

#[test]
fn a_shifted_sum_fails_k4_and_with_its_projection_k3() {
    let mut w = world();
    let x = shifted(&mut w, 1, false);
    ends(&w, x, 5, Abort::Early, &[]);
    let x = shifted(&mut w, 1 << 8, true);
    ends(&w, x, 3, Abort::Projection, &[]);
    // A short shift with its projection is a cheater's own input, and claims on the unshifted slots are then false.
    let mut x = shifted(&mut w, 1, true).expect("a short shift passes");
    let claims = x.claims(9);
    assert_eq!(x.check(&mut w, 0, &|_| claims.clone(), &mut |_| ()), [Err(Abort::LaneClass); 3]);
}

#[test]
fn sums_keep_their_ranges() {
    let mut w = world();
    let at = |value: u128| {
        move |round, reply: &mut Vec<u8>| {
            if round == 1 {
                let form = Vector::integers(SLOTS, 77);
                let old = form.read_wide(&reply[768..768 + form.len()])[9];
                add(reply, 768, form, |i| (i == 9) as i128 * (value as i128 - old as i128));
            }
        }
    };
    let x = run(
        &mut w,
        &SET,
        &plan(SLOTS, 1, 5),
        0,
        6,
        &mut Change(|_, _: &mut [Seat], _: &mut Vec<u8>| (), at(3 << 75)),
    );
    ends(&w, x, 1, Abort::Form, &[]);
    let x = run(
        &mut w,
        &SET,
        &plan(SLOTS, 1, 5),
        0,
        6,
        &mut Change(|_, _: &mut [Seat], _: &mut Vec<u8>| (), at((3 << 75) - 1)),
    );
    ends(&w, x, 5, Abort::Early, &[]);
}

/// The bound of K3 at its edge: one entry of z less the own z takes all the room.
#[test]
fn k3_holds_at_its_bound() {
    for (over, why) in [(0, None), (1, Some(Abort::Projection))] {
        let (mut w, own) = (World::new(Form::small(1, 2), 2, 4, 7), std::cell::RefCell::new(Vec::new()));
        let note = |round, _: &mut [Seat], m: &mut Vec<u8>| {
            if round == 3 {
                *own.borrow_mut() = Vector::integers(48, 73).read_wide(m);
            }
        };
        let lie = |round, reply: &mut Vec<u8>| {
            if round == 3 {
                let sums: Vec<u128> = (0..48)
                    .map(|r| own.borrow()[r] + (1 << 72) + if r == 4 { (6 << 70) + over } else { 0 })
                    .collect();
                reply.clear();
                Vector::integers(48, 74).write_wide(reply, &sums);
            }
        };
        let (at, said) =
            run(&mut w, &[1, 2], &plan(256, 1, 3), 0, 6, &mut Change(note, lie)).err().expect("an end");
        assert_eq!((at, said[1]), (3, why));
    }
}

#[test]
fn no_z_leaves_on_a_long_matrix() {
    // Equal rows of 256 entries x have the squared norm 48 * 256 x^2, and the bound is 1.2 * 2^28.
    for (x, end) in [(161, None), (162, Some(Abort::Matrix))] {
        let mut open = run(&mut world(), &SET, &plan(256, 1, 3), 0, 1, &mut Honest).expect("an open session");
        let s = open.seats[0].session.as_mut().expect("a session");
        assert_eq!(s.project_under(Matrix::of(vec![x; 48 * 256])).err(), end);
    }
}

#[test]
fn the_own_z_fits_its_bits() {
    for (y, ends) in
        [(I192::pow2(72), true), (I192::pow2(72).negate().sub(I192::pow2(70)), true), (I192::pow2(71), false)]
    {
        let long = |round, seats: &mut [Seat], _: &mut Vec<u8>| {
            if round == 1 {
                seats[2].session.as_mut().expect("a session").masks_of_z()[7] = y.add(I192::pow2(69));
            }
        };
        let x = run(&mut world(), &SET, &plan(SLOTS, 1, 5), 0, 2, &mut Change(long, |_, _: &mut Vec<u8>| ()));
        assert_eq!(x.err(), ends.then_some((2, vec![None, None, Some(Abort::OwnProjection)])));
    }
}

/// Changes the residues of the last member's handed messages, which start at this byte, and tags them anew if asked.
fn rehand(
    pairs: Option<(&Pairs, u8, &[u8; 64])>,
    parts: &mut [u8],
    count: usize,
    change: &dyn Fn(&mut [Zq], &mut [u8]),
) {
    let size = parts.len() / 2;
    for (other, part) in parts.chunks_mut(size).enumerate() {
        let (mut values, mut bytes) =
            (zq::unpack(&part[..zq::bytes(count)], count).expect("residues"), Vec::new());
        change(&mut values, &mut []);
        zq::pack(&values, &mut bytes);
        part[..bytes.len()].copy_from_slice(&bytes);
        change(&mut [], part);
        if let Some((pairs, step, context)) = pairs {
            let tag = pairs.tag(other, true, step, context, &part[..size - 32]);
            part[size - 32..].copy_from_slice(&tag);
        }
    }
}

/// A run in which the last member changes its handed messages of round 1 or 5.
fn handed(
    w: &mut World,
    round: usize,
    tagged: bool,
    change: &dyn Fn(&mut [Zq], &mut [u8]),
) -> Result<Run, common::Stop> {
    let pairs = Pairs::new(&w.members[SET[2]], &SET);
    let lie = |now, seats: &mut [Seat], m: &mut Vec<u8>| {
        if now == round {
            let (from, count) = if round == 1 { (256 + SLOTS * 75 / 8, 31 * 5 + 9) } else { (0, 23) };
            rehand(
                tagged.then_some((&pairs, round as u8, &seats[2].channel.digest)),
                &mut m[from..],
                count,
                change,
            );
        }
    };
    run(w, &SET, &plan(SLOTS, 1, 5), 0, 6, &mut Change(lie, |_, _: &mut Vec<u8>| ()))
}

fn bump(at: usize) -> impl Fn(&mut [Zq], &mut [u8]) {
    move |values, _| values.get_mut(at).into_iter().for_each(|x| *x += Zq::ONE)
}

/// The first residue becomes 2^132 - 1.
fn past_q(_: &mut [Zq], bytes: &mut [u8]) {
    if !bytes.is_empty() {
        bytes[..16].fill(255);
        bytes[16] |= 15;
    }
}

#[test]
fn a_moved_value_marks_its_prover_just_under_a_valid_tag() {
    // A row of y, the cover, the opening and the hash.
    for (round, at) in [(1, 40), (1, 31 * 5 + 8), (5, 0), (5, 22)] {
        let mut w = world();
        let x = handed(&mut w, round, false, &bump(at));
        ends(&w, x, round, Abort::Tag, &[]);
        let x = handed(&mut w, round, true, &past_q);
        ends(&w, x, round, Abort::Form, &[]);
        handed(&mut w, round, true, &|_, _| ()).expect("the twin passes");
        let x = handed(&mut w, round, true, &bump(at));
        ends(&w, x, 5, Abort::Column, &[3]);
    }
    let mut w = world();
    let x = handed(&mut w, 5, true, &|_, bytes| bytes.iter_mut().skip(443).take(1).for_each(|b| *b ^= 1));
    ends(&w, x, 5, Abort::Column, &[3]);
    // The mark lasts, also on the disk, and it bars the sets that hold the marked party.
    for again in [false, true] {
        let x = run(&mut w, &SET, &plan(SLOTS, 1, 5), 1, 6, &mut Honest);
        ends(&w, x, 0, Abort::Marked, &[3]);
        true_squares(&run(&mut w, &[0, 1, 2], &plan(SLOTS, 1, 5), 2, 6, &mut Honest).expect("another set"));
        let fresh = world();
        let stores = glaze_lasting::deal::stores(Form::small(2, 3), &fresh.members, &[2; 32]).0;
        for (j, store) in stores.into_iter().enumerate().filter(|_| !again) {
            w.loaded[j] = Loaded::settled(&w.members[j], &store.write().0, &w.disks[j]).expect("loads");
        }
    }
}

/// The last member commits to another value at a place of its fresh rows, and acts on it.
fn committed(w: &mut World, lanes: usize, place: usize, by: Zq) -> Result<Run, common::Stop> {
    let pairs = Pairs::new(&w.members[SET[2]], &SET);
    let lie = |round, seats: &mut [Seat], m: &mut Vec<u8>| {
        if round == 1 {
            let (row, gain) = seats[2].session.as_mut().expect("a session").moved(place, by);
            let change = |values: &mut [Zq], _: &mut [u8]| {
                values.iter_mut().skip(31 * row).zip(gain).for_each(|(x, g)| *x += g);
            };
            let (from, rows) = (256 + SLOTS * 75 / 8, (48 + 4 * lanes).div_ceil(12));
            rehand(Some((&pairs, 1, &seats[2].channel.digest)), &mut m[from..], 31 * rows + 9, &change);
        }
    };
    run(w, &SET, &plan(SLOTS, 2, lanes), 0, 6, &mut Change(lie, |_, _: &mut Vec<u8>| ()))
}

#[test]
fn other_masks_fail_k4_or_k9_and_mark_nobody() {
    let mut w = world();
    let x = committed(&mut w, 5, 47, Zq::ONE);
    ends(&w, x, 5, Abort::Early, &[]);
    let multiple = |bits| Zq::from_u64(P) * Zq::from_big(I192::pow2(bits));
    let halves = |k| Zq::from_big(near(I192::pow2(113).mul_u64(k), Fp::ZERO));
    for lanes in [5, 3] {
        let last = 48 + 3 * lanes - 1;
        let cases = [
            (last, multiple(60), Ok(())),
            (last + 1 - lanes, halves(3), Ok(())),
            (last + 1 - lanes, halves(5), Err(Abort::LaneBound)),
            (last + 1 - lanes, Zq::ONE, Err(Abort::LaneClass)),
            (last, Zq::ONE, Err(Abort::LaneClass)),
            (last, multiple(72), Err(Abort::LaneBound)),
            (last, -multiple(72), Err(Abort::LaneBound)),
            (last + 1, multiple(0), Err(Abort::LaneBound)),
            (last + lanes, Zq::ONE, Err(Abort::LaneBound)),
        ];
        for (place, by, end) in cases {
            let mut x = committed(&mut w, lanes, place, by).expect("a session");
            accepted(&mut x, &mut w, 0);
            let claims = x.claims(5);
            assert_eq!(x.check(&mut w, 1, &|_| claims.clone(), &mut |_| ())[..2], [end; 2], "place {place}");
        }
    }
    assert!(SET.iter().all(|&j| w.marked(j).is_empty()));
}

#[test]
fn k9_holds_at_its_bound() {
    let mut w = world();
    let x = run(&mut w, &SET, &plan(SLOTS, 1, 5), 0, 6, &mut Honest).expect("a session");
    for (lane, past) in [0, 2, 4].into_iter().flat_map(|l| [(l, 0), (l, 1)]) {
        let edge = I192::pow2(115).add(I192::from_i64(past));
        for lw in [edge, I192::ZERO.sub(edge)] {
            let (mut sums, mut class) = (vec![Zq::ZERO; 5], vec![Fp::ZERO; 5]);
            (sums[lane], class[lane]) = (Zq::from_big(lw), mod_p(lw));
            let said = x.seats[0].session().accept(&w.loaded[0], check::Tested::of(sums, class));
            assert_eq!(said.err(), (past == 1).then_some(Abort::LaneBound));
        }
    }
    // Two faults do not cancel.
    let (long, off) = (I192::pow2(116), |x| (I192::ZERO, [Fp::ONE, x], Abort::LaneClass));
    for (lw, class, why) in [(long, [mod_p(long); 2], Abort::LaneBound), off(Fp::ONE), off(-Fp::ONE)] {
        let sums = [Zq::from_big(lw); 2];
        let tested =
            check::Tested::of([&sums[..], &[Zq::ZERO; 3]].concat(), [&class[..], &[Fp::ZERO; 3]].concat());
        assert_eq!(x.seats[0].session().accept(&w.loaded[0], tested).err(), Some(why));
    }
}

#[test]
fn a_false_claim_fails_k9_and_two_lists_of_claims_fail_the_tags() {
    let mut w = world();
    let mut x = run(&mut w, &SET, &plan(SLOTS, 5, 5), 0, 6, &mut Honest).expect("a session");
    let claims = x.claims(30);
    let changed = |f: &dyn Fn(&mut Claim)| {
        let mut other = claims.clone();
        f(&mut other[29]);
        other
    };
    let (value, factor) = (changed(&|c| c.value = c.value + Fp::ONE), changed(&|c| c.terms[1].1 = Fp::ONE));
    assert_eq!(x.check(&mut w, 0, &|_| value.clone(), &mut |_| ()), [Err(Abort::LaneClass); 3]);
    assert_eq!(x.check(&mut w, 1, &|_| factor.clone(), &mut |_| ()), [Err(Abort::LaneClass); 3]);
    let split = |i| if i == 2 { value.clone() } else { claims.clone() };
    assert_eq!(x.check(&mut w, 2, &split, &mut |_| ()), [Err(Abort::Tag); 3]);
    // A group serves once, also after a refusal, and claims read slots of the session.
    for group in [0, 2, 5] {
        assert_eq!(x.check(&mut w, group, &|_| claims.clone(), &mut |_| ()), [Err(Abort::State); 3]);
    }
    let (none, term) = (Claim { terms: Vec::new(), value: Fp::ZERO }, (0, Fp::ONE));
    for (count, fits) in [(65_535, true), (65_536, false)] {
        assert_eq!(check::context(&[0; 64], 0, &vec![none.clone(); count], SLOTS).is_some(), fits);
        let long = Claim { terms: vec![term; count], value: Fp::ZERO };
        assert_eq!(check::context(&[0; 64], 0, &[long, none.clone()], SLOTS).is_some(), fits);
    }
    let outside = changed(&|c| c.terms[0].0 = SLOTS);
    assert_eq!(x.check(&mut w, 3, &|_| outside.clone(), &mut |_| ()), [Err(Abort::State); 3]);
    accepted(&mut x, &mut w, 3);
    let short = &mut |parts: &mut [Vec<Vec<u8>>]| parts[2].iter_mut().for_each(|p| p.truncate(1201));
    assert_eq!(x.check(&mut w, 4, &|_| claims.clone(), short), [Err(Abort::Form), Err(Abort::Form), Ok(())]);
    assert!(SET.iter().all(|&j| w.marked(j).is_empty()));
}

#[test]
fn a_fault_in_the_first_handed_message_is_refused() {
    let mut w = world();
    let mut x = run(&mut w, &SET, &plan(SLOTS, 3, 5), 0, 6, &mut Honest).expect("a session");
    let (claims, vw, pairs) = (x.claims(3), x.seats[0].channel.digest, Pairs::new(&w.members[SET[0]], &SET));
    let mut play = |w: &mut World, group, tagged: bool, moved: bool| {
        let context = check::context(&vw, group, &claims, SLOTS).expect("a context");
        x.check(w, group, &|_| claims.clone(), &mut |parts| {
            for (k, part) in parts[0][1..].iter_mut().enumerate() {
                if moved {
                    past_q(&mut [], part);
                }
                if tagged {
                    let tag = pairs.tag(k + 1, true, 12, &context, &part[..1170]);
                    part[1170..].copy_from_slice(&tag);
                }
            }
        })
    };
    assert_eq!(play(&mut w, 0, false, true), [Ok(()), Err(Abort::Tag), Err(Abort::Tag)]);
    assert_eq!(play(&mut w, 1, true, true), [Ok(()), Err(Abort::Form), Err(Abort::Form)]);
    assert_eq!(play(&mut w, 2, true, false), [Ok(()); 3]);
}

#[test]
fn a_moved_field_of_check_marks_its_prover_just_under_a_valid_tag() {
    // omega, both covers, both openings.
    for at in [0, 4, 5, 22, 23, 66] {
        let mut w = world();
        let mut x = run(&mut w, &SET, &plan(SLOTS, 5, 5), 0, 6, &mut Honest).expect("a session");
        let (claims, vw, pairs) = (x.claims(3), x.seats[0].channel.digest, Pairs::new(&w.members[3], &SET));
        let mut play = |w: &mut World, group, tagged: bool, change: &dyn Fn(&mut [Zq], &mut [u8])| {
            let context = check::context(&vw, group, &claims, SLOTS).expect("a context");
            x.check(w, group, &|_| claims.clone(), &mut |parts| {
                let mut both = parts[2][..2].concat();
                rehand(tagged.then_some((&pairs, 12, &context)), &mut both, 67, change);
                (parts[2][0], parts[2][1]) = (both[..1202].to_vec(), both[1202..].to_vec());
            })
        };
        assert_eq!(play(&mut w, 0, false, &bump(at)), [Err(Abort::Tag), Err(Abort::Tag), Ok(())]);
        assert_eq!(play(&mut w, 1, true, &past_q), [Err(Abort::Form), Err(Abort::Form), Ok(())]);
        assert_eq!(play(&mut w, 2, true, &|_, _| ()), [Ok(()); 3]);
        assert!(w.marked(0).is_empty());
        assert_eq!(play(&mut w, 3, true, &bump(at)), [Err(Abort::Column), Err(Abort::Column), Ok(())]);
        assert_eq!([w.marked(0), w.marked(2), w.marked(3)], [vec![3], vec![3], vec![]]);
        assert_eq!(play(&mut w, 4, true, &|_, _| ())[..2], [Err(Abort::Marked); 2]);
    }
}

struct Unwritten;
impl Play for Unwritten {
    fn writes(&self) -> bool {
        false
    }
}

#[test]
fn no_step_runs_while_a_write_is_owed() {
    let mut w = world();
    let mut open = run(&mut w, &SET, &plan(SLOTS, 1, 5), 0, 6, &mut Honest).expect("a session");
    let end = run(&mut w, &SET, &plan(SLOTS, 1, 5), 1, 6, &mut Unwritten).err();
    assert_eq!(end, Some((5, vec![Some(Abort::Unwritten); 3])));
    let end = run(&mut w, &SET, &plan(SLOTS, 1, 5), 2, 6, &mut Honest).err();
    assert_eq!(end, Some((0, vec![Some(Abort::Unwritten); 3])));
    let claims = open.claims(2);
    assert_eq!(open.check(&mut w, 0, &|_| claims.clone(), &mut |_| ()), [Err(Abort::Unwritten); 3]);
    // The verdicts of Check wait for the write too.
    let mut w = world();
    let mut x = run(&mut w, &SET, &plan(SLOTS, 1, 5), 0, 6, &mut Honest).expect("a session");
    let vw = [7; 64];
    // A second load of the same store serves no step of this session.
    let again = x.seats[0].session.as_mut().expect("a session").check(&world().loaded[0], 0, &claims, &vw);
    assert_eq!(again.err(), Some(Abort::Task));
    let mut call =
        |i: usize| x.seats[i].session.as_mut().expect("a session").check(&w.loaded[SET[i]], 0, &claims, &vw);
    let (own, a, b) = (call(0).expect("a call").0, call(1).expect("a call").1, call(2).expect("a call").1);
    let incoming = [&a[..1202], &b[..1202]].concat();
    let (tested, _owed) = x.seats[0]
        .session
        .as_mut()
        .expect("a session")
        .test(&mut w.loaded[0], own, &incoming)
        .expect("tested");
    assert_eq!(x.seats[0].session().accept(&w.loaded[0], tested), Err(Abort::Unwritten));
}

/// A mark from another session ends each open one with that member at its next step that reads the store.
#[test]
fn marks_are_read_at_each_step() {
    for last in [0, 3, 4] {
        let mut w = world();
        let mut open = run(&mut w, &SET, &plan(SLOTS, 1, 5), 5, last, &mut Honest).expect("an open session");
        handed(&mut w, 5, true, &bump(0)).err().expect("a mark");
        let seat = &mut open.seats[0];
        let none = moulin_mpc::channel::Landed::whole(Vec::new(), seat.channel.parties.clone(), Vec::new());
        let (s, toss, loaded) =
            (seat.session.as_mut().expect("a session"), seat.toss.as_ref(), &mut w.loaded[0]);
        let said = match last {
            0 => s.uploaded(loaded, &[0; 64], &none, 0).err(),
            3 => s.early(loaded, toss.expect("a toss"), &[0; 64]).err(),
            _ => s.test_early(loaded, &[0; 64], &none, 0).err(),
        };
        assert_eq!(said, Some(Abort::Marked));
    }
}

#[test]
fn marks_are_read_at_both_steps_of_check() {
    let mut w = world();
    let mut x = run(&mut w, &SET, &plan(SLOTS, 2, 5), 5, 6, &mut Honest).expect("an open session");
    let claims = x.claims(2);
    let mut call = |w: &World, i: usize, group| {
        x.seats[i].session.as_mut().expect("a session").check(&w.loaded[SET[i]], group, &claims, &[7; 64])
    };
    let made: Vec<_> = (0..3).map(|i| call(&w, i, 0).expect("a call")).collect();
    handed(&mut w, 5, true, &bump(0)).err().expect("a mark");
    assert_eq!(call(&w, 0, 1).err(), Some(Abort::Marked));
    let incoming = [&made[1].1[..1202], &made[2].1[..1202]].concat();
    let own = made.into_iter().next().expect("a call").0;
    assert_eq!(
        x.seats[0].session.as_mut().expect("a session").test(&mut w.loaded[0], own, &incoming).err(),
        Some(Abort::Marked)
    );
}

#[test]
fn steps_run_once_and_in_order() {
    let mut w = world();
    for last in 0..7 {
        for step in 0..8 {
            let mut x = run(&mut w, &SET, &plan(256, 1, 3), 0, last, &mut Honest).expect("a session");
            let seat = &mut x.seats[0];
            let none =
                moulin_mpc::channel::Landed::whole(Vec::new(), seat.channel.parties.clone(), Vec::new());
            let toss = moulin_mpc::toss::Coin::on([0; 64], 1, [0; 64]);
            let (s, loaded, due) =
                (seat.session.as_mut().expect("a session"), &mut w.loaded[0], [0, 1, 2, 3, 4, 6, 7][last]);
            let mut call = |s: &mut Session, step| match step {
                0 => s.uploaded(loaded, &[0; 64], &none, 0).err(),
                1 => s.project(&toss).err(),
                2 => s.projected(&none, 0).err(),
                3 => s.early(loaded, &toss, &[0; 64]).err(),
                4 => s.test_early(loaded, &[0; 64], &none, 0).err(),
                5 => s.multiply(loaded).err(),
                6 => s.multiplied(&none, 0).err(),
                _ => s.check(loaded, 0, &[], &[0; 64]).err(),
            };
            if step != due {
                assert_eq!(call(s, step), Some(Abort::State), "step {step} after round {last}");
                // A refused step ends the session, but for a refused call of Check.
                assert!(step == 7 || call(s, due) == Some(Abort::State));
            }
        }
    }
}

#[test]
fn upload_refuses_plans_past_the_caps_and_sets_under_t() {
    let w = world();
    let upload = |party: usize, set: &[usize], plan: Plan| {
        let pairs = Pairs::new(&w.members[party], set);
        Session::upload(&w.loaded[0], pairs, plan, &[1; 64], &[2; 64], Draws::new(&[3; 64], &[1; 64])).err()
    };
    assert_eq!(upload(0, &SET, plan(16_384, 64, 3)), None);
    for bad in [plan(0, 1, 5), plan(300, 1, 5), plan(16_640, 1, 5), plan(256, 65, 5), plan(256, 1, 4)] {
        assert_eq!(upload(0, &SET, bad), Some(Abort::Task));
    }
    assert_eq!(upload(0, &[0, 2], plan(256, 1, 5)), Some(Abort::Task));
    assert_eq!(upload(2, &SET, plan(256, 1, 5)), Some(Abort::Task));
}

/// cargo test --release -p glaze-lasting --test session -- --ignored --nocapture
#[test]
#[ignore = "prints the work of one party at the full form"]
fn work_at_the_full_form() {
    for (t, n, slots, groups, lanes) in
        [(13, 19, 2304, 1, 5), (13, 19, 2304, 2, 3), (17, 25, 3840, 2, 5), (17, 25, 3840, 2, 3)]
    {
        let (mut w, set) = (World::new(Form::LATE, t, n, 9), Vec::from_iter(0..t));
        common::SPENT.lock().expect("a lock").clear();
        let mut x = run(&mut w, &set, &plan(slots, groups, lanes), 0, 6, &mut Honest).expect("a session");
        true_squares(&x);
        let claims = x.claims(304);
        assert!(x.check(&mut w, 0, &|_| claims.clone(), &mut |_| ()).iter().all(Result::is_ok));
        let spent = common::SPENT.lock().expect("a lock").clone();
        println!(
            "{t} of {n}, {slots} slots, {groups} groups of {lanes}: {:.3} s = {spent:.3?}",
            spent.iter().sum::<f64>()
        );
        println!("bytes sent and received by round: {:?}", x.bytes);
    }
}
