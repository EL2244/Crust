//! Whole runs of the engine at two parties. Each check is seen to refuse a planted fault, beside an honest
//! run.
mod premises;

use std::cell::RefCell;
use std::sync::OnceLock;

use sha3::{Digest, Sha3_256};

use super::super::params::PRODUCT_MASK;
use super::super::sample::{big, near, uniform};
use super::super::stated::{BITS, MARGIN, RUN};
use super::*;
use crate::field::P;
use crate::gather::Gather;
use crate::layout::SLOTS;
use crate::parties::Parties;
use crate::prep::Prep;
use crate::program::Wire;
use crate::ring::from_slots;
use crate::task::Kind;
use crate::testing::{sum, tape};
use crate::wire::write_values;

fn layout() -> Layout {
    Layout::new(3, &[[0, 1], [1, 2], [2, 2]], &[(2, 5..100), (2, 200..300)], 3, 0)
}

fn crs() -> &'static Crs {
    static CRS: OnceLock<Crs> = OnceLock::new();
    CRS.get_or_init(|| {
        let mut crs = Crs::new();
        crs.expand_for(None, &[1, 2], &layout());
        crs
    })
}

fn draws(place: usize, step: &str) -> Draws {
    Draws::fresh(tape(&format!("{step} {place}")))
}

fn toss(number: u16) -> Coin {
    Coin::on([7; 64], number, [number as u8; 64])
}

/// The coordinator's round: the reply's common part, and the opened and handed slots if the round holds
/// products.
fn carry(step: Step, data: &[Data]) -> (Landed, Vec<Vec<Fp>>) {
    let parties = Parties { kind: Kind::KeyGen, signers: vec![1, 2], new: 0 };
    let mut gather = Gather::new(Lattice::fields(step, &layout(), 2), parties);
    data.iter().enumerate().for_each(|(place, data)| gather.take(place, &data.concat()).unwrap());
    let handed = Prep::<Lattice>::on_any(&layout()).hand_out(2, gather.products());
    for (place, data) in data.iter().enumerate() {
        data.iter()
            .enumerate()
            .for_each(|(i, field)| note(&format!("{step:?} place {place} field {i}"), field));
    }
    handed
        .iter()
        .enumerate()
        .for_each(|(i, slots)| note(&format!("{step:?} decoded {i}"), &write_values(slots)));
    (gather.close(handed.clone()).0, handed)
}

thread_local! {
    /// The lines of the vector file, for all runs on this thread since the lines were last taken.
    static NOTES: RefCell<String> = RefCell::default();
}

fn note(name: &str, bytes: &[u8]) {
    let (hash, start) = (harness::hex(&Sha3_256::digest(bytes)), harness::hex(&bytes[..16]));
    NOTES.with_borrow_mut(|notes| *notes += &format!("{name}: {} {hash} {start}\n", bytes.len()));
}

type Before = fn(&mut Lattice);
type After = fn(&Lattice, &mut Data);

/// What party 1 or the coordinator changes: the engine before a step, the fields after it, or the opened
/// values.
#[derive(Default)]
struct Fault {
    before: Option<(Step, Before)>,
    /// A second change of the engine, before a later step.
    later: Option<(Step, Before)>,
    after: Option<(Step, After)>,
    opened: Option<fn(&mut [Fp])>,
    pads: [bool; 2],
    /// Party 0 changes its fields in the place of party 1.
    first: bool,
}

/// Runs a step at both parties. An abort comes with the place of the first party that aborts.
fn both<T>(
    engines: &mut [Lattice],
    step: Step,
    fault: &Fault,
    run: impl Fn(usize, &mut Lattice) -> Result<(Data, T), Abort>,
) -> Result<(Vec<Data>, Vec<T>), (usize, Abort)> {
    let (mut data, mut rest) = (Vec::new(), Vec::new());
    for (place, engine) in engines.iter_mut().enumerate() {
        fault.before.filter(|f| f.0 == step && place == 1).inspect(|f| f.1(engine));
        fault.later.filter(|f| f.0 == step && place == 1).inspect(|f| f.1(engine));
        let (mut fields, more) = run(place, engine).map_err(|abort| (place, abort))?;
        let liar = place == usize::from(!fault.first);
        fault.after.filter(|f| f.0 == step && liar).inspect(|f| f.1(engine, &mut fields));
        data.push(fields);
        rest.push(more);
    }
    Ok((data, rest))
}

/// A whole run, in which a program opens fresh values and hidden products. It gives all parties' programs.
fn run(fault: Fault) -> Result<Vec<Program>, (usize, Abort)> {
    let (layout, mut engines, mut data, mut programs) = (layout(), Vec::new(), Vec::new(), Vec::new());
    for place in 0..2 {
        let setting = Setting { seed: None, layout: layout.clone(), parties: vec![1, 2], place };
        let (engine, mut fields, shares) = Lattice::upload(crs(), setting, draws(place, "upload"));
        fault.after.filter(|f| f.0 == Step::Upload && place == 1).inspect(|f| f.1(&engine, &mut fields));
        note(&format!("shares of place {place}"), &write_values(&shares));
        programs.push(Program::new(&layout, shares, place == 0));
        engines.push(engine);
        data.push(fields);
    }
    let landed = carry(Step::Upload, &data).0;
    let key = |place: usize, engine: &mut Lattice| {
        let mut pad = KeyPad::zero();
        if fault.pads[place] {
            pad.add(&mut tape("pad"), place == 1);
        }
        Ok((engine.joint_key(&landed, 0, draws(place, "key"), &pad), ()))
    };
    let landed = carry(Step::JointKey, &both(&mut engines, Step::JointKey, &fault, key)?.0).0;
    let multiply =
        |place, engine: &mut Lattice| engine.multiply(crs(), &landed, 0, &toss(1), draws(place, "multiply"));
    let (data, shares) = both(&mut engines, Step::Multiply, &fault, multiply)?;
    let (landed, handed) = carry(Step::Multiply, &data);
    for (place, mut shares) in shares.into_iter().enumerate() {
        engines[place].projected(&landed, 0).map_err(|abort| (place, abort))?;
        let held = layout.held(place, 2).into_iter().flatten().map(|at| at - layout.products().start);
        held.zip(&handed[1 + place]).for_each(|(at, &x)| shares[at] = shares[at] + x);
        programs[place].take_products(&shares, &handed[0]);
        let places = [3, SLOTS + 4, 3 * SLOTS + 9, 4 * SLOTS + 1, 5 * SLOTS + 150].map(Wire::slot);
        let wires = programs[place].list(&places);
        programs[place].open(wires);
    }
    let mut opened = sum(&programs.iter().map(|p| p.pending().to_vec()).collect::<Vec<_>>());
    note("opened values", &write_values(&opened));
    fault.opened.inspect(|change| change(&mut opened));
    programs.iter_mut().for_each(|p| p.receive(&opened));
    let commit = |place: usize, engine: &mut Lattice| {
        Ok((engine.commit(crs(), &toss(2), &programs[place], draws(place, "commit"))?, ()))
    };
    let landed = carry(Step::Commit, &both(&mut engines, Step::Commit, &fault, commit)?.0).0;
    let respond = |_, engine: &mut Lattice| Ok((engine.respond(&landed, 0, &toss(3))?, ()));
    let landed = carry(Step::Respond, &both(&mut engines, Step::Respond, &fault, respond)?.0).0;
    for (place, engine) in engines.into_iter().enumerate() {
        engine.check(crs(), &landed, 0).map_err(|abort| (place, abort))?;
    }
    Ok(programs)
}

fn after(step: Step, change: After) -> Option<(usize, Abort)> {
    run(Fault { after: Some((step, change)), ..Fault::default() }).err()
}

fn before(step: Step, change: Before) -> Option<(usize, Abort)> {
    run(Fault { before: Some((step, change)), ..Fault::default() }).err()
}

/// Adds a number to the first value of a field of residues.
fn shift(field: &mut Vec<u8>, modulus: Modulus, count: usize, by: I192) {
    shift_at(field, modulus, count, 0, by);
}

fn shift_at(field: &mut Vec<u8>, modulus: Modulus, count: usize, at: usize, by: I192) {
    let (mut x, mut unit) = (Residues::read(modulus, count, field), Residues::zero(modulus, count));
    (modulus.first()..modulus.end()).for_each(|g| unit.row_mut(g)[at] = PRIMES[g].of_big(by));
    x.add(&unit);
    *field = x.write();
}

/// Adds a number to the first value of a field of integers.
fn shift_long(field: &mut Vec<u8>, form: Vector, by: u128) {
    let mut values = crate::wire::read_long(form, field);
    values[0] = (values[0] + by) % (1 << form.bits);
    field.clear();
    crate::wire::write_long(form, field, &values);
}

#[test]
fn an_honest_run_passes_and_shares_the_products() {
    let (programs, layout) = (run(Fault { pads: [true, true], ..Fault::default() }).ok().unwrap(), layout());
    let value = |place: usize| programs[0].share(Wire::slot(place)) + programs[1].share(Wire::slot(place));
    for (a, b) in [
        (0, SLOTS),
        (SLOTS - 1, 2 * SLOTS - 1),
        (SLOTS + 7, 2 * SLOTS + 7),
        (2 * SLOTS + 150, 2 * SLOTS + 150),
    ] {
        assert!(value(layout.product(a, b)) == value(a) * value(b));
    }
    let square = layout.square(2 * SLOTS + 250);
    assert!(programs[1].opened_product(square) == value(2 * SLOTS + 250) * value(2 * SLOTS + 250));
    assert!(value(layout.product(0, SLOTS)) != value(0) * value(SLOTS + 1));
}

/// The mask pm shows in no field of a run. So place 0 multiplies once more on zero secrets, and on ciphertexts that put
/// each value two steps above or below the edge of its rounding, just if the step adds pm of its pair in full.
fn note_masks() {
    let (layout, draws) = (Layout::new(4, &[[0, 1], [0, 2], [0, 3]], &[], 3, 0), draws(0, "mask"));
    let edge = Modulus::Q1.value().shr(multiply::form(2).bits + 1);
    let mut ct = vec![Residues::zero(Modulus::Q1, N); 4];
    (0..4).for_each(|g| ct[0].row_mut(g)[0] = 1);
    for p in 0..3 {
        let (hm, pm) = (from_slots(&uniform(&draws, "hm", p, N)), big(&draws, "pm", p, PRODUCT_MASK, N));
        for (g, i) in (0..4).flat_map(|g| (0..N).map(move |i| (g, i))) {
            let (prime, step) = (PRIMES[g], I192::from_i64(if i % 3 == 0 { 2 } else { -2 }));
            let at = prime.mul(prime.of_big(edge.add(step)), prime.of(P as i64));
            ct[1 + p].row_mut(g)[i] = prime.sub(at, prime.of_big(near(pm[i], Fp::from_i64(hm[i]))));
        }
    }
    let (setting, mut crs) = (Setting { seed: None, layout, parties: vec![1, 2], place: 0 }, Crs::new());
    crs.expand_for(None, &[1, 2], &setting.layout);
    let pairs = Pairs::new(0, &vec![0; N], &vec![0; N]);
    note("products at the edge", &multiply::send(&setting, &crs, &draws, &ct, &vec![0; 4 * N], pairs).0);
    let pm = big(&draws, "pm", 2, PRODUCT_MASK, N);
    note("mask of pair 2", &Vec::from_iter(pm.iter().flat_map(|x| x.0).flat_map(u64::to_le_bytes)));
}

/// vectors/engine-run.txt, or engine-run-long.txt, holds each field of the honest run with pads. vectors/README.md
/// gives its inputs.
#[test]
fn vectors_of_a_run() {
    assert!(run(Fault { pads: [true, true], ..Fault::default() }).is_ok());
    note_masks();
    let (path, made) = (format!("{}/vectors/{RUN}", env!("CARGO_MANIFEST_DIR")), NOTES.take());
    if std::env::var_os("WRITE_VECTORS").is_some() {
        std::fs::write(&path, &made).unwrap();
    }
    assert!(std::fs::read_to_string(path).unwrap() == made);
}

#[test]
fn e1_refuses_a_pad_that_does_not_cancel_and_a_far_key() {
    assert_eq!(run(Fault { pads: [true, false], ..Fault::default() }).err(), Some((0, Abort::JointKey)));
    let far = after(Step::JointKey, |_, data| shift_long(&mut data[0], cut_form(KEY_CUT), 1 << 8));
    assert_eq!(far, Some((0, Abort::JointKey)));
    // Between 1 and 16 times |S| b_key: the rest moved by 14 units of the cut, the quotient by 2 |S| b_key.
    let rest = after(Step::JointKey, |_, data| shift_long(&mut data[0], cut_form(KEY_CUT), 14));
    assert_eq!(rest, Some((0, Abort::JointKey)));
    let quotient = after(Step::JointKey, |_, data| shift_long(&mut data[0], cut_form(KEY_CUT), 783 << 53));
    assert_eq!(quotient, Some((0, Abort::JointKey)));
}

#[test]
fn e2_refuses_a_long_error_on_own_values_and_on_sums() {
    assert_eq!(before(Step::Multiply, |engine| engine.e0[0] += 1 << 20), Some((1, Abort::OwnProjection)));
    let long = after(Step::Multiply, |_, data| data[2] = vec![0; data[2].len()]);
    assert_eq!(long, Some((0, Abort::Projection)));
}

#[test]
fn e3_and_e4_refuse_own_masks_at_the_edge() {
    assert_eq!(
        before(Step::Commit, |engine| engine.iv[23] = OPENING_INTERVAL.size),
        Some((1, Abort::OwnTerms))
    );
    assert_eq!(
        before(Step::Respond, |engine| engine.iv_fk[9] = KEY_INTERVAL.size),
        Some((1, Abort::OwnResponse))
    );
    assert_eq!(
        before(Step::Respond, |engine| engine.error_masks[3][0] = 5_000),
        Some((1, Abort::OwnResponse))
    );
}

/// E3's inner range ends at h_L - m_L, and the first projection has the stated bits.
#[test]
fn the_margin_and_the_field_are_the_stated_ones() {
    let edge = I192::pow2(152).mul_u64(9).sub(I192::pow2(134).mul_u64(MARGIN));
    let passes = |x: I192| openings::test_own(&[x; 24], &[I192::ZERO; 24]).is_ok();
    assert_eq!([passes(edge.sub(I192::ONE)), passes(edge)], [true, false]);
    let first: [I192; 24] = std::array::from_fn(|c| if c == 0 { edge } else { I192::ZERO });
    assert!(openings::test_own(&first, &[I192::ZERO; 24]).is_err());
    assert_eq!(project::form(0).bits, BITS);
}

#[test]
fn e4_and_e5_read_each_own_value() {
    let edits: [Before; 12] = [
        |engine| engine.iv_lk[0] = KEY_INTERVAL.size.negate(),
        |engine| engine.masks.sk[0] = -5_000,
        |engine| engine.masks.cn[0] = 5_000,
        |engine| engine.masks.rk[1][0] = 5_000,
        |engine| engine.masks.ck[0] = 5_000,
        |engine| engine.masks.uk[0] = 5_000,
        |engine| engine.error_masks[0][0] = 5_000,
        |engine| engine.error_masks[1][0] = 5_000,
        |engine| engine.error_masks[2][0] = 5_000,
        // Two values outside do not cancel.
        |engine| engine.iv_lk[..2].fill(KEY_INTERVAL.size),
        |engine| engine.masks.sk[..2].fill(5_000),
        |engine| (0..2).for_each(|i| engine.error_masks[i][0] = 5_000),
    ];
    edits.into_iter().for_each(|edit| assert_eq!(before(Step::Respond, edit), Some((1, Abort::OwnResponse))));
}

/// Party 1 adds P times 2^K to its first mask lm, in its upload and in its state alike.
fn with_mask_moved<const K: u32>() -> Option<(usize, Abort)> {
    const AT: usize = BASE * (YM + LINKS);
    let upload: After =
        |_, data| shift_at(&mut data[9], Modulus::Q1, LOW * BASE, AT, I192::pow2(K).mul_u64(P));
    let state: Before = |engine| {
        let mut bytes = engine.committed.write();
        shift_at(&mut bytes, Modulus::Q1, LOW * BASE, AT, I192::pow2(K).mul_u64(P));
        engine.committed = Residues::read(Modulus::Q1, LOW * BASE, &bytes);
    };
    run(Fault {
        after: Some((Step::Upload, upload)),
        before: Some((Step::JointKey, state)),
        ..Fault::default()
    })
    .err()
}

#[test]
fn e7_refuses_a_long_mask_whose_lane_still_joins() {
    assert_eq!([with_mask_moved::<1>(), with_mask_moved::<115>()], [None, Some((0, Abort::Openings))]);
}

#[test]
fn e5_refuses_a_long_error_in_an_upload() {
    let escrow = after(Step::Upload, |_, data| shift(&mut data[6], Modulus::Q3, LENGTHS[1], I192::pow2(20)));
    assert_eq!(escrow, Some((0, Abort::Response)));
    let listed = after(Step::Upload, |_, data| shift(&mut data[0], Modulus::Q3, LENGTHS[0], I192::pow2(20)));
    assert_eq!(listed, Some((0, Abort::Response)));
    let ca = after(Step::Upload, |_, data| shift(&mut data[7], Modulus::Q3, LENGTHS[2], I192::pow2(20)));
    assert_eq!(ca, Some((0, Abort::Response)));
    let cb = after(Step::Upload, |_, data| shift(&mut data[8], Modulus::Q3, LENGTHS[3], I192::pow2(20)));
    assert_eq!(cb, Some((0, Abort::Response)));
    assert_eq!(after(Step::Upload, |_, data| shift(&mut data[8], Modulus::Q3, LENGTHS[3], I192::ONE)), None);
}

#[test]
fn e5_refuses_a_key_moved_by_the_gap_a_false_claim_and_a_false_response() {
    let moved = after(Step::JointKey, |_, data| shift_long(&mut data[0], cut_form(KEY_CUT), 29 << (13 + 42)));
    assert_eq!(moved, Some((0, Abort::Claim)));
    let claim = after(Step::Commit, |_, data| shift(&mut data[20], Modulus::Q1, BASE, I192::ONE));
    assert_eq!(claim, Some((0, Abort::Claim)));
    assert_eq!(after(Step::Respond, |_, data| data[1][0] ^= 1), Some((0, Abort::Response)));
}

#[test]
fn e5_refuses_a_long_error_in_a_first_move_and_a_long_response() {
    let edits: [After; 3] = [
        |_, data| shift(&mut data[CLAIMS], Modulus::Q3, LENGTHS[0], I192::pow2(20)),
        |_, data| shift(&mut data[CLAIMS + 1], Modulus::Q3, LENGTHS[1], I192::pow2(20)),
        |_, data| shift_long(&mut data[CLAIMS + 4], cut_form(KEY_MASK_CUT), 1 << 6),
    ];
    edits.into_iter().for_each(|edit| assert_eq!(after(Step::Commit, edit), Some((0, Abort::Response))));
    let holds = |z: i64| read_response(Vector::integers(1, RESPONSE_BITS), &write_response(&[z]), 1).1;
    assert_eq!([4_600, 4_601, -4_600, -4_601].map(holds), [true, false, true, false]);
}

#[test]
fn e5_bounds_the_error_and_the_quotient_of_each_first_move() {
    // 20,000 lies between the bound on an error of Ua, Ub, Ca or Cb and 16 times it. Ua and Ca hold nothing under
    // the gap, so one step of THETA is refused.
    let edits: [After; 6] = [
        |_, data| shift(&mut data[CLAIMS], Modulus::Q3, LENGTHS[0], I192::from_i64(20_000)),
        |_, data| shift(&mut data[CLAIMS + 1], Modulus::Q3, LENGTHS[1], I192::from_i64(20_000)),
        |_, data| shift(&mut data[CLAIMS + 2], Modulus::Q3, LENGTHS[2], I192::from_i64(20_000)),
        |_, data| shift(&mut data[CLAIMS + 3], Modulus::Q3, LENGTHS[3], I192::from_i64(20_000)),
        |_, data| shift(&mut data[CLAIMS], Modulus::Q3, LENGTHS[0], THETA),
        |_, data| shift(&mut data[CLAIMS + 2], Modulus::Q3, LENGTHS[2], THETA),
    ];
    edits.into_iter().for_each(|edit| assert_eq!(after(Step::Commit, edit), Some((0, Abort::Response))));
    let by_first = Fault { after: Some((Step::Commit, edits[0])), first: true, ..Fault::default() };
    assert_eq!(run(by_first).err(), Some((0, Abort::Response)));
}

/// Party 1 commits to changed masks, shows short ones to its own test, and mends the responses that it sends. So
/// all relations stay true, and only a bound on a response can refuse the run.
fn with_masks(widen: Before, hide: Before, mend: After) -> Option<(usize, Abort)> {
    let (before, later) = (Some((Step::Commit, widen)), Some((Step::Respond, hide)));
    run(Fault { before, later, after: Some((Step::Respond, mend)), ..Fault::default() }).err()
}

fn with_rk_mask<const W: i64>() -> Option<(usize, Abort)> {
    with_masks(
        |engine| engine.widen = |masks| masks.rk[1][0] = W,
        |engine| engine.masks.rk[1][0] = 0,
        |_, data| shift_long(&mut data[0], Vector::integers(LENGTHS[0], RESPONSE_BITS), W as u128),
    )
}

/// A response of one party stays below 2^13, under the bound on the sum of two. So party 1 sets many masks of ck to
/// W, and the sum is long where party 0's response is large.
fn with_ck_masks<const W: i64>() -> Option<(usize, Abort)> {
    const MANY: usize = 1_024;
    with_masks(
        |engine| engine.widen = |masks| masks.ck[..MANY].fill(W),
        |engine| engine.masks.ck[..MANY].fill(0),
        |engine, data| {
            let form = Vector::integers(engine.masks.ck.len(), RESPONSE_BITS);
            let mut words = form.read_words(&data[1]);
            words[..MANY].iter_mut().for_each(|word| *word += W as u64);
            data[1].clear();
            form.write_words(&mut data[1], &words);
        },
    )
}

#[test]
fn e5_bounds_each_response() {
    let long = Some((0, Abort::Response));
    // Under a gap: sk in Ub, cn in Cb and lk in Ko, each between |S| times its bound and 16 times that.
    let sk = with_masks(|e| e.widen = |m| m.sk[0] += 20_000, |e| e.masks.sk[0] -= 20_000, |_, _| ());
    let cn = with_masks(|e| e.widen = |m| m.cn[0] += 20_000, |e| e.masks.cn[0] -= 20_000, |_, _| ());
    let lk = with_masks(|e| e.widen = |m| m.lk[0] += 1 << 52, |_| (), |_, _| ());
    assert_eq!([sk, cn, lk], [long; 3]);
    // In the open: rk of one party and the sum of ck, each beside a twin inside the bound.
    assert_eq!([with_rk_mask::<3_000>(), with_rk_mask::<6_000>()], [None, long]);
    assert_eq!([with_ck_masks::<3_000>(), with_ck_masks::<7_900>()], [None, long]);
}

#[test]
fn e6_refuses_a_false_projection() {
    for field in 1..4 {
        let change: [After; 3] = [|_, d| d[1][0] ^= 1, |_, d| d[2][0] ^= 1, |_, d| d[3][0] ^= 1];
        assert_eq!(after(Step::Multiply, change[field - 1]), Some((0, Abort::Link)));
    }
}

#[test]
fn e7_refuses_a_false_opening_and_a_false_product() {
    let opened = run(Fault { opened: Some(|sums| sums[0] = sums[0] + Fp::ONE), ..Fault::default() });
    assert_eq!(opened.err(), Some((0, Abort::Openings)));
    assert_eq!(after(Step::Multiply, |_, data| data[0][2] ^= 1), Some((0, Abort::Openings)));
}

/// E1's bound on the joint key: a quotient and a rest at |S| b_key pass, and one more of either is refused.
#[test]
fn e1_bounds_the_key_at_its_edge() {
    let b = 27i64 << 39;
    assert!(key_bound(2) == I192::from_i64(b));
    let at = |quotient: i64, rest: i64| {
        let (modulus, mut x) = (Modulus::Q1, Residues::zero(Modulus::Q1, 1));
        let value = UPSILON.mul_i64(quotient).add(I192::from_i64(rest));
        (modulus.first()..modulus.end()).for_each(|g| x.row_mut(g)[0] = PRIMES[g].of_big(value));
        split(&x, UPSILON, key_bound(2), key_bound(2)).1
    };
    assert_eq!([at(b, b), at(b + 1, 0), at(0, b + 1), at(-b, -b)], [true, false, false, true]);
}

thread_local! {
    /// The field that the next extreme run changes: its number, whether it takes the largest values, and its form.
    static EXTREME: RefCell<Option<(usize, bool, Field)>> = const { RefCell::new(None) };
}

/// A field's bytes with every value at its least or its greatest valid encoding.
fn extreme(field: &Field, largest: bool) -> Vec<u8> {
    let mut out = Vec::new();
    for v in &field.entry {
        let top = if v.modulus != 0 { v.modulus as u128 - 1 } else { (1u128 << v.bits) - 1 };
        crate::wire::write_long(*v, &mut out, &vec![if largest { top } else { 0 }; v.count]);
    }
    out
}

/// The extreme encodings of each field that party 1 sends: each run aborts at party 0, and none panics. It takes
/// a few minutes, so it runs by name.
#[test]
#[ignore]
fn extreme_fields_abort_and_never_panic() {
    for step in [Step::Upload, Step::JointKey, Step::Multiply, Step::Commit, Step::Respond] {
        let fields = Lattice::fields(step, &layout(), 2);
        for i in 0..fields.len() {
            for largest in [false, true] {
                EXTREME.with_borrow_mut(|e| *e = Some((i, largest, fields[i].clone())));
                let change: After = |_, data| {
                    if let Some((i, largest, field)) = EXTREME.with_borrow_mut(|e| e.take())
                        && i < data.len()
                    {
                        data[i] = extreme(&field, largest);
                    }
                };
                let result = after(step, change);
                assert!(
                    result.is_some_and(|(place, _)| place == 0),
                    "{step:?} field {i}, largest {largest}: {result:?}"
                );
            }
        }
    }
}
