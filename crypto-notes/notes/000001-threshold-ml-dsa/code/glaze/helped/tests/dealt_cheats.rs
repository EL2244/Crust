//! False scores and false views on dealt masks. Each cheat opens no lock under all rules, and opens all locks
//! once all signers leave out the rules that stop it.
#![cfg(feature = "lab")]
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
mod dealt_support;
use dealt_support::*;
use glaze_helped::Abort;
use glaze_helped::dealt::lab::{Cheat, Dropped, Lie, rule};
use harness::seed::Seeds;

const ROWS: u32 = 1 << rule::ROWS;

/// One block in which the signer at place 1 lies. All leave out the rules of all, and the liar also those of off.
fn play(lie: Lie, all: &Cheat, off: u32, seeds: Seeds) -> (Rig, Result<End, Abort>) {
    let own = Cheat { lie, off: Dropped { equations: all.off.equations | off }, ..all.clone() };
    let mut rig =
        Rig::changed(five(), seeds, &|i, p| p.cheat(if i == 1 { own.clone() } else { all.clone() }));
    let (mut s, _, request) = rig.before_prove(0);
    let end = rig.proofs(&request).and_then(|proofs| {
        let each = rig.c.proved(&mut s, &proofs)?;
        let replies = rig.answers(&each)?;
        Ok(rig.end(s, &replies))
    });
    (rig, end)
}

fn without(equations: u32) -> Cheat {
    Cheat { off: Dropped { equations }, ..Default::default() }
}

/// The lie fails where all leave out base alone, and works where they are as twin says. The play takes the first seeds
/// on which the liar's score is false by three steps or more.
fn stopped(lie: Lie, base: u32, twin: Cheat) {
    let gains = |r: &u64| {
        let (rig, end) = play(lie, &without(base), 0, Seeds::Run(*r));
        let wide = rig.pools[1].gains()[0].abs() >= 3;
        assert!(!wide || end.unwrap().none(), "{lie:?} under the rules");
        wide
    };
    let seeds = Seeds::Run((0..20).find(gains).expect("a false score"));
    assert!(play(lie, &twin, 0, seeds).1.unwrap().all(), "{lie:?} with the rule left out");
}

#[test]
fn honest_signers_open_all_locks() {
    let ends: Vec<End> =
        (0..3).map(|r| play(Lie::None, &Cheat::default(), 0, Seeds::Run(r)).1.unwrap()).collect();
    assert!(ends.iter().all(End::all) && ends.iter().any(|e| e.signature.is_some()));
}

#[test]
fn a_score_outside_the_tolerance() {
    stopped(Lie::Shift(4), 0, without(1 << rule::UP));
    stopped(Lie::Shift(-4), 0, without(1 << rule::DOWN));
}

#[test]
fn a_false_product() {
    stopped(Lie::Product(40), 0, without(1 << rule::SPLIT));
}

/// The rows would stop this entry too, so both plays leave them out.
#[test]
fn a_middle_part_out_of_range() {
    stopped(Lie::Middle(40), ROWS, without(ROWS | 1 << rule::HIGH));
}

#[test]
fn a_long_entry() {
    // The entry lies below 2^50, so the prover runs out of draws, and the block is used up.
    let lie = Lie::Low(8);
    let (mut rig, end) = play(lie, &Cheat::default(), 0, Seeds::Fixed("cheat"));
    assert_eq!((end.err(), rig.prove(1, &[0, 0])), (Some(Abort::Own), Err(Abort::Refused)));
    assert_eq!(rig.prove(2, &[0, 0]), Err(Abort::Malformed));
    assert!(play(lie, &Cheat::default(), ROWS, Seeds::Fixed("cheat")).1.unwrap().none());
    assert!(play(lie, &without(ROWS), 0, Seeds::Fixed("cheat")).1.unwrap().all());
}

#[test]
fn a_carry_that_is_no_bit() {
    stopped(Lie::Carry(40), 0, without(1 << (rule::BIT + 18)));
}

#[test]
fn a_long_direction() {
    stopped(Lie::Stretch(8), 0, without(1 << rule::NORM));
}

#[test]
fn a_shell_that_the_rank_does_not_allow() {
    stopped(Lie::TopShell, 0, without(3 << rule::LIMB));
    assert!(play(Lie::TopShell, &without(1 << rule::LIMB), 0, Seeds::Fixed("cheat")).1.unwrap().none());
    assert!(play(Lie::TopShell, &without(2 << rule::LIMB), 0, Seeds::Fixed("cheat")).1.unwrap().none());
}

#[test]
fn wraps_that_are_no_bits() {
    stopped(Lie::Wraps, 0, without(3 << (rule::BIT + 16)));
    assert!(play(Lie::Wraps, &without(1 << (rule::BIT + 16)), 0, Seeds::Fixed("cheat")).1.unwrap().none());
    assert!(play(Lie::Wraps, &without(2 << (rule::BIT + 16)), 0, Seeds::Fixed("cheat")).1.unwrap().none());
}

#[test]
fn a_radius_past_its_shell() {
    stopped(Lie::Radius(40), 0, without(1 << rule::RADIUS));
}

#[test]
fn a_false_pad() {
    stopped(Lie::PadSign, 0, without(1 << rule::PAD_SHORT));
    stopped(Lie::PadTwice, 0, without(1 << rule::PAD_LONG));
}

#[test]
fn unequal_twins() {
    stopped(Lie::Twins(32), 0, Cheat { no_link: true, ..Default::default() });
    let end = play(Lie::Twins(32), &Cheat::default(), 0, Seeds::Fixed("cheat")).1.unwrap();
    assert!(end.opened.iter().all(|&x| x == (true, false)), "the value of the pool in the binary field");
}

#[test]
fn parities_of_other_twins() {
    stopped(Lie::Parities(32), 0, Cheat { no_link: true, ..Default::default() });
    let end = play(Lie::Parities(32), &Cheat::default(), 0, Seeds::Fixed("cheat")).1.unwrap();
    assert!(end.opened.iter().all(|&x| x == (false, true)), "the value of the pool modulo p");
}

#[test]
fn a_false_chi() {
    stopped(Lie::Chi(32), 0, Cheat { no_second_lock: true, ..Default::default() });
    let kept = Cheat { no_link: true, ..Default::default() };
    let end = play(Lie::Chi(32), &kept, 0, Seeds::Fixed("cheat")).1.unwrap();
    assert!(end.opened.iter().all(|&x| x == (true, false)));
}

/// On a false proof each keeper's sums miss its keys by values of their own, since each has blinds of its own.
#[test]
fn each_keeper_has_its_own_blinds() {
    let one = play(Lie::Shift(4), &Cheat::default(), 0, Seeds::Fixed("cheat")).1.unwrap().gaps;
    let two = play(Lie::Chi(32), &Cheat::default(), 0, Seeds::Fixed("cheat")).1.unwrap().gaps;
    for (i, j) in [(0, 1), (0, 2), (1, 2)] {
        assert!(one[i].0 != one[j].0 && two[i].1 != two[j].1);
    }
}

#[test]
fn a_direction_picked_after_the_toss() {
    let (rig, end) = play(Lie::LateDirection, &Cheat::default(), 0, Seeds::Fixed("cheat"));
    assert!(end.err() == Some(Abort::Test) && rig.pools[1].gains()[0] > 100);
    let twin = Cheat { no_paths: true, ..Default::default() };
    assert!(play(Lie::LateDirection, &twin, 0, Seeds::Fixed("cheat")).1.unwrap().all());
}

/// An honest signer whose score has slipped sends no proof.
#[test]
fn a_slip_sends_nothing() {
    assert_eq!(play(Lie::Slip(4), &Cheat::default(), 0, Seeds::Fixed("cheat")).1.err(), Some(Abort::Own));
    assert!(play(Lie::Slip(0), &Cheat::default(), 0, Seeds::Fixed("cheat")).1.unwrap().all());
}

/// A void rotation: its owner scores zero and proves nothing, and a checker refuses the proof.
#[test]
fn void_rotations() {
    let void = |at| Cheat { void: Some(at), ..Default::default() };
    let rig = |at, who| {
        Rig::changed(five(), Seeds::Fixed("void"), &|i, p| {
            p.cheat(if i == who { void(at) } else { void((9, 9, 9)) })
        })
    };
    let mut one = rig((0, 0, 2), 2);
    let (_, scores, request) = one.before_prove(0);
    assert!(scores[2][..2] == [0, 0] && scores[2][2..] != [0, 0]);
    let listed: Vec<u8> = scores.iter().flat_map(|s| [s[0], s[1]]).collect();
    assert_eq!(one.prove(2, &[&request[..2], &[0, 0], &listed].concat()), Err(Abort::Refused));
    for (at, want) in [((0, 0, 2), Some(Abort::Test)), ((0, 1, 2), None), ((1, 0, 2), None)] {
        let mut two = rig(at, 3);
        let each = two.before_answer(0).2;
        assert_eq!(two.pools[3].answer(&each[3]).err(), want);
    }
}

/// The coordinator and the signers 3 and 4 tell each honest signer that it only helps.
fn nobody_approves(named: Option<u64>) -> End {
    let cheat = Cheat { named, ..Default::default() };
    let mut rig = Rig::changed(five(), Seeds::Fixed("helpers"), &|_, p| p.cheat(cheat.clone()));
    rig.approvers = 0b11001;
    let (mut s, each) = rig.before_reveal(0);
    let as_helper = |v: u64| written(&each[1], 2, &v.to_le_bytes());
    let mut sent: Messages = [0b11010, 0b11001, 0b11001]
        .iter()
        .enumerate()
        .map(|(i, &v)| rig.pools[i].help(&as_helper(v)).unwrap())
        .collect();
    sent.extend([3, 4].map(|i| rig.reveal(i, &each[i]).unwrap()));
    let request = rig.c.revealed(&mut s, &sent).unwrap();
    let scores = rig.scores(&request).unwrap();
    let request = rig.c.scored(&mut s, &scores, 0).unwrap().unwrap().1;
    let proofs = rig.proofs(&request).unwrap();
    let each = rig.c.proved(&mut s, &proofs).unwrap();
    let replies = rig.answers(&each).unwrap();
    rig.end(s, &replies)
}

#[test]
fn other_approvers_for_each_signer() {
    assert!(nobody_approves(None).none());
    assert!(nobody_approves(Some(0b11001)).all(), "with the approvers left out of the content");
}
