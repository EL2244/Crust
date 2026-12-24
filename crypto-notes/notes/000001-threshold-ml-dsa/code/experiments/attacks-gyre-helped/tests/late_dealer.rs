//! Values that move late (specification, section 5). Setting A at 3 of 5 with one lane. Helpers 0 and 1 and the
//! coordinator are corrupt. Helper 4 takes its points of dealer 0's sharings from a message with no MAC, and three
//! honest points fit any polynomial of degree 2. The coordinator holds this message back, and asks helpers 2 and 3 for
//! their points of the first coin. If no echo stops them, it then moves the value of each of six dealings, so that one
//! opened value of each is zero, and the corrupt helpers list points that fit. The batch is real, and the play ends
//! when the honest helpers have taken the coin. It shows chosen inputs of the coin's hash, and passes no false show.
#[path = "support/batch.rs"]
mod support;
use attacks_gyre_helped::judge::report;
use attacks_gyre_helped::world::Keys;
use gyre_helped::engine::{Relay, Step, relay};
use gyre_helped::field::{add, sub};
use gyre_helped::keygen::Committee;
use gyre_helped::pack::{Geometry, point};
use gyre_helped::prepare::Preparer;
use gyre_helped::wire::{Abort, Reader};
use support::*;

/// The coordinator moves values late, or in time and so blindly.
fn play(late: bool) -> Result<usize, Abort> {
    let keys = Keys::generate(&Committee::setting_a(5, 3, 1, 1).unwrap(), "late dealer");
    let (geo, task) = (Geometry::new(5, 2, 1).unwrap(), [1; 32]);
    let helper = |a: usize| Preparer::for_key(&keys.public, keys.helpers[a].copy(), task, &[a as u8; 32], 1);
    let mut helpers: Vec<Preparer> = (0..5).map(|a| helper(a).unwrap()).collect();
    let route = |replies: &[Vec<u8>]| match relay(&geo, replies).unwrap() {
        Relay::All(one) => vec![one; 5],
        Relay::Each(all) => all,
    };
    let mut to = vec![task.to_vec(); 5];
    while helpers[0].step() != Step::Echo {
        let replies: Result<Vec<_>, _> = each(&mut helpers, |a, h| h.round(&to[a])).into_iter().collect();
        to = route(&replies?);
    }
    // Each dealing gives three sharings, and dealer 0 enters each with weight 1.
    let moved = |by: &[u32]| {
        let mut first = Reader::new(&to[4]).list(1 << 26).unwrap();
        let rest = &to[4][message(&[&first]).len()..];
        (0..6).for_each(|u| first[u] = add(first[u], by[u]));
        [&message(&[&first]), rest].concat()
    };
    // Helpers 0 to 3 take the dealings of the check. Unless helper 4 does so too, helper 0's echo fills its place.
    let mut echoes = (0..4).map(|a| helpers[a].round(&to[a])).collect::<Result<Vec<_>, _>>()?;
    echoes.push(if late { echoes[0].clone() } else { helpers[4].round(&moved(&[1; 6]))? });
    let echoes = route(&echoes);
    // The honest helpers are asked first.
    let early = (0..4).rev().map(|a| helpers[a].round(&echoes[a])).collect::<Result<Vec<_>, _>>()?;
    let mut lists: Vec<Vec<u32>> = early.iter().rev().map(|reply| lanes_of(&reply[1..])).collect();
    if late {
        let by = |u: usize| {
            let [own, two, three] = [0, 2, 3].map(|a| lists[a][3 * u]);
            let due = through(&[point(0), point(2), point(3)], &[own, two, three], &[point(4)])[0];
            sub(through(&[0, point(2), point(3)], &[0, two, three], &[point(4)])[0], due)
        };
        helpers[4].round(&moved(&Vec::from_iter((0..6).map(by))))?;
    }
    lists.push(lanes_of(&helpers[4].round(&echoes[4])?[1..]));
    let (honest, mut zeros) = ([point(2), point(3), point(4)], 0);
    for c in 0..16 {
        let at = through(&honest, &[lists[2][c], lists[3][c], lists[4][c]], &[0, point(0), point(1)]);
        (lists[0][c], lists[1][c]) = (at[1], at[2]);
        zeros += (at[0] == 0) as usize;
    }
    (2..5).try_for_each(|a| helpers[a].round(&opening(&lists)).map(drop))?;
    Ok(zeros)
}

#[test]
fn a_late_dealer() {
    let words = |got: Result<usize, Abort>| match got {
        Ok(zeros) => format!("the honest helpers take a coin with {zeros} of its 16 values zero"),
        Err(e) => format!("refused ({e:?})"),
    };
    let common = "the honest helpers take a coin with 0 of its 16 values zero";
    report("values moved in time", &words(play(false)), common);
    report("values moved late", &words(play(true)), "refused (Echo)");
}
