//! An imported key with f = 1. The cheater 0 holds the string of the last number and not its own, as after swapped links
//! or a slip in one send, and the holder of this number stays away. The callers go from their strings to batches with
//! no reports, no digest to the owner and no trial. The cheater runs the code on a point that lies off the line, and
//! tries no other move. The play shows that check 1 refuses this point before Low, and no more.
mod kit;
#[path = "runs/net.rs"]
mod net;
use harness::seed::Seeds;
use kit::{ALL, Made, report};
use mldsa::ring;
use net::*;
use seed_engine::{Abort, fp, fq, wire};
use yedoma::key::{GROUP_BYTES, Share};
use yedoma::profile::Profile;

/// Runs on one approved message, each on one attempt of a batch of 64. The cheater takes the part of its point that the
/// string of number from fixes. The outcome: runs that a public test closes, runs that all honest parties refuse at a
/// check, runs that open Low, and signatures.
fn runs(p: &Profile, from: usize) -> [usize; 4] {
    let (mut made, seeds) = (Made::new(p, 1).1, Seeds::Run(1));
    made.shares = kit::common::deal(
        p,
        (&made.keys, &kit::record(&made.keys[0].terms, made.keys[0].origin())),
        &seeds.get("key", 0, 0),
        &seeds.get("split", 0, 0),
    )
    .unwrap();
    let (mut stored, (long, short)) = (made.shares[from].encode().to_vec(), made.shares[from].opened());
    let (mut own, x) = (vec![0], from as u32 + 1);
    wire::put_values(&mut own, &long.iter().map(|&v| ring::mul(v, fq::inverse(x))).collect::<Vec<_>>(), 23);
    wire::put_values(&mut own, &short[0].iter().map(|&v| fp::mul(v, fp::inverse(x))).collect::<Vec<_>>(), 10);
    stored[GROUP_BYTES..GROUP_BYTES + own.len()].copy_from_slice(&own);
    made.shares[0] = Share::decode(&stored).unwrap();
    made.shares[0].forge(&made.keys[0]);
    made.group = made.shares[0].group().clone();
    let mut net = Net { made, batches: Vec::new(), limits: ALL };
    let mut all: Vec<_> = (0..p.m).map(|j| net.party(j)).collect();
    net.corrupt(&mut all, 1);
    net.batch(&mut all, &order(p, 64, 64, |a| a));
    let mut ends = [0; 4];
    for (a, gate) in net.ready().into_iter().zip(net.gates()) {
        let mut run = Run::new(&net, &net.call(b"approved", &[a], gate));
        while run.end == End::Open && run.refused.is_empty() {
            run.ask(&mut all, (1 << p.t) - 1, None);
            if run.refused.is_empty() {
                run.answer(&mut truth);
            }
        }
        close(&mut all);
        let honest: Vec<_> = (1..p.t).map(|j| (j, Abort::Test)).collect();
        let end = [
            run.end == End::Closed,
            run.refused == honest,
            !run.opened.is_empty(),
            run.signature(b"approved").is_some(),
        ];
        ends.iter_mut().zip(end).for_each(|(n, x)| *n += usize::from(x));
    }
    ends
}

#[test]
fn the_string_of_another_number() {
    let (folds, flat) = (
        Profile { n: 4, ..Profile::least(1) },
        Profile { n: 5, m: 4, t: 4, flat: true, ..Profile::least(1) },
    );
    let rows = [
        ("three of four", folds, [50, 14, 0, 0], [54, 0, 10, 10]),
        ("four of five, flat", flat, [52, 12, 0, 0], [56, 0, 8, 8]),
    ];
    for (what, p, other, own) in rows {
        report(&format!("{what}: the string of the last number"), runs(&p, p.n - 1), other);
        report(&format!("control, {what}: its own string"), runs(&p, 0), own);
    }
}
