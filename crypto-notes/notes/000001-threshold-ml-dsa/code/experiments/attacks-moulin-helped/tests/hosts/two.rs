//! Two points always fit a line (the note's first section, and section 1 of the specification). At 2 of 3 with f = 1,
//! signer 2 is corrupt. It sees the honest share of each accept bit, and lists the share that moves the bit to 1. The
//! six rounds run among all three holders, and then among the two signers alone, after party 3 has gone home. No call
//! of the crate cuts a batch to fewer holders, so the play does that through the crate's test feature.
use crate::keyed;
use crate::run::framed;
use crate::world::message;
use attacks_moulin_helped::{at_zero, report};
use harness::{Meter, stock};
use moulin_core::field::Fp;
use moulin_core::fips::LEN_L;
use moulin_core::pack::{Vector, read_values, write_values};
use moulin_helped::committee::batch;
use moulin_helped::coordinator::long;
use moulin_helped::deposit::{LONG, Ready};
use moulin_majority::channel::Channel;
use moulin_majority::coordinator::Turn;
use moulin_majority::wire::{Cut, reply};

/// The batch among parties 1 and 2.
fn narrowed(ready: &mut Ready) {
    let ch = &mut ready.batch_mut().ch;
    (ch.group.k, ch.group.holders) = (1, vec![0, 1]);
    ch.narrow();
}

fn six_rounds(holders: usize) -> String {
    let (mut world, on) = keyed([2, 1, 3], true);
    let task = batch(&on, &[1, 2, 3], &[1, 2], 16, 0, 0).unwrap();
    let mut desk = world.prepare(&mut Meter::new(6), &on, 0, &task).ok().unwrap();
    let mut held = Vec::from_iter((0..holders).map(|i| world.nodes[i].ready.take().unwrap()));
    if holders == 2 {
        held.iter_mut().chain([&mut desk]).for_each(narrowed);
    }
    let (left, m) = (desk.batch().left(), framed(b"", b"approved"));
    let request = desk.batch().request(&left, &m, &[LONG]);
    let start = |(p, ready): (usize, &mut Ready)| {
        if p < 2 { ready.sign_long(&request, &m) } else { ready.help_long(&request, &m) }
    };
    let Ok(started) = held.iter_mut().enumerate().map(start).collect::<Result<Vec<_>, _>>() else {
        return format!("{holders} holders: the honest signer does not start");
    };
    let (mut phases, mut sent): (Vec<_>, Vec<_>) = started.into_iter().unzip();
    let (mut online, mut bits) = (long(&mut desk, &[1, 2, 3], &left, &m).unwrap().0, Vec::new());
    for round in 1..6 {
        let (fields, group) = (online.channel().fields().to_vec(), online.channel().group.clone());
        let listed = |sent: &[Vec<u8>]| {
            let cuts = Vec::from_iter((0..holders).map(|p| Cut::message(&fields, p, &sent[p]).unwrap()));
            reply(&fields, &group, &cuts, &[], &[])
        };
        let mut seen = listed(&sent);
        let mut own = seen.to(1);
        if round == 5 {
            let size = Vector::values(online.live()).len();
            let [b1, b2] = [0, 1].map(|p| read_values::<Fp>(&sent[p][..size]));
            bits = at_zero(&[1, 2], &[&b1, &b2]);
            // The message of a place under the cheater's pair keys, on an entry of its choice.
            let tagged = |from: usize, entry: Vec<Fp>| {
                let mut ch = Channel::new(group.clone(), 1, held[1].batch().ch.pair_keys.clone());
                ch.view = online.channel().view;
                let entry = write_values(&entry);
                let tag = |to| ch.tag(&fields[0].name, from, to, &entry);
                let to =
                    fields[0].to[from].iter().map(|&to| if from == 1 || to == 1 { tag(to) } else { [0; 32] });
                [entry.clone(), to.collect::<Vec<_>>().concat()].concat()
            };
            // The cheater's own process is shown a list that opens to 1, so that it answers on all attempts.
            let half = Fp::from_i64(2).inv();
            let line = |at: i64| {
                Vec::from_iter(b2.iter().map(|&b| Fp::ONE + (b - Fp::ONE) * half * Fp::from_i64(at)))
            };
            let shown =
                (0..holders).map(|p| if p == 1 { sent[1].clone() } else { tagged(p, line(p as i64 + 1)) });
            own = listed(&Vec::from_iter(shown)).to(1);
            sent[1] = tagged(1, b1.iter().map(|&b| b + b - Fp::ONE).collect());
            seen = listed(&sent);
        }
        let _ = online.round(desk.batch(), &Vec::from_iter(sent.iter().cloned().map(Some)));
        for p in 0..holders {
            match phases[p].round(&mut held[p], &if p == 1 { own.clone() } else { seen.to(p) }) {
                Ok(step) => sent[p] = message(&step),
                Err(abort) => {
                    return format!("{holders} holders: party {} ends round {round} on {abort:?}", p + 1);
                }
            }
        }
    }
    let released = sent[0].len() / Vector::values_q(LEN_L).len();
    let Ok(Turn::Done(signatures, _)) =
        online.round(desk.batch(), &Vec::from_iter(sent.into_iter().map(Some)))
    else {
        panic!("round 6 ends the phase")
    };
    let valid = signatures.iter().filter(|s| stock::verifies(on.key.bytes(), b"", b"approved", s)).count();
    let accepted = bits.iter().filter(|&&b| b == Fp::ONE).count();
    format!(
        "{holders} holders: the test accepts {accepted} of {} attempts, the honest signer releases {released} \
         responses, and {valid} of them give valid signatures",
        bits.len()
    )
}

#[test]
fn one_lie_among_two_holders() {
    report(&six_rounds(3), "3 holders: party 1 ends round 5 on Inconsistent");
    report(&six_rounds(2), "2 holders: the honest signer does not start");
}
