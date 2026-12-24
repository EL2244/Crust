//! The engine and the window, in whole sessions of the plain form at 5 of 7 with three active signers.
mod rogue;
use attacks_pingo::{expect, say};
use pingo::engine::{Coins, Engine, Layout, Next, Parts, Relay, Replies, chain, message_bits, rule};
use pingo::key::Key;
use pingo::session::Pool;
use rogue::{Claim, Table, dealt, encode};
use std::sync::Arc;

/// The messages and replies of an honest run of the circuit, which the coordinator records.
struct Tape {
    sent: Vec<Vec<Vec<u8>>>,
    replies: Vec<Vec<u8>>,
}

/// Runs the 25 rounds of the circuit on the bytes of pool 0. The signers listed run again, and the recorded messages
/// stand for the others. From round 1 on the coordinator sends the recorded replies, changed by flip.
fn circuit(
    keys: &[Arc<Key>],
    layout: Layout,
    again: &[usize],
    old: Option<&Tape>,
    flip: &[(usize, usize)],
) -> Tape {
    let (mut t, list) = Table::named(keys, layout, 0, &[], 0);
    let mut tape = Tape { sent: Vec::new(), replies: Vec::new() };
    for r in 1..=25 {
        let step = |p: usize, x: &mut Pool, last: Option<&Vec<u8>>| match (again.contains(&p), last) {
            (false, _) => old.unwrap().sent[r - 1][p].clone(),
            (_, None) => x.start(&list).unwrap(),
            (_, Some(m)) => x.coins(m).unwrap(),
        };
        let pools = t.pools.iter_mut().flatten().enumerate();
        let sent: Vec<_> = pools.map(|(p, x)| step(p, x, tape.replies.last())).collect();
        let sum = (0..sent[0].len()).map(|i| sent.iter().fold(0, |s, m| s ^ m[i])).collect();
        let mut reply = old.map_or(sum, |o| o.replies[r - 1].clone());
        for at in
            flip.iter().filter(|x| x.0 == r).flat_map(|x| x.1 * layout.count()..(x.1 + 1) * layout.count())
        {
            reply[at / 8] ^= 1 << (at % 8);
        }
        tape.sent.push(sent);
        tape.replies.push(reply);
    }
    tape
}

/// The low twelve bits of each coin, from a recording and one replay. The replay flips the wires of both digits (round
/// 12) and q_8 (round 7), so the bits 0 to 11 of E flip and all else stays. By the form of d_l the two sums of round
/// 13 + l then differ by w_(l - 1) + d_(l - 1) + 1 + the flip of E_l, and d - w gives E.
fn read(old: &Tape, new: &Tape, count: usize) -> Vec<u16> {
    let bit = |t: &Tape, l: usize, k: usize| {
        t.sent[12 + l].iter().fold(0, |s, m| s ^ (m[k / 8] >> (k % 8))) as u16 & 1
    };
    let one = |k: usize| {
        let w = |l: usize| bit(old, l + 1, k) ^ bit(new, l + 1, k) ^ bit(old, l, k) ^ 1 ^ u16::from(l < 11);
        (0..12).fold(0u16, |e, l| e.wrapping_add(bit(old, l, k) << l).wrapping_sub(w(l) << l)) & 4095
    };
    (0..count).map(one).collect()
}

/// Nobody is corrupt. After a first run of the circuit the signers repeat their bytes of Name for a replay with changed
/// replies, and once more for a true run, which goes on to sign. In the control four of them repeat. Bit 12 of a coin
/// stays unread, and it is set with chance 2^-12.
#[test]
fn a_repeat_at_name_by_all_shows_the_coins() {
    let (keys, layout) = (dealt(7, 3), Layout { blocks: 5, attempts: 40 });
    let row = keys[0].group().d.row;
    let old = circuit(&keys, layout, &[0, 1, 2, 3, 4], None, &[]);
    let outputs = |r| message_bits(&row, Layout { blocks: 1, attempts: 1 }, r);
    // Round 7 lists five outputs for each table, then the chain. Round 12 lists the four bits of each digit first.
    assert_eq!((outputs(7), outputs(12), row.chain), (13, 10, 12));
    let flips: Vec<_> = (0..8).map(|e| (12, e)).chain([(7, 10)]).collect();
    let mut t = Table::new(&keys, layout, 0, &[], 0);
    let truth = t.judge_coins();
    let right = |found: &[u16]| found.iter().zip(&truth).filter(|(a, b)| **a == **b & 4095).count();
    let found = read(&old, &circuit(&keys, layout, &[0, 1, 2, 3, 4], Some(&old), &flips), 200);
    let good = read(&old, &circuit(&keys, layout, &[0, 1, 2, 3], Some(&old), &flips), 200);
    say!("all five repeat, one replay: the low 12 bits of {} of 200 coins", right(&found));
    say!("control, one good signer, whose recorded messages are sent again: {} of 200", right(&good));
    let (mut sums, mut signed) = (0, 0);
    for b in 0..5 {
        let x = t.scored(b);
        let total = |k: usize| (t.opened(&x, k) - found[40 * b + k] as i64 + 2048).rem_euclid(4096) - 2048;
        sums += (0..40).filter(|&k| total(k) == t.judge_scores(&x, k)).count();
        let k = (0..40)
            .find(|&k| x.picks[k].is_some() && t.g.d.in_window(t.opened(&x, k).rem_euclid(8192) as u32));
        signed += usize::from(t.call(&x, k.unwrap(), &[None, None, None], &|_, _, _| {}).unwrap().is_some());
    }
    say!(
        "the pool runs again on these coins: {sums} of 200 sums of scores show, and {signed} of 5 blocks sign"
    );
    expect(right(&found) == 200 && right(&good) < 5 && sums == 200 && signed > 2);
}

/// Calls the first attempt of each block whose sum on the d in use lies in the window. It gives the attempts in the
/// window, those among them whose true total lies outside, the signatures, and those on such attempts.
fn calls(t: &mut Table) -> [usize; 4] {
    let mut out = [0; 4];
    for b in 0..t.layout.blocks {
        let x = t.scored(b);
        let inside =
            |&k: &usize| x.picks[k].is_some() && t.g.d.in_window(t.opened(&x, k).rem_euclid(8192) as u32);
        let inside: Vec<_> = (0..t.layout.attempts).filter(inside).collect();
        let wrong: Vec<_> = inside.iter().copied().filter(|&k| t.judge_gap(&x, k) != 0).collect();
        (out[0], out[1]) = (out[0] + inside.len(), out[1] + wrong.len());
        if let Some(&k) = inside.first() {
            let claims: [Option<Claim>; 3] = [None, None, None];
            let signed = t.call(&x, k, &claims, &|_, _, _| {}).unwrap().is_some();
            (out[2], out[3]) =
                (out[2] + usize::from(signed), out[3] + usize::from(signed && wrong.contains(&k)));
        }
    }
    out
}

/// The coordinator alone flips bit 10 of each d in its reply, which moves d by 1,024 up or down, and returns to each
/// signer its own message of Verdict. With a cheater other moves pass where one of the two names is left out.
#[test]
fn a_last_test_that_names_no_target_moves_the_window() {
    let (keys, layout) = (dealt(7, 3), Layout { blocks: 10, attempts: 8 });
    let cases = [
        (0, "all rules"),
        (rule::BLIND_TARGET, "one blind for all targets, nobody corrupt"),
        (rule::PAD_TARGET, "one pad for all targets, nobody corrupt"),
        (rule::BLIND_TARGET | rule::PAD_TARGET, "no target in either"),
    ];
    for (without, what) in cases {
        let (mut t, list) = Table::named(&keys, layout, 0, &[], 0);
        t.pools.iter_mut().flatten().for_each(|x| assert_eq!(x.start_dealt(&list), Ok(t.pid)));
        let parts = |p: usize| {
            let k = &keys[p];
            Parts { d: &k.group().d, set: k.set(), place: p, seeds: &k.seeds, pairs: &k.pairs }
        };
        let start = |p| Engine::start_without(&parts(p), &t.pid, layout, without).unwrap();
        let (mut engines, mut sent): (Vec<_>, Vec<_>) = (0..5).map(start).unzip();
        let (mut relay, mut round, mut digest) = (Relay::new(&t.g.d, &t.pid, layout), 1, t.pid);
        let passed = loop {
            let Replies::All(mut reply) = relay.round(&sent).unwrap() else {
                let end = |(p, e): (usize, Engine)| match e.step_on(&parts(p), &sent[p][..32]) {
                    Ok(Next::Pass(coins)) => Some(coins),
                    _ => None,
                };
                break engines.into_iter().enumerate().filter_map(end).collect::<Vec<_>>();
            };
            if round == 23 {
                reply.iter_mut().for_each(|x| *x = !*x);
            }
            digest = chain(round, &digest, &reply).0;
            let step = |(p, e): (usize, Engine)| match e.step_on(&parts(p), &reply) {
                Ok(Next::Send(e, out)) => (e, out),
                _ => panic!("a message"),
            };
            (engines, sent) = engines.into_iter().enumerate().map(step).unzip();
            round += 1;
        };
        let mut out = [0; 4];
        if passed.len() == 5 {
            t.coins = Coins { masked: passed[0].masked.clone(), digest };
            let own = |p: usize| Coins { masked: passed[p].masked.clone(), digest: passed[p].digest };
            t.toss(&|p, x, fresh| x.coins_dealt(own(p), fresh).unwrap());
            t.ready(&encode(&t.true_toss())).unwrap();
            out = calls(&mut t);
        }
        say!(
            "{what}: {} signers pass; {} of 80 attempts pass the window, {} falsely; {} of 10 blocks sign, {} falsely",
            passed.len(),
            out[0],
            out[1],
            out[2],
            out[3]
        );
        expect(if without == cases[3].0 { passed.len() == 5 && out[3] > 2 } else { passed.is_empty() });
    }
}

/// All follow the rules. In the variant the engine reads the masks of scores from other streams than Score does.
#[test]
fn engine_and_score_read_the_same_masks() {
    let mut t = Table::new(&dealt(7, 3), Layout { blocks: 10, attempts: 40 }, 1, &[], 0);
    let out = calls(&mut t);
    say!(
        "of 400 attempts {} pass the window, {} with a true total outside it; {} of 10 blocks sign, {} on such a total",
        out[0],
        out[1],
        out[2],
        out[3]
    );
    expect(out[0] > 100 && out[1] == 0 && out[2] > 6);
}
