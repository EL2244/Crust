//! Two parts of the test of form (specification, section 8, step 3), at level 1. Setting B at 2 of 3 with three
//! helpers. Holder 1 and the coordinator are corrupt. The holder deals K as its share, which the products read, and
//! K + delta as its level, which the tags read. Its lock then gives 11 equations on s1 in each attempt. The
//! coordinator relays the two opened combinations as they are, puts zeros in their place, or gives each helper lists
//! of its own that fit and hold its true points. Elimination alone takes 117 attempts for 1,280 unknowns,
//! and fewer serve, since s1 is short. Key generation, hand-off and signing are real, and batches are dealt.
#[path = "support/keygen.rs"]
mod support;
use attacks_gyre_helped::algebra::lock_rows;
use attacks_gyre_helped::dealer::Tape;
use attacks_gyre_helped::judge::report;
use attacks_gyre_helped::lock::read;
use attacks_gyre_helped::world::{hand_off, request};
use gyre_helped::extension::F11;
use gyre_helped::field::{add, mul};
use gyre_helped::key::{V_LEN, inner};
use gyre_helped::keygen::{Committee, K_VALUES, Step};
use gyre_helped::pack::{lane, point, weights};
use support::*;

#[derive(PartialEq)]
enum Opening {
    True,
    Zeros,
    Split,
}

/// The level of the holder named moved takes delta, and holder 1 reads its own lock.
fn play(moved: usize, delta: &[u32], opening: Opening, attempts: usize) -> String {
    let c = Committee::setting_b(3, 2, 3, 1, 1, 1).unwrap();
    // The level moves by delta times the line that is 1 at the lane and 0 at the helper that draws from a stream.
    let mut deal = |p: usize, step: Step, reply: Vec<u8>| {
        if (p, step) != (c.holder_party(moved), Step::Ciphers) {
            return reply;
        }
        let mut lists = read_lists(&reply[1..]);
        for a in (0..3).filter(|a| !c.seeds(p).contains(a)) {
            let e = weights(&[lane(0), point(c.seeds(p)[0])], &[point(a)])[0][0];
            (0..K_VALUES).for_each(|v| lists[a][2 * v + 1] = add(lists[a][2 * v + 1], mul(e, delta[v])));
        }
        [vec![reply[0]], write_lists(&lists)].concat()
    };
    let mut open = |me: usize, step: Step, message: Vec<u8>| match opening {
        Opening::Zeros if step == Step::Form => write_lists(&vec![vec![0; 32]; 3]),
        Opening::Split if step == Step::Form => {
            let own = &read_lists(&message)[me];
            write_lists(&[0, 1, 2].map(|b| columns_at(point(b), &[0, point(me)], &[&[0; 32], own])))
        }
        _ => message,
    };
    let mut parties = start(&c, &first(6)).unwrap();
    if let Err(why) = drive(&c, &mut parties, &mut open, &mut deal) {
        return why;
    }
    let keys = keys_of(&mut parties);
    let (public, mut batch) = (&keys.public, keys.dealt_batch("two keys", attempts));
    let (mut senders, mut signers) = (keys.senders(&mut batch), keys.signers());
    let gap: Vec<F11> = (0..V_LEN).map(|p| F11::at(delta, 11 * p)).collect();
    let (mut rows, mut shown) = (Vec::new(), 0);
    for g in 0..attempts {
        let request = request(&mut signers, g as u32, &[0, 1], 1, &[0, 1, 2]);
        let handed = hand_off(public, &batch, &mut senders, &mut signers, &request).unwrap();
        let got = read(public, &handed, (0, 0), &mut signers, &keys.holders[1]).unwrap();
        shown += usize::from(got.excess != F11::ZERO);
        // The excess is <delta, V0>, with V0 = seen - c * Sigma.
        rows.extend(lock_rows(public, &gap, &got.c_hat, inner(&gap, &got.seen).minus(got.excess)));
    }
    let tests = [[0, 1], [0, 2]].map(|set| test_signature(&keys, &set));
    let found = if shown == 0 { "each lock shows zero" } else { by_elimination(public.pk(), rows) };
    format!("{found}; a test by 0 and 1 {}, by 0 and 2 {}", tests[0], tests[1])
}

#[test]
fn one_key_for_the_products_and_another_for_the_tags() {
    let delta = Tape::new("delta", 0).values(K_VALUES);
    let (check, echo) =
        ("parties [0, 1, 2] refuse at Form (Check)", "parties [0, 1, 2] refuse at Form (Echo)");
    report("two keys, 117 attempts", &play(1, &delta, Opening::True, 117), check);
    report("two keys and zeros, 117 attempts", &play(1, &delta, Opening::Zeros, 117), echo);
    let late = "parties [0, 1, 2] refuse at Rho (Echo)";
    report("two keys and lists for each helper", &play(1, &delta, Opening::Split, 117), late);
    report("the level of honest holder 0 moves, 117 attempts", &play(0, &delta, Opening::True, 117), check);
    let nothing = "each lock shows zero; a test by 0 and 1 signs, by 0 and 2 signs";
    report("one key, 2 attempts", &play(1, &[0; K_VALUES], Opening::True, 2), nothing);
}
