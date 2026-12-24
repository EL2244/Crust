//! One ciphertext under two pair keys (proofs/stateless-keygen.md, section 6, and proofs/stateless-four.md, Lemma 5).
//!
//! J signs two messages as E1. Then it deals in sessions for nonces, and asks only E2 for its first exchange. It
//! changes its pair key with E2 once, and sends each first deal again: the same ciphertext, under the new name and
//! MAC. If the slot is the same, E2 answers under the same view on other halves, so two lists of shares travel under
//! one pad, and their XOR tests each guess at a digit of r. All sizes are those of the crate.
#[path = "../../../nunatak-stateless/tests/common/mod.rs"]
mod common;
mod pairs;
use attacks_stateless::{report, roomy};
use nunatak_stateless::adder::Role;
use nunatak_stateless::link::{decrypt_named, encrypt, encrypt_named};
use pairs::{Group, J, Judge, Sent, Signed, Talk, bit, difference, openings, words};

const ROLES: [usize; 3] = [J, 0, 1];
const SESSIONS: u32 = 24;

/// The reply of E2 to E1 after a first deal.
fn first_exchange(group: &mut Group, talk: &mut Talk, deal: Vec<u8>) -> Vec<u8> {
    talk.reply(&mut group.signers[1], 2).expect("a start");
    let mut sent = Sent::default();
    sent[0][2] = Some(deal);
    talk.deliver(&group.own.kd, sent);
    talk.reply(&mut group.signers[1], 2).expect("a reply")[1].take().expect("shares")
}

/// The shares that E2 would send on these halves, if each digit of r had the value rho.
fn shares(group: &Group, talk: &Talk, halves: &[u8], rho: u32) -> Vec<u64> {
    let r = talk.plan().places().iter().fold(0, |r, p| (r & ((1 << p) - 1)) | (rho << p));
    let mut adder = talk.adder(&group.own, Role::Second, &vec![r; 2560]);
    adder.receive(words(halves));
    adder.deal_round(&talk.views[0]);
    adder.open(1, &talk.views[0])
}

#[test]
fn one_ciphertext_under_two_keys() {
    roomy(|| {
        let mut group = Group::generate("attacks-stateless/pairs");
        let judge = Judge::of(&group);
        let signed: Vec<Signed> = (0..2).map(|m| group.sign(&format!("message {m}"))).collect();
        // Under the first key: each nonce that signed, listed beside another nonce, so that the first views differ.
        let mut runs = Vec::new();
        for (m, s) in signed.iter().enumerate() {
            for other in 1..=SESSIONS {
                let session = s.session(1, ROLES, &[s.nu, s.nu + other]);
                let mut talk = Talk::new(&group.own, &session, Default::default());
                let deal = talk.reply(&mut group.signers[J], 0).expect("a deal")[2].take().expect("a deal");
                let (pair, name) = (&group.own.pair[1], &group.own.names[1]);
                let halves = decrypt_named(pair, name, &talk.views[0], J, 1, &deal).expect("its own deal");
                let reply = first_exchange(&mut group, &mut talk, deal.clone());
                runs.push((m, talk, deal, halves, reply));
            }
        }
        group.change_key(1, 1);
        // For each coordinate and digit, the values of r that are still possible, as bits.
        let mut open = vec![vec![[3u8 * 5, 255, 255, 255, 255, 255]; 1280]; signed.len()];
        let mut same = 0;
        for (m, first, deal, halves, reply) in &runs {
            let mut talk = Talk::new(&group.own, &first.session, Default::default());
            let pad = encrypt(&group.own.pair[1], &talk.views[0], J, 1, &vec![0; halves.len()]);
            let moved: Vec<u8> = (0..halves.len()).map(|i| deal[64 + i] ^ pad[i]).collect();
            let again = encrypt_named(&group.own.pair[1], &group.own.names[1], &talk.views[0], J, 1, &moved);
            let seen = words(&difference(reply, &first_exchange(&mut group, &mut talk, again)));
            same += usize::from(talk.views[1] == first.views[1]);
            for rho in 0..8 {
                let (a, b) = (shares(&group, &talk, halves, rho), shares(&group, &talk, &moved, rho));
                for (k, &(digit, _)) in openings(&talk.plan())[0].iter().enumerate() {
                    let misses: Vec<u64> = (40 * k..40 * k + 20).map(|w| a[w] ^ b[w] ^ seen[w]).collect();
                    let value = if digit == 0 { rho % 4 } else { rho };
                    (0..1280).filter(|&c| bit(&misses, c)).for_each(|c| open[*m][c][digit] &= !(1 << value));
                }
            }
        }
        // r is the index of piece J, plus that of the fourth party's piece, plus 1.
        let (mut read, mut seen) = (0, Vec::new());
        for (m, s) in signed.iter().enumerate() {
            let talk = Talk::new(&group.own, &s.session(1, ROLES, &[s.nu]), Default::default());
            let (fourth, places) = (talk.indices(&group.own, 2), talk.plan().places());
            let fits = |c: usize, index: u32| {
                let r = index + fourth[c] + 1;
                (0..6).all(|d| open[m][c][d] >> ((r >> places[d]) % if d == 0 { 4 } else { 8 }) & 1 == 1)
            };
            let single = |c: usize| open[m][c].iter().all(|set| set.count_ones() == 1);
            let hidden = judge.hidden(s);
            read += (0..1280).filter(|&c| single(c) && fits(c, hidden[c])).count();
            seen.push(s.seen(fits));
        }
        let none = "equal views 0 of 48, indices read 0 of 2560";
        report(
            "one replay in each session",
            &format!("equal views {same} of 48, indices read {read} of 2560"),
            none,
        );
        report(
            "the release of one message",
            &judge.on(&seen[..1]),
            "polynomials of s1 0 of 5, forgery false",
        );
        report("the releases of both messages", &judge.on(&seen), "polynomials of s1 0 of 5, forgery false");
    })
}
