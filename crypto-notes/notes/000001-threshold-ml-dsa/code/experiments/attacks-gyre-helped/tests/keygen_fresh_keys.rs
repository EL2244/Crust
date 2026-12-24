//! The MAC of the links, on both fresh keys and the ciphertext (specification, section 8). Setting B at 2 of 3 with
//! three helpers. No party is corrupt. On the links from some holders to the helpers the coordinator puts in a fresh
//! key and a ciphertext of its own, so it knows both secrets of a helper's run key with such a holder. It deals in
//! these holders' place, so that the test of form passes, and takes the masks off the points that the helpers send
//! in their last messages. All parties are real, and the test signature runs on a dealt batch.
#[path = "support/keygen.rs"]
mod support;
use attacks_gyre_helped::judge::{NO_KEY, key, report};
use gyre_helped::ext::{CIPHERTEXT_BYTES as CT, KEY_BYTES, decapsulate, encapsulate, kem_key};
use gyre_helped::key::N1;
use gyre_helped::keygen::{Committee, K_VALUES, Step};
use gyre_helped::links::pair_key;
use gyre_helped::pack::point;
use std::cell::RefCell;
use support::*;

/// The coordinator puts keys, ciphertexts or both on the links of the named holders.
fn play(middle: &[usize], keys_in: bool, texts_in: bool) -> String {
    let c = Committee::setting_b(3, 2, 3, 1, 1, 1).unwrap();
    let (name, own) = (name(&c, &list(&first(6))), [9; 64]);
    // For helper a: its fresh key, and toward holder j the secret that it sent and the secret that it takes.
    let seen = RefCell::new((vec![Vec::new(); 3], [[([0; 32], [0; 32]); 3]; 3]));
    let run = |a: usize, j: usize| {
        let (up, down) = seen.borrow().1[a][j];
        pair_key(b"gyre-helped/run", &name, a, 3 + j, (&up, &down))
    };
    let mut message = |a: usize, step: Step, mut bytes: Vec<u8>| {
        for &j in middle.iter().filter(|_| a < 3) {
            // Holder j is party 3 + j, and stands at place 2 + j among the parties other than helper a.
            if step == Step::Keys && keys_in {
                let at = (2 + j) * (KEY_BYTES + CT);
                bytes[at..at + KEY_BYTES].copy_from_slice(&kem_key(&own));
            } else if step == Step::Ciphers && texts_in {
                let (ct, secret) = encapsulate(&seen.borrow().0[a], &[j as u8; 32]).unwrap();
                bytes[(2 + j) * (CT + 32)..][..CT].copy_from_slice(&ct);
                seen.borrow_mut().1[a][j].1 = secret;
            }
        }
        bytes
    };
    let mut reply = |p: usize, step: Step, bytes: Vec<u8>| {
        match step {
            Step::Start if p < 3 => seen.borrow_mut().0[p] = bytes[1..1 + KEY_BYTES].to_vec(),
            Step::Keys if p < 3 => {
                let sent = |j: usize| decapsulate(&own, &bytes[1 + (2 + j) * (CT + 32)..][..CT]).unwrap();
                (0..3).for_each(|j| seen.borrow_mut().1[p][j].0 = sent(j));
            }
            Step::Ciphers if keys_in && texts_in && p >= 3 && middle.contains(&(p - 3)) => {
                return dealing(&c, p, &[0, 1, 2].map(|a| run(a, p - 3)), &name, &[0; K_VALUES]);
            }
            _ => {}
        }
        bytes
    };
    let mut parties = start(&c, &first(6)).unwrap();
    let record = match drive(&c, &mut parties, &mut message, &mut reply) {
        Ok(record) => record,
        Err(why) => return why,
    };
    let points =
        [0, 1].map(|a| unmask(&c, a, middle, |j| run(a, j), &name, at(&record, a, Step::Products).1));
    let s1 = columns_at(0, &[point(0), point(1)], &[&points[0][..N1], &points[1][..N1]]);
    let keys = keys_of(&mut parties);
    format!(
        "all parties end; {}; a test signature {}",
        key(keys.public.pk(), &s1),
        test_signature(&keys, &[0, 1])
    )
}

#[test]
fn the_coordinator_in_the_middle_of_the_links() {
    let refused = |parties: &str| format!("parties {parties} refuse at Ciphers (Echo)");
    report("both, toward holders 0 and 1", &play(&[0, 1], true, true), &refused("[0, 1, 2, 3, 4]"));
    report("both, toward holder 0 alone", &play(&[0], true, true), &refused("[0, 1, 2, 3]"));
    report("keys alone, toward holders 0 and 1", &play(&[0, 1], true, false), &refused("[0, 1, 2, 3, 4]"));
    report("ciphertexts alone, toward holders 0 and 1", &play(&[0, 1], false, true), &refused("[0, 1, 2]"));
    let honest = format!("all parties end; {NO_KEY}; a test signature signs");
    report("nothing put in", &play(&[0, 1], false, false), &honest);
}
