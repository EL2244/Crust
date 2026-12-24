//! One name for a run (specification, section 8). Setting B at 2 of 2 with three helpers. Helper 0, holder 0 and the
//! coordinator are corrupt. Honest holder 1 is given the list of helpers in reverse order, so the place y of the
//! helpers is its place 4 - y, and what it reads at the lane is the value at 4. A lock key that holder 0 deals has
//! one value at 0, which the products read, and another at 4, which the tags now read. Its lock then gives 11
//! equations on s1 in each attempt, and elimination alone takes 117 attempts (fewer serve, since s1 is short).
//! Holder 1 would report another digest of the parties to a user. Key generation, hand-off and signing are real, and
//! batches are dealt.
#[path = "support/keygen.rs"]
mod support;
use attacks_gyre_helped::algebra::{lock_rows, mix};
use attacks_gyre_helped::dealer::shown_of;
use attacks_gyre_helped::judge::report;
use attacks_gyre_helped::lock::{less, read};
use attacks_gyre_helped::world::request;
use gyre_helped::ext::{CIPHERTEXT_BYTES as CT, KEY_BYTES};
use gyre_helped::extension::F11;
use gyre_helped::field::{add, inverse, mul, sub};
use gyre_helped::hand_off::collect;
use gyre_helped::hash::{Digest, digest, uniforms};
use gyre_helped::key::{HolderKey, N1, N2, V_E, sigma};
use gyre_helped::keygen::{Committee, K_VALUES, Party, Step};
use gyre_helped::levels::{self, Use};
use gyre_helped::links::{Linking, Links};
use gyre_helped::pack::{point, weights};
use gyre_helped::sign::Signer;
use std::cell::RefCell;
use support::*;

/// The name of the run as the build forms it: the one on which helper 0 makes the fresh key that it sent.
fn name_in_use(c: &Committee) -> (Digest, &'static str) {
    let keys = list(&first(5));
    let sent = start(c, &first(5)).unwrap()[0].round(&TASK).unwrap();
    let bare = digest(b"gyre-helped/keygen", &[&TASK, &shape(c), &[]]);
    let made = |name| Linking::new(0, name, keys.clone(), &lasting(0), &fresh(0), &[0; 32]).unwrap().first();
    if made(&bare).unwrap() == sent[1..] {
        (bare, "holds no list")
    } else {
        (name(c, &keys), "holds the list")
    }
}

/// Puts the first three parts of a length, after a head, in the given order.
fn reorder(bytes: &[u8], head: usize, part: usize, order: [usize; 3]) -> Vec<u8> {
    let parts = order.map(|a| &bytes[head + a * part..][..part]).concat();
    [&bytes[..head], &parts, &bytes[head + 3 * part..]].concat()
}

/// The elements of F in a list of values.
fn elements(values: &[u32]) -> Vec<F11> {
    (0..values.len() / 11).map(|p| F11::at(values, 11 * p)).collect()
}

/// Holder 1 finds helper order[a] at its number a. The order is its own inverse.
fn play(order: [usize; 3], attempts: usize) -> String {
    let c = Committee::setting_b(2, 2, 3, 1, 1, 1).unwrap();
    let (keys, name) = (list(&first(5)), name_in_use(&c).0);
    let mut parties = start(&c, &first(5)).unwrap();
    let told = list(&[order[0], order[1], order[2], 3, 4]);
    parties[4] = Party::new(&c, 4, &TASK, told, &lasting(4), &fresh(4)).unwrap();
    // The place, as the helpers count, of the lane that holder 1 reads, and the place of helper 0 as holder 1 counts.
    let (lane, place) = (if order[0] == 0 { 0 } else { 4 }, point(order[0]));
    let taken = RefCell::new(vec![Vec::new(); 5]);
    let corrupt = |p: usize| -> Links {
        let taken = &taken.borrow()[p];
        links(p, &name, &keys, (&lasting(p), &fresh(p)), [&taken[1], &taken[2]].map(|x: &Vec<u8>| &x[..]))
            .unwrap()
    };
    let packed = |n: usize| 4 + (23 * n).div_ceil(8);
    let mut message = |p: usize, step: Step, bytes: Vec<u8>| {
        taken.borrow_mut()[p].push(bytes.clone());
        match (p, step) {
            (4, Step::Keys) => reorder(&bytes, 0, KEY_BYTES + CT, order),
            (4, Step::Ciphers) => reorder(&bytes, 0, CT + 32, order),
            (4, Step::Final) => reorder(&bytes, 96 + packed(N2), packed(c.handed()) + 36, order),
            _ => bytes,
        }
    };
    let mut reply = |p: usize, step: Step, bytes: Vec<u8>| match (p, step) {
        (4, Step::Start) => reorder(&bytes, 1 + KEY_BYTES, CT, order),
        (4, Step::Keys) => reorder(&bytes, 1, CT + 32, order),
        (4, Step::Ciphers) => {
            // Share and level of K_1 are lines that meet at 0 as holder 1 counts. The points of helper 0 give their
            // gap at the helpers' lane, and the coordinator closes it on the padded points of helpers 0 and 2.
            let mut lists = read_lists(&bytes[1..]);
            lists.swap(0, order[0]);
            let mut own = lists[0].clone();
            levels::pad(&corrupt(0).run[4], &name, Use::Pad, (4, 0), &mut own, false);
            for b in [0, 2] {
                let e = mul(weights(&[0, point(1)], &[point(b)])[0][0], mul(lane, inverse(place)));
                for v in 0..K_VALUES {
                    lists[b][2 * v + 1] = add(lists[b][2 * v + 1], mul(e, sub(own[2 * v], own[2 * v + 1])));
                }
            }
            [vec![bytes[0]], write_lists(&lists)].concat()
        }
        _ => bytes,
    };
    let record = match drive(&c, &mut parties, &mut message, &mut reply) {
        Ok(record) => record,
        Err(why) => return why,
    };
    let mut keys = keys_of(&mut parties);
    let test = test_signature(&keys, &[0, 1]);
    // Holder 0 forms its shares with the weights of holder 1, and signs under the value of its level at that lane.
    let (public, dealt, run) = (&keys.public, keys.holders[0].k().to_vec(), corrupt(3).run.clone());
    let point_of = |b: usize| {
        let mask = uniforms(&mut levels::stream(&run[b], &name, Use::Mask, b, 3), c.handed());
        let masked = last(&c, at(&record, b, Step::Products).1).masked;
        masked.iter().zip(mask).map(|(&x, y)| add(x, y)).collect::<Vec<u32>>()
    };
    let held = order.map(point_of);
    let shares = columns_at(0, &[point(0), point(1), point(2)], &held.each_ref().map(|l| &l[..]));
    let line = &weights(&[0, point(0)], &[lane])[0];
    let tagged = mix(line, &[dealt.clone(), keys.helpers[0].k()[0].clone()]);
    let old = &keys.holders[0];
    let (sigmas, pairs) =
        (shares[N1..].chunks(2816).map(elements).collect(), order.map(|a| old.helpers()[a]));
    let parts = (shares[..N1].to_vec(), tagged.clone(), old.holders().to_vec(), pairs.to_vec());
    keys.holders[0] = HolderKey::from_parts(public, 0, parts.0, sigmas, parts.1, parts.2, parts.3).unwrap();
    // Helper 0's points of s1 and sigma_0. A line has at the lane the value line[0] p(0) + line[1] p(1).
    let helper = corrupt(0);
    let points = unmask(&c, 0, &[0, 1], |j| helper.run[3 + j], &name, at(&record, 0, Step::Products).1);
    let (big, own) = (sigma(public, &points[..N1]), elements(&points[N1..N1 + 2816]));
    let known: Vec<F11> =
        (0..256).map(|p| own[p].minus(tagged[V_E + p].times(big[p])).scale(line[1])).collect();
    let gap: Vec<F11> = less(&dealt, &tagged).iter().map(|d| d.scale(line[0])).collect();
    let mut batch = keys.dealt_batch("reversed", attempts);
    let (mut senders, mut rows) = (keys.senders(&mut batch), Vec::new());
    let mut signers: Vec<Signer> = keys.signers();
    for g in 0..attempts as u32 {
        let bytes = request(&mut signers, g, &[0, 1], 1, &[0, 1, 2]).encode();
        let replies = order.map(|a| senders[a].hand_off(public, &bytes).unwrap());
        let handed = collect(public, &batch.rid, &shown_of(&batch, &[g]), &bytes, &replies).unwrap();
        (0..2).for_each(|j| assert_eq!(signers[j].take(public, &handed.takes[j]), Ok(1)));
        let got = read(public, &handed, (0, 0), &mut signers, &keys.holders[0]).unwrap();
        let y = (0..256).fold(got.excess, |y, p| y.minus(known[p].scale(got.c_hat[p])));
        rows.extend(lock_rows(public, &gap, &got.c_hat, y));
    }
    format!("{}; a test signature {test}", by_elimination(public.pk(), rows))
}

#[test]
fn a_holder_on_the_list_of_helpers_in_reverse_order() {
    let c = Committee::setting_b(2, 2, 3, 1, 1, 1).unwrap();
    report("the name of the run", name_in_use(&c).1, "holds the list");
    report(
        "reverse order, 117 attempts",
        &play([2, 1, 0], 117),
        "parties [0, 1, 2, 3, 4] refuse at Ciphers (Echo)",
    );
    report("one order, 2 attempts", &play([0, 1, 2], 2), "all equations read 0 = 0; a test signature signs");
}
