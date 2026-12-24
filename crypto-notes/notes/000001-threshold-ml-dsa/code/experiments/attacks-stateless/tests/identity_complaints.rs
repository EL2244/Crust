//! A complaint shows the seed of a KEM key, and a disk holds contributions. Plays beside the corrupt party 3, which
//! lacks the seed of set 3 (proofs/stateless-keygen.md, sections 6 and 7). The group's key counts as found if it
//! signs for stock verifiers.
#[path = "../../../nunatak-stateless/tests/by_hand/mod.rs"]
mod by_hand;
#[path = "../../../nunatak-stateless/tests/common/mod.rs"]
mod common;
mod identity_world;

use attacks_stateless::{report, roomy};
use by_hand::*;
use common::named;
use identity_world::{Finished, World, arm, complaint, deal, forward, open};
use nunatak_stateless::keygen::disk::HEAD;
use seeds::Complaint;

// The kinds of faults, as the variants place them in seeds.rs.
/// One bit flips in the body of an item at its sender, before the pad goes on.
const SENT_BIT: u64 = 8;
/// One bit flips in the body of an item at its receiver, after the pad has come off.
const READ_BIT: u64 = 9;
/// Party 0 is another implementation. It orders the two sets of a deal the other way, and a forward by dealers first.
const OTHER_ORDER: u64 = 10;
/// The seed of a KEM key is set to zero while a hello is made.
const KEM_SEED: u64 = 11;
/// The low bit of the receiver's number flips while a holder makes a forward.
const RECEIVER_BIT: u64 = 12;

const FAULTS: [(u64, &str); 2] = [(SENT_BIT, "a flip at the sender"), (READ_BIT, "a flip at the receiver")];

/// A call on the sender or on the receiver of an item, with the fault armed if it is one of this side. Bit 300 lies in
/// the second contribution of the body.
fn hit<T>(kind: u64, receiver: bool, call: impl FnOnce() -> T) -> T {
    if receiver == (kind == READ_BIT) {
        arm(kind, 1, 300);
    }
    let out = call();
    arm(0, 0, 0);
    out
}

/// Whether a complaint came, and whether the seed in it gives the key.
fn outcome(w: &World, c: Option<Box<Complaint>>, pk: &[u8]) -> String {
    let won = c.as_ref().is_some_and(|c| w.forges_with(&w.opened_by(c), pk));
    format!("complaint {}, group's key {won}", c.is_some())
}

const NOTHING: &str = "complaint false, group's key false";

/// The item for party j in a dealing, with its header.
fn item(d: &Dealing, j: usize) -> Vec<(Header, Item)> {
    items_for(std::slice::from_ref(d), j)
}

/// The list holds the honest dealer 0 and the corrupt dealer 3. One fault hits the item of 0 for party 1, and the run
/// then goes on with the true item.
#[test]
fn fault_in_a_dealt_item() {
    roomy(|| {
        for (kind, name) in FAULTS {
            let mut w = World::new(0, 3);
            let again = hit(kind, false, || deal(&mut w.parties[0], &w.s.hellos[1..2])).expect("a dealing");
            let shown = w.show([item(&again, 1), item(&w.s.dealings[3], 1)].concat(), Vec::new());
            let c = complaint(hit(kind, true, || ask(&mut w.parties[1], &shown)));
            let pk = w.finish().pk;
            report(&format!("a deal, {name}"), &outcome(&w, c, &pk), NOTHING);
        }
    })
}

/// Both listed dealers are honest. Party 2 has lost its writes, and one fault hits the forward of party 0 in its repair.
#[test]
fn fault_in_a_repair() {
    roomy(|| {
        for (kind, name) in FAULTS {
            let mut w = World::new(0, 1);
            let Finished { ended: e, pk, .. } = w.finish();
            let disk = w.parties[2].disk().encode();
            let mut lost = Party::after_loss(2, &w.s.purpose, &w.s.secrets[2], &disk).expect("a head");
            let f = hit(kind, false, || forward(&mut w.parties[0], &w.list, &w.s.hellos[2]));
            let g = forward(&mut w.parties[1], &w.list, &w.s.hellos[2]);
            let forwards = f.into_iter().chain(g).collect();
            let (list, replies, finals, commits) = (w.list.clone(), e.replies, e.finals, e.commits);
            let repair = Request::Repair { list, deals: Vec::new(), forwards, replies, finals, commits };
            let c = complaint(hit(kind, true, || ask(&mut lost, &repair)));
            report(&format!("a repair, {name}"), &outcome(&w, c, &pk), NOTHING);
        }
    })
}

/// After the end the true item is shown again, which anyone may do, and a fault hits its receiver.
#[test]
fn fault_after_the_end() {
    roomy(|| {
        let mut w = World::new(0, 3);
        let pk = w.finish().pk;
        let shown = item(&w.s.dealings[0], 1);
        let again = w.show(shown.clone(), Vec::new());
        let c = complaint(hit(READ_BIT, true, || ask(&mut w.parties[1], &again)));
        report("the list again, a flip at the receiver", &outcome(&w, c, &pk), NOTHING);
        let reply = hit(READ_BIT, true, || ask(&mut w.parties[1], &pairing(shown[0].clone())));
        let outcome = format!("key tags {}", matches!(reply, Ok(Reply::Final { .. })));
        report("a pairing, a flip at the receiver, in place of a complaint", &outcome, "key tags true");
    })
}

/// Party 0 reads true items in its own order, from the start to the end. The run ends among the other three.
#[test]
fn fault_in_a_layout() {
    roomy(|| {
        arm(OTHER_ORDER, 1, 0);
        let mut w = World::new(1, 3);
        let shown = w.show(w.s.items(0), Vec::new());
        let c = complaint(ask(&mut w.parties[0], &shown));
        let pk = w.finish_among([1, 2, 3]).pk;
        report("a deal to another implementation", &outcome(&w, c, &pk), NOTHING);

        let mut w = World::new(1, 2);
        let Finished { ended: e, pk, .. } = w.finish_among([1, 2, 3]);
        let forwards = Vec::from_iter([1, 2].map(|i| forward(&mut w.parties[i], &w.list, &w.s.hellos[0])));
        let (list, replies, finals, commits) = (w.list.clone(), e.replies, e.finals, e.commits);
        let forwards = forwards.into_iter().flatten().collect();
        let repair = Request::Repair { list, deals: Vec::new(), forwards, replies, finals, commits };
        let c = complaint(ask(&mut w.parties[0], &repair));
        arm(0, 0, 0);
        report("a repair of another implementation", &outcome(&w, c, &pk), NOTHING);
    })
}

/// Single faults that need no complaint: in a hello of party 1, and in a forward of party 0 to the corrupt party.
#[test]
fn fault_with_no_complaint() {
    roomy(|| {
        let mut w = World::new(0, 1);
        let pk = w.finish().pk;
        let Ok(Reply::Hello(hello)) = hit(KEM_SEED, false, || ask(&mut w.parties[1], &Request::Start)) else {
            panic!("a hello")
        };
        let f = forward(&mut w.parties[0], &w.list, &hello).expect("a forward");
        let won = w.forges_with(&open(&w.pi, &[0; 64], b"forward", 0, &f.list, &f.item), &pk);
        report("a KEM seed of zeros in a hello", &format!("group's key {won}"), "group's key false");
        let f = hit(RECEIVER_BIT, false, || forward(&mut w.parties[0], &w.list, &w.s.hellos[3]));
        let seed = seeds::kem_seed(&w.s.sigmas[3], 0, 0);
        let won = f.is_some_and(|f| w.forges_with(&open(&w.pi, &seed, b"forward", 0, &f.list, &f.item), &pk));
        report("a flip in the number of a receiver", &format!("group's key {won}"), "group's key false");
    })
}

/// Dealer 0 loses its purpose seed, draws anew and deals again, under another table. Party 1 is shown the new item
/// beside the old list.
#[test]
fn a_dealer_deals_again() {
    roomy(|| {
        let mut w = World::new(0, 3);
        let pk = w.finish().pk;
        let mut anew = Party::redraw(0, &w.s.purpose, &w.s.secrets[0], 1, &[77; 32]).expect("a new draw");
        let again = deal(&mut anew, &w.s.hellos[1..2]).expect("a dealing");
        let shown = w.show(item(&again, 1), Vec::new());
        let c = complaint(ask(&mut w.parties[1], &shown));
        report("an item under a new table", &outcome(&w, c, &pk), NOTHING);
    })
}

/// The bytes of a disk with one bit flipped at the first place of a stored value.
fn flipped(disk: &[u8], value: &[u8]) -> Vec<u8> {
    let at = disk.windows(value.len()).position(|x| x == value).expect("a stored value");
    let mut out = disk.to_vec();
    out[at] ^= 1;
    out
}

/// One bit flips at rest in a contribution that party 2 stores. It restarts and is asked to forward to party 0.
#[test]
fn restart_on_a_flipped_contribution() {
    roomy(|| {
        let mut w = World::new(0, 1);
        let pk = w.finish().pk;
        let disk = w.parties[2].disk();
        let stored = flipped(&disk.encode(), &disk.marked.as_ref().expect("a mark").bytes.b[1][3]);
        let restarted = w.s.restore(2, &stored);
        let starts = restarted.is_ok();
        let f = restarted.ok().and_then(|mut p| forward(&mut p, &w.list, &w.s.hellos[0]));
        let shown = f.map(|f| w.show(Vec::new(), vec![f]));
        let c = shown.and_then(|r| complaint(ask(&mut w.parties[0], &r)));
        let outcome = format!("starts {starts}, {}", outcome(&w, c, &pk));
        report(
            "a flip in a stored contribution",
            &outcome,
            "starts false, complaint false, group's key false",
        );
    })
}

/// One bit flips at rest in a public reply that party 2 stores.
#[test]
fn restart_on_a_flipped_reply() {
    roomy(|| {
        let mut w = World::new(0, 1);
        let Finished { ended, kd, .. } = w.finish();
        let value: Vec<u8> =
            ended.replies[1][..8].iter().flat_map(|v| v.to_le_bytes()[..3].to_vec()).collect();
        let restarted = w.s.restore(2, &flipped(&w.parties[2].disk().encode(), &value));
        let held = restarted.ok().and_then(|p| p.stored()).map(|k| Keys::decode(&k).expect("keys").kd != kd);
        report(
            "a flip in a stored reply",
            &format!("keys under another kd {held:?}"),
            "keys under another kd None",
        );
    })
}

/// Party 0 also serves a second purpose, in which the corrupt party holds place 1. By a slip it restarts there on
/// its disk of the first purpose, and the corrupt party shows its hello.
#[test]
fn restart_under_another_purpose() {
    roomy(|| {
        let mut w = World::new(0, 3);
        let pk = w.finish().pk;
        let mut second = w.s.purpose.clone();
        second.task = b"another key".to_vec();
        second.identities.swap(1, 3);
        let (pi, sigma) = (second.digest(), [5; 64]);
        let hello = Hello::make(1, 0, &sigma, &w.s.secrets[3], &second.identities, &pi).expect("a hello");
        let disk = w.parties[0].disk().encode();
        let own = named(Party::new(0, &second, &w.s.secrets[0], &[61; 32]).expect("a party")).disk().encode();
        for (stored, name, built) in [
            (&disk, "the disk of another purpose", "starts false, group's key false"),
            (&own, "its own disk of the second purpose", "starts true, group's key false"),
        ] {
            let restarted = Party::restore(0, &second, &w.s.secrets[0], stored);
            let starts = restarted.is_ok();
            let d = restarted.ok().and_then(|mut p| deal(&mut p, std::slice::from_ref(&hello)));
            let won = d.is_some_and(|d| {
                let context = seeds::table_digest(&pi, 0, &d.header.table);
                let body = open(&pi, &seeds::kem_seed(&sigma, 0, 0), b"deal", 0, &context, &d.items[0]);
                w.forges_with(&body, &pk)
            });
            report(name, &format!("starts {starts}, group's key {won}"), built);
        }
    })
}

/// Party 2 has drawn anew, and party 0 holds its new part. A thief reads the head of the replaced disk, with no
/// identity secret, and replays the old hello.
#[test]
fn the_head_of_a_replaced_disk() {
    roomy(|| {
        let mut w = World::new(0, 1);
        let pk = w.finish().pk;
        let head = Disk::head(&w.parties[2].disk().encode()).expect("a head");
        w.parties[2] = Party::redraw(2, &w.s.purpose, &w.s.secrets[2], 1, &[77; 32]).expect("a new draw");
        let anew = deal(&mut w.parties[2], &w.s.hellos[..1]).expect("a dealing");
        ask(&mut w.parties[0], &pairing(item(&anew, 0).remove(0))).expect("a pairing");
        assert_eq!(w.parties[0].disk().parts[2].map(|p| p.draw), Some(1));
        let f = forward(&mut w.parties[0], &w.list, &w.s.hellos[2]);
        for (sigma, name, built) in [
            (head.sigma, "the old hello and the old head", "forwarded true, group's key true"),
            ([0; 64], "the old hello alone", "forwarded true, group's key false"),
        ] {
            let seed = seeds::kem_seed(&sigma, 0, 0);
            let won = f
                .as_ref()
                .is_some_and(|f| w.forges_with(&open(&w.pi, &seed, b"forward", 0, &f.list, &f.item), &pk));
            report(name, &format!("forwarded {}, group's key {won}", f.is_some()), built);
        }
        let dealt = |d: &Dealing| {
            let (i, context) = (d.header.from, seeds::table_digest(&w.pi, d.header.from, &d.header.table));
            open(&w.pi, &seeds::kem_seed(&head.sigma, i, 0), b"deal", i, &context, &item(d, 2)[0].1)
        };
        let won = w.forges_with(&[dealt(&w.s.dealings[0]), dealt(&w.s.dealings[1])].concat(), &pk);
        report("the old head and the recorded deals", &format!("group's key {won}"), "group's key true");
    })
}

/// A writer of the disk, who reads and sees nothing, puts a head with a purpose seed of its choice in place. The party
/// refuses the disk, notes a loss and starts from the head.
#[test]
fn a_blind_writer_of_a_head() {
    roomy(|| {
        let mut w = World::new(0, 1);
        let pk = w.finish().pk;
        for (writes, name, built) in [
            (true, "one write of a head", "disk refused true, group's key true"),
            (false, "a loss with no write", "disk refused false, group's key false"),
        ] {
            let (mut disk, sigma) = (w.parties[1].disk().encode().to_vec(), [9; 64]);
            let head = Disk::start(RULES, &w.pi, 1, 0, false, &sigma).encode();
            let at = if writes { HEAD } else { 0 };
            disk[..at].copy_from_slice(&head[..at]);
            let mut p = Party::after_loss(1, &w.s.purpose, &w.s.secrets[1], &disk).expect("a head");
            let Ok(Reply::Hello(hello)) = ask(&mut p, &Request::Start) else { panic!("a hello") };
            let f = forward(&mut w.parties[0], &w.list, &hello).expect("a forward");
            let opened = open(&w.pi, &seeds::kem_seed(&sigma, 0, 0), b"forward", 0, &f.list, &f.item);
            let (refused, won) = (w.s.restore(1, &disk).is_err(), w.forges_with(&opened, &pk));
            report(name, &format!("disk refused {refused}, group's key {won}"), built);
        }
    })
}
