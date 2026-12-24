//! No freed block of the heap holds a key, a seed, a share, a nonce, or an opening or pad not yet shown, and no step
//! frees a part of its reply.
#![allow(unsafe_code)]
mod common;

use common::{World, terms};
use harness::Meter;
use harness::seed::{Seeds, fixed};
use nilas::certificate::Identity;
use nilas::commit::{DRAW_NONCE, DRAW_SHARE, NONCE};
use nilas::coordinator::Opening;
use nilas::hash::g;
use nilas::party::Offer;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

thread_local! {
    static SOUGHT: Cell<Option<[[u8; 16]; 4]>> = const { Cell::new(None) };
    static FOUND: Cell<u32> = const { Cell::new(0) };
}

/// An allocator that searches each block before it frees it. A block that grows always moves.
struct Search;

unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if let Ok(Some(sought)) = SOUGHT.try_with(Cell::get) {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            FOUND.set(FOUND.get() + bytes.windows(16).any(|w| sought.iter().any(|s| s == w)) as u32);
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static SEARCH: Search = Search;

#[test]
fn seeds_and_shares_leave_no_copy() {
    let world = World::new(nilas::suite::SET, 2, 3, Seeds::Fixed("wipe"));
    let group = &world.group;
    let (seed, lasting): ([u8; 64], [u8; 64]) = (fixed("seed", 0), fixed("lasting", 0));
    let stream =
        nilas::hash::g(&DRAW_SHARE, &[&seed[..], &lasting, &group.list().hash, &[1]].concat(), 112 + 8192);
    let s1 = nilas::draw::poly(&stream, 112, &group.row().s1);
    let values: Vec<u8> = s1[100..104].iter().flat_map(|x| x.to_le_bytes()).collect();
    let cut = |bytes: &[u8]| bytes[..16].try_into().unwrap();
    SOUGHT.set(Some([cut(&seed), cut(&lasting), cut(&stream[48..]), cut(&values)]));

    // An offer that is dropped, and one that is moved out of a vector, opened and used.
    drop(vec![Offer::new(group, 1, &seed, &lasting).unwrap()]);
    let offers = vec![
        Offer::new(group, 1, &seed, &lasting).unwrap(),
        Offer::new(group, 2, &[2; 64], &[0; 64]).unwrap(),
    ];
    let (offers, sent): (Vec<_>, Vec<_>) = offers.into_iter().unzip();
    let (_, request) = Opening::new(group, &[1, 2], &sent, &[0; 32], &terms()).unwrap();
    let mut opened: Vec<_> =
        offers.into_iter().map(|o| o.open(group, &request, &terms()).unwrap().0).collect();
    drop(opened[0].commit(group, &seed).unwrap());
    drop(opened);
    assert_eq!(FOUND.get(), 0);

    // The control: a plain copy is found.
    drop(std::hint::black_box(seed.to_vec()));
    assert_eq!(FOUND.get(), 1);
    SOUGHT.set(None);
}

/// Moves a live value through a vector that grows.
fn moved<T>(value: T) -> T {
    let mut stock = vec![value];
    stock.reserve(64);
    stock.remove(0)
}

#[test]
fn nonces_openings_and_pads_leave_no_copy() {
    let world = World::new(nilas::suite::SET, 2, 3, Seeds::Fixed("wipe"));
    let (group, seed, cut) = (&world.group, [5; 64], |bytes: &[u8]| bytes[..16].try_into().unwrap());
    let share = g(&DRAW_SHARE, &[&seed[..], &seed, &group.list().hash, &[1]].concat(), 112);
    SOUGHT.set(Some([cut(&share); 4]));
    let (offer, own) = Offer::new(group, 1, &seed, &seed).unwrap();
    let offer = moved(offer);
    SOUGHT.set(None);

    let sent = [own, Offer::new(group, 2, &seed, &seed).unwrap().1];
    let (_, request) = Opening::new(group, &[1, 2], &sent, &[0; 32], &terms()).unwrap();
    let (mut opened, _) = offer.open(group, &request, &terms()).unwrap();
    let kid = *opened.kid();
    let stream = g(&DRAW_NONCE, &[&seed[..], &share[48..], &kid, &[0; 4]].concat(), 48 + 5 * 4096);
    let y = nilas::draw::poly(&stream, 48, &group.row().y1);
    let values: Vec<u8> = y[100..104].iter().flat_map(|x| x.to_le_bytes()).collect();
    let pad = g(&NONCE, &[&kid[..], &[1], &stream[..48]].concat(), 80);
    SOUGHT.set(Some([cut(&stream), cut(&stream[48..]), cut(&values), cut(&pad[64..])]));
    let (nonce, commitment) = opened.commit(group, &seed).unwrap();
    drop(moved(nonce));
    SOUGHT.set(None);
    assert_eq!((FOUND.get(), &commitment[..64]), (0, &pad[..64]));
}

/// Runs a step, and counts the blocks that it frees with a part of this reply in them.
fn watched<T>(reply: Option<&Vec<u8>>, step: impl FnOnce() -> T) -> (T, u32) {
    let cut = |r: &Vec<u8>, at: usize| r[at.min(r.len() - 16)..][..16].try_into().unwrap();
    FOUND.set(0);
    SOUGHT.set(reply.map(|r| [cut(r, 0), cut(r, 64), cut(r, r.len() / 4), cut(r, r.len() / 2)]));
    let out = step();
    SOUGHT.set(None);
    (out, FOUND.replace(0))
}

/// The six replies of party 1 up to a first response, with the counts for the replies of an equal run.
fn replies(world: &World, known: &[Vec<u8>]) -> (Vec<Vec<u8>>, [u32; 6]) {
    let (group, seed) = (&world.group, [6; 64]);
    let ((offer, r0), n0) = watched(known.first(), || Offer::new(group, 1, &seed, &seed).unwrap());
    let (other, sent) = Offer::new(group, 2, &seed, &seed).unwrap();
    let (opening, request) = Opening::new(group, &[1, 2], &[r0.clone(), sent], &[0; 32], &terms()).unwrap();
    let ((opened, r1), n1) = watched(known.get(1), || offer.open(group, &request, &terms()).unwrap());
    let (other, sent) = other.open(group, &request, &terms()).unwrap();
    let (key, request) = opening.finish(group, &[r1.clone(), sent]).unwrap();
    let (mut signer, statement) = opened.finish(group, &request).unwrap();
    let mut other = other.finish(group, &request).unwrap().0;
    let (r2, n2) = watched(known.get(2), || statement.vouch(group, &world.identities[0], &[7; 32]).unwrap());
    let ((nonce, r3), n3) = watched(known.get(3), || signer.commit(group, &seed).unwrap());
    let (second, sent) = other.commit(group, &seed).unwrap();
    let (session, request) = key.reveal(group, &[r3.clone(), sent], &[0; 32], b"", b"m").unwrap();
    let ((bound, r4), n4) =
        watched(known.get(4), || signer.reveal(group, nonce, &request, b"", b"m").unwrap());
    let sent = other.reveal(group, second, &request, b"", b"m").unwrap().1;
    let request = session.answer(group, &key, &[r4.clone(), sent]).unwrap().1;
    let (r5, n5) = watched(known.get(5), || signer.answer(group, bound, &request).unwrap());
    (vec![r0, r1, r2, r3, r4, r5], [n0, n1, n2, n3, n4, n5])
}

#[test]
fn a_step_frees_no_part_of_its_reply() {
    let world = World::new(nilas::suite::SET, 2, 3, Seeds::Fixed("wipe"));
    let known = replies(&world, &[]).0;
    assert_eq!(replies(&world, &known), (known.clone(), [0; 6]));
    // The control: a reply that grows is found.
    assert_eq!(watched(known.first(), || known[0].clone().reserve(1 << 16)).1, 2);
}

/// The commitment, opening and response of the first signer, with the counts for those of an equal run.
fn session(t: usize, known: &[Vec<u8>]) -> (Vec<Vec<u8>>, [u32; 3]) {
    let mut world = World::new(nilas::suite::SET, t, t, Seeds::Fixed("rows"));
    let mut live = world.keygen(&mut Meter::new(t), &Vec::from_iter(0..t)).unwrap();
    let (group, seed) = (&world.group, [6; 64]);
    let (first, rest) = live.signers.split_first_mut().unwrap();
    let ((nonce, r0), n0) = watched(known.first(), || first.commit(group, &seed).unwrap());
    let (nonces, sent): (Vec<_>, Vec<_>) = rest.iter_mut().map(|s| s.commit(group, &seed).unwrap()).unzip();
    let sent = [vec![r0.clone()], sent].concat();
    let (session, request) = live.key.reveal(group, &sent, &[0; 32], b"", b"m").unwrap();
    let ((bound, r1), n1) =
        watched(known.get(1), || first.reveal(group, nonce, &request, b"", b"m").unwrap());
    let others = rest.iter_mut().zip(nonces).map(|(s, y)| s.reveal(group, y, &request, b"", b"m").unwrap().1);
    let openings: Vec<_> = [r1.clone()].into_iter().chain(others).collect();
    let request = session.answer(group, &live.key, &openings).unwrap().1;
    let (r2, n2) = watched(known.get(2), || first.answer(group, bound, &request).unwrap());
    (vec![r0, r1, r2], [n0, n1, n2])
}

#[test]
fn a_step_frees_no_part_of_its_reply_in_any_row() {
    for row in nilas::params::ROWS {
        let known = session(row.t_max, &[]).0;
        assert_eq!(session(row.t_max, &known), (known, [0; 3]));
    }
}

#[test]
fn an_identity_wipes_its_key() {
    let (set, seed) = (nilas::suite::SET, fixed("identity", 0));
    let secret = nilas::ext::keygen(set, &seed).unwrap().1;
    let cut = |at: usize| secret[at..at + 16].try_into().unwrap();
    SOUGHT.set(Some([cut(32), cut(128), cut(1024), cut(secret.len() - 16)]));
    let identity = Identity::from_seed(set, &seed).unwrap();
    drop(identity.sign(b"", b"m", &[0; 32]));
    drop(identity);
    assert_eq!(FOUND.get(), 0);
    // The control: a plain copy is found.
    drop(secret);
    assert_eq!(FOUND.get(), 1);
    SOUGHT.set(None);
}
