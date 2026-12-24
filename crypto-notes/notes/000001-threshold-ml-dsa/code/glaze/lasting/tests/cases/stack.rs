//! What each call on a store and on a pool leaves on the stack, for this crate and glaze-lasting-levers. The root of a
//! test names the pools, their rounds and the steps of a call.
use crate::common::host::{Ask, Host};
use crate::common::play::{Play, why};
use crate::left::left;
use own::coordinator::{Block, commit_request};
use own::error::Abort;
use own::member::Member;
use own::sign::{Approval, Step};
use own::store::{self, Write};
use std::hint::black_box;
use std::os::unix::fs::FileExt;

/// Runs f below the bytes that left does not read, and gives the address under which its frames lay.
#[inline(never)]
fn below(f: &mut dyn FnMut()) -> usize {
    let room = [0u8; 2048];
    black_box(&room);
    black_box(f)();
    black_box(&room).as_ptr().addr() / 8 * 8
}

/// Whether a word looks like a piece of a key, a digest or a stream: it is no address, no small number
/// and no bound on a length, such as 2^63 / 24, whose low bytes are equal.
fn wide(word: &[u8; 8]) -> bool {
    let plain = |b: &u8| [0, 0xa5, 0xff].contains(b);
    let bound = word[..7].iter().all(|b| *b == word[0]);
    !bound && !word[6..].iter().all(plain) && word.iter().filter(|b| plain(b)).count() < 3
}

/// A call leaves at most so many bytes and no two wide words in a row but of these names, no three limbs of a residue,
/// and it takes less stack than the README asks of a caller.
fn leaves<T: Send>(most: usize, names: &[u8], name: &str, call: impl FnOnce() -> T + Send) -> T {
    let (mut call, mut out, mut frames) = (Some(call), None, vec![0; 1 << 20]);
    let memory = std::fs::File::open("/proc/self/mem").expect("the own memory");
    let left = left(|| {
        let top = below(&mut || out = call.take().map(|f| f()));
        memory.read_exact_at(&mut frames, (top - (1 << 20)) as u64).expect("a read");
    });
    assert!(left.short == 0 && left.bytes <= most && left.depth < 1_000_000, "{name}: {left:?}");
    let named = |x: &[u8; 8]| (0..3).any(|cut| names.windows(6).any(|y| *y == x[cut..cut + 6]));
    let secret = |x: &&[[u8; 8]]| x.iter().all(|y| wide(y) && !named(y));
    let found = Vec::from_iter(frames.as_chunks().0.windows(2).filter(secret));
    assert!(found.is_empty(), "{name}: {found:x?}");
    let limb = |x: &[u8; 8]| (1 << 32..1 << 44).contains(&u64::from_le_bytes(*x));
    assert!(!frames.as_chunks().0.windows(3).any(|x| x.iter().all(limb)), "{name}: a residue");
    out.expect("a result")
}

/// Addresses and lengths stay in the frames that pass arguments and results.
pub fn wiped<T: Send>(name: &str, call: impl FnOnce() -> T + Send) -> T {
    leaves(256, &[], name, call)
}

/// So do names, where a value with them moves.
fn moved<T: Send>(names: &[u8], name: &str, call: impl FnOnce() -> T + Send) -> T {
    leaves(768, names, name, call)
}

fn written(h: &mut Host, write: Write) -> Result<Vec<u8>, Abort> {
    wiped("written", || h.loaded.written(write))?;
    wiped("resume", || h.signer.resume(&h.loaded))
}

/// A reply at all parties, and the refusal of party 0.
fn round(p: &mut Play) -> Option<Abort> {
    let (replies, h) = (crate::replies(p), &mut p.hosts[0]);
    let first = match wiped(&format!("round {}", p.round), || h.signer.round(&mut h.loaded, &replies[0])) {
        Ok(Step::Send(message)) => Ok(message),
        Ok(Step::Write(write)) => written(h, write),
        Ok(Step::Ready) => Ok(Vec::new()),
        Err(why) => Err(why),
    };
    let rest = p.hosts.iter_mut().zip(&replies).skip(1).map(|(h, r)| h.round(r).map_err(why));
    let (refused, all) = (first.as_ref().err().copied(), [first].into_iter().chain(rest).flatten().collect());
    (p.messages, p.round) = (all, p.round + 1);
    refused
}

/// A step of a block at all parties.
fn ask(p: &mut Play, ask: Ask, requests: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let (key, set, h) = (p.group.digest, p.request.set().to_vec(), &mut p.hosts[0]);
    let (name, request) = (format!("{ask:?}"), &requests[0]);
    let first = match ask {
        Ask::Reveal => {
            let approved = Approval { key: &key, set: &set, message: b"m" };
            wiped(&name, || h.signer.reveal(&h.loaded, request, &approved))
        }
        Ask::Answer => wiped(&name, || h.signer.answer(&mut h.loaded, request)).and_then(|x| written(h, x)),
        _ => wiped(&name, || h.block(ask, request, &[7; 32]).map_err(why)),
    };
    let rest = (1..5).map(|i| p.one(i, ask, &requests[i % requests.len()]));
    [first].into_iter().chain(rest).map(|x| x.expect("an honest step")).collect()
}

#[test]
fn member_load_and_write_wipe_their_frames() {
    let p = crate::pools().remove(0);
    let of = |h: &Host| leaves(256, &p.group.digest, "member", || Member::of(&p.group, h.signer.key()));
    let members = p.hosts.iter().map(of);
    let members = Vec::from_iter(members.map(|x| x.expect("a member")));
    let made = || own::deal::stores(crate::common::SMALL, &members, &[1; 32]).0.remove(0);
    let (names, made) = (made().write().0[..crate::HEAD].to_vec(), made());
    let (mut bytes, mut marks) = moved(&names, "write", || made.write());
    let loaded = moved(&names, "load", || store::load(&members[0], &bytes, &marks));
    let (mut loaded, write) = loaded.expect("a store");
    wiped("written", || loaded.written(write)).expect("the write");
    moved(&names, "drop", || drop(loaded));
    marks[9] ^= 1;
    assert!(wiped("false marks", || store::load(&members[0], &bytes, &marks)).is_err());
    bytes[999] ^= 1;
    assert!(wiped("a false store", || store::load(&members[0], &bytes, &marks)).is_err());
}

#[test]
fn each_step_of_a_pool_and_of_a_call_wipes_its_frames() {
    for mut p in crate::pools() {
        let (task, request, h) =
            (own::coordinator::Pool::new(&p.request).1, p.request.clone(), &mut p.hosts[0]);
        p.messages[0] =
            wiped("start", || h.signer.start(&h.loaded, &request, &task, 99, &[3; 64])).expect("a start");
        assert!(
            wiped("a refused start", || h.signer.start(&h.loaded, &request, &task, 99, &[0; 64])).is_err()
        );
        while !crate::over(&p) {
            assert_eq!(round(&mut p), None);
        }
        let parts = p.parts();
        let cells = ask(&mut p, Ask::Commit, &[commit_request(&parts.1, 0)]);
        let mut block = Block::new(&parts.0, &parts.1, 0, &cells).expect("cells");
        p.approve(b"m");
        assert!(block.take_seeds(b"m", &ask(&mut p, Ask::Reveal, &[block.reveal_request()])));
        let request = block.score_request(vec![block.steer(0)]);
        assert!(block.take_scores(&ask(&mut p, Ask::Score, &[request])));
        let proved = ask(&mut p, Ask::Prove, &[block.prove_request(0, 0)]);
        let request = block.weigh_request(&p.hub, &proved).expect("a request");
        let replies = ask(&mut p, Ask::Weigh, &[request]);
        let requests = crate::answers(&mut p, &block, replies, ask);
        ask(&mut p, Ask::Answer, &requests);
        // A refused call, a retired block and the end.
        let mut request = p.scored(&parts, 1).prove_request(0, 1);
        request[20] ^= 1;
        assert!(wiped("a refused call", || p.one(0, Ask::Prove, &request)).is_err());
        p.one(0, Ask::Commit, &commit_request(&parts.1, 2)).expect("cells");
        wiped("retire", || p.hosts[0].signer.retire(2)).expect("a block");
        wiped("end", || p.hosts[0].signer.end());
        let held = Box::new(p.hosts.remove(1).signer);
        moved(&[], "the drop of a signer", || drop(held));
    }
}

#[test]
fn so_does_a_step_that_marks_a_partner() {
    let mut p = crate::pools().remove(0);
    crate::false_tag(&mut p);
    let refused = (0..9).find_map(|_| round(&mut p));
    assert_eq!(refused, Some(Abort::Column));
}
