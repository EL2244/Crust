//! What the calls on secrets leave on the stack. The tests read the stack of their own thread through /proc/self/mem.
use super::common::keys::Listed;
use super::run;
use glaze::key::Rest;
use glaze_joined::coordinator::{Block, commit_request};
use glaze_joined::form::Form;
use glaze_joined::keys::{self, Group, Key, List};
use glaze_joined::pool;
use glaze_joined::sign::Signer;
use std::hint::black_box;
use std::os::unix::fs::FileExt;
use std::sync::Arc;

/// Bytes of stack that are read, more than any call uses.
const DEPTH: usize = 1 << 20;
/// Room above the call, which the read of the stack takes for its own frames.
const ROOM: usize = 4096;
/// The top of the stack, where results by value and the frames of the test lie.
pub const TOP: usize = 1024;

#[inline(never)]
fn fill() {
    black_box(&mut [0xa5u8; DEPTH + 2 * ROOM]);
}

#[inline(never)]
fn below(work: &mut dyn FnMut()) -> usize {
    let room = [0u8; ROOM];
    black_box(work)();
    black_box(&room).as_ptr() as usize
}

/// The result of work, and the count of bytes that it wrote and left other than zero under this depth.
pub fn left<T: Send>(depth: usize, work: impl FnOnce() -> T + Send) -> (T, usize) {
    let (mut work, mut out) = (Some(work), None);
    let read = || {
        let (memory, mut stack) = (std::fs::File::open("/proc/self/mem").unwrap(), vec![0; DEPTH]);
        fill();
        let top = below(&mut || out = work.take().map(|call| call()));
        memory.read_exact_at(&mut stack, (top - DEPTH) as u64).unwrap();
        stack[..DEPTH - depth].iter().filter(|&&b| b != 0 && b != 0xa5).count()
    };
    let count = std::thread::scope(|s| {
        std::thread::Builder::new().stack_size(8 << 20).spawn_scoped(s, read).unwrap().join().unwrap()
    });
    (out.expect("a result"), count)
}

/// The result of a call that leaves no more than the addresses which the frames of its wipes have saved.
pub fn clean<T: Send>(name: &str, call: impl FnOnce() -> T + Send) -> T {
    let (out, count) = left(TOP, call);
    assert!(count < 100, "{name} leaves {count} bytes");
    out
}

/// The calls on rests, entries and keys of a row.
pub fn keys_stay_over_their_wipes(form: Form, number: u8) {
    let key = Listed::passing_in(form, &[number], 5, 4).under_reduced();
    let (row, first) = (key.list.row(number).expect("a row"), &key.members[0][0]);
    let rest =
        |by: i64| Rest { x: first.rest.iter().map(|p| p.map(|x| x * by)).collect(), scale: first.scale };
    for by in [1, 3] {
        let (lent, given) = (rest(by), rest(by));
        assert_eq!(clean("design", || keys::design(&row, &lent).is_ok()), by == 1);
        assert_eq!(clean("tested", || keys::tested(&row, given)).is_ok(), by == 1);
    }
    let (public, centre) = (key.public(), key.centre());
    let entries = || keys::entries(&key.list, number, &public, centre.as_deref(), &key.members[0]);
    let (entry, name) =
        (clean("entries", entries).expect("entries").remove(0), glaze::session::key_name(&public));
    let loaded = clean("load", || keys::load(&name, &key.list, entry)).expect("a key");
    let entry = entries().expect("entries").remove(1);
    clean("checked", || keys::checked(&name, &key.list, entry)).expect("a key");
    // The result takes 64 bytes, and the state of the hash would lie right under it.
    let (_, count) = left(256, || black_box(loaded.hedge(1, b"request", &[1; 32]))[0]);
    assert!(count < 60, "hedge leaves {count} bytes");
}

/// The deal, whose result holds the matrix of the key by value.
pub fn a_deal_stays_over_its_wipe(number: u8) {
    let (list, mut seed) = (List::new(&[number], &[]).expect("a list"), [0; 64]);
    clean("seed", || list.seed(&[1; 32], &mut seed));
    let (_, count) = left(1 << 16, || keys::deal(&list, &[1; 32]).is_ok());
    assert!(count < 100, "deal leaves {count} bytes");
}

/// One block through each step, a refused call, a retired block and the drop of the signer.
pub fn signing_stays_over_its_wipes(group: Arc<Group>, keys: Vec<Key>) {
    let (ready, pool) = pool::dealt(&group, &keys, 3, &[1; 32], &run::into_window(&group)).expect("a pool");
    let mut signers = Vec::from_iter(keys.into_iter().map(|k| Signer::new(group.clone(), k)));
    signers.iter_mut().zip(ready).for_each(|(s, r)| clean("take", || s.take(r)).expect("the pool fits"));
    let mut all = |name: &str, step: &(dyn Fn(usize, &mut Signer) -> Vec<u8> + Sync)| {
        let (first, others) = signers.split_first_mut().expect("signers");
        let mut replies = vec![clean(name, || step(0, first))];
        replies.extend(others.iter_mut().enumerate().map(|(i, s)| step(i + 1, s)));
        replies
    };
    for b in 0..2 {
        let m = commit_request(&pool, b);
        let cells = all("Commit", &|_, s| s.commit(&m, &[1; 32]).unwrap());
        let mut block = Block::new(&group, &pool, b, &cells).expect("sums");
        let m = block.reveal_request();
        assert!(block.take_seeds(b"m", &all("Reveal", &|_, s| run::reveal(s, &m, b"m").unwrap())));
        let m = block.score_request((0..group.row.core.per_block).map(|k| block.steer(k)).collect());
        assert!(block.take_scores(&all("Score", &|_, s| s.score(&m, &[2; 32]).unwrap())));
        let (mut m, tossed) = (block.prove_request(block.call().expect("a call")), group.row.form.tossed());
        let first = |s: &mut Signer, m: &[u8]| if tossed { s.fix(m, &[3; 32]) } else { s.prove(m, &[3; 32]) };
        if b == 1 {
            // A false sum in the call.
            m[20] ^= 1;
            all("a refused call", &|_, s| vec![first(s, &m).is_err() as u8])
                .iter()
                .for_each(|x| assert_eq!(x[0], 1));
            break;
        }
        let mut proofs = all("Prove or Fix", &|_, s| first(s, &m).unwrap());
        if tossed {
            let m = block.call_request(&proofs).expect("a request");
            let m = block.open_request(&all("Call", &|_, s| s.call(&m).unwrap())).expect("a request");
            proofs = all("Open", &|_, s| s.open(&m).unwrap());
        }
        let each = if tossed { block.opened_requests(&proofs) } else { block.answer_requests(&proofs) };
        let each = each.expect("requests");
        all("Answer", &|i, s| s.answer(&each[i]).unwrap());
    }
    let m = commit_request(&pool, 2);
    all("Commit", &|_, s| s.commit(&m, &[1; 32]).unwrap());
    all("retire", &|_, s| s.retire(2).map(|()| Vec::new()).unwrap());
    let first = signers.remove(0);
    clean("the drop", || drop(first));
}

/// The control: a frame that no wipe covers is seen.
#[test]
fn the_read_sees_a_dead_frame() {
    #[inline(never)]
    fn frame() -> u8 {
        black_box(&mut [7u8; 4096])[9]
    }
    assert!(left(TOP, frame).1 > 2048);
}
