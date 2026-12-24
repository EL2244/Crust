//! A search for freed blocks that hold bytes of one party alone. Each session runs twice on the same seeds. The first run
//! notes words of each block that one party frees with other bytes than zeros. The second strikes out the words that
//! stand in a message, or in blocks that the coordinator or two other parties free. What is left would be a secret of
//! the party, or of the party and one peer.
#![allow(unsafe_code, dead_code)]
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};
use std::collections::HashMap;

use moulin_unaided::{Abort, Coordinator, Party, Session, Step};

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Off,
    Note,
    /// The words are seen at the places of these bits.
    Strike(u8),
}

thread_local! {
    static MODE: Cell<Mode> = const { Cell::new(Mode::Off) };
    /// Two words of a block, with its size.
    static NOTED: RefCell<Vec<([u64; 2], usize)>> = const { RefCell::new(Vec::new()) };
    static SEEN: RefCell<Option<Seen>> = const { RefCell::new(None) };
}

/// Where each noted word was seen, and a table of their low bits that spares most searches.
type Seen = (HashMap<u64, u8>, Vec<bool>);

const LOW: u64 = (1 << 23) - 1;
const PUBLIC: u8 = u8::MAX;

fn word(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes.try_into().unwrap())
}

/// A hash of each run of twelve small numbers of both signs that begins at a multiple of this many words.
fn runs(bytes: &[u8], every: usize) -> Vec<u64> {
    let words = Vec::from_iter(bytes.windows(8).step_by(8).map(|x| word(x) as i64));
    let mixed = |run: &&[i64]| (2..=10).contains(&run.iter().filter(|&&x| x < 0).count());
    let small = |run: &&[i64]| run.iter().all(|x| x.unsigned_abs() >> 32 == 0);
    let hash = |h: u64, x: &i64| (h ^ *x as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(29);
    words.windows(12).step_by(every).filter(small).filter(mixed).map(|run| run.iter().fold(1, hash)).collect()
}

/// The top bit of an address of the heap or the stack.
const ADDRESS: u32 = if cfg!(target_arch = "aarch64") { 47 } else { 46 };

/// Whether a word is neither small, nor an address, nor a small field beside padding.
fn rich(x: &u64) -> bool {
    x >> 32 != 0 && x >> ADDRESS != 1 && *x as u32 >> 16 != 0
}

/// Notes the first two rich words of each quarter of a block, and runs of small numbers.
fn note(bytes: &[u8]) {
    NOTED.with_borrow_mut(|noted| noted.extend(runs(bytes, 64).into_iter().map(|x| ([x, x], bytes.len()))));
    for quarter in bytes.chunks(bytes.len().div_ceil(32).max(2) * 8) {
        let mut words = quarter.windows(8).step_by(8).map(word).filter(rich);
        if let (Some(x), Some(y)) = (words.next(), words.next()) {
            NOTED.with_borrow_mut(|noted| noted.push(([x, y], bytes.len())));
        }
    }
}

fn strike(words: impl Iterator<Item = u64>, at: u8) {
    SEEN.with_borrow_mut(|seen| {
        let Some((seen, low)) = seen else { return };
        for x in words.filter(|x| low[(x & LOW) as usize]) {
            seen.entry(x).and_modify(|places| *places |= at);
        }
    })
}

/// Strikes out the bytes of a message, and its values mod P and pairs of values mod q as memory holds them.
pub fn strike_sent(bytes: &[u8]) {
    let padded = [bytes, &[0; 8]].concat();
    let bits = || padded.windows(8).map(word);
    strike(bits(), PUBLIC);
    strike(bits().flat_map(|x| [x, x >> 4]).map(|x| x & ((1 << 44) - 1)), PUBLIC);
    strike(bits().flat_map(|x| (0..8).map(move |s| x >> s & LOW | (x >> (s + 23) & LOW) << 32)), PUBLIC);
}

/// The search wipes its frames, or the padding of later values would take its words along.
fn search(mode: Mode, bytes: &[u8], step: usize) {
    ct::wiped!(1 << 12, {
        if let Mode::Strike(at) = mode {
            strike(bytes.windows(8).step_by(step).map(word), at);
            strike(runs(bytes, 1).into_iter(), at);
        } else {
            note(bytes);
        }
    })
}

/// The allocator. A block starts as zeros, and one that grows always moves.
struct Search;

unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if let Ok(mode) = MODE.try_with(|mode| mode.replace(Mode::Off)) {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            if mode != Mode::Off {
                search(mode, bytes, layout.align().min(4));
            }
            MODE.set(mode);
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static SEARCH: Search = Search;

/// One of the two runs, or at turn 0 a run with no search, with the place of the party that is watched.
#[derive(Clone, Copy)]
pub struct Run {
    turn: u8,
    watched: usize,
}

impl Run {
    /// Runs a call of the party at this place. The coordinator has no place.
    pub fn at<T>(self, place: Option<usize>, call: impl FnOnce() -> T) -> T {
        MODE.set(match (place == Some(self.watched), self.turn) {
            (true, 1) => Mode::Note,
            (false, 2) => Mode::Strike(place.map_or(PUBLIC, |place| 1 << place)),
            _ => Mode::Off,
        });
        let out = call();
        MODE.set(Mode::Off);
        out
    }
}

/// The sizes of the blocks that the watched party frees with words of its own alone.
pub fn own(watched: usize, mut session: impl FnMut(Run)) -> Vec<usize> {
    session(Run { turn: 1, watched });
    let noted = NOTED.take();
    let (seen, mut low) = (noted.iter().flat_map(|x| x.0.map(|x| (x, 0))), vec![false; 1 << 23]);
    seen.clone().for_each(|x| low[(x.0 & LOW) as usize] = true);
    SEEN.set(Some((seen.collect(), low)));
    session(Run { turn: 2, watched });
    let seen = SEEN.take().unwrap().0;
    let left = noted.iter().filter(|x| x.0.iter().all(|x| seen[x].count_ones() < 2));
    let mut sizes = Vec::from_iter(left.map(|x| x.1));
    sizes.sort_unstable();
    sizes.dedup();
    sizes
}

pub type Seat<'a> = (Box<dyn FnMut(&[u8]) -> Result<Option<Vec<u8>>, Abort> + 'a>, Option<Vec<u8>>);

/// A party that has started. It drops its result at once.
pub fn seat<'a, S: Session + 'a>(
    context: &'a S::Context,
    started: Result<(Party<S>, Vec<u8>), Abort>,
) -> Seat<'a> {
    let (mut party, first) = started.unwrap();
    let next = move |reply: &[u8]| match party.round(context, reply)? {
        Step::Send(message) | Step::Last(message) | Step::Store(_, message) => Ok(Some(message)),
        Step::Listen | Step::Done(_) => Ok(None),
    };
    (Box::new(next), Some(first))
}

/// Carries a session through so many rounds at most, and tells whether it ended. Else the watched party then aborts on
/// a reply of one byte.
pub fn carry<S: Session>(
    run: Run,
    mut at: Coordinator<S>,
    context: &S::Context,
    mut seats: Vec<Seat>,
    rounds: usize,
) -> bool {
    let mut ended = false;
    for _ in 0..rounds {
        for place in at.owing() {
            let message = seats[place].1.take().unwrap();
            strike_sent(&message);
            run.at(None, || at.take(place, &message)).unwrap();
        }
        let turn = run.at(None, || at.close(context)).unwrap();
        for &place in &turn.readers {
            let reply = turn.replies.to(place);
            strike_sent(&reply);
            seats[place].1 = run.at(Some(place), || seats[place].0(&reply)).unwrap();
        }
        ended = turn.done.is_some();
        run.at(None, || drop(turn));
        if ended {
            break;
        }
    }
    assert!(ended || run.at(Some(run.watched), || seats[run.watched].0(&[0])).is_err());
    for (place, (party, message)) in seats.into_iter().enumerate() {
        strike_sent(&message.unwrap_or_default());
        run.at(Some(place), || drop(party));
    }
    run.at(None, || drop(at));
    ended
}

/// Stops a session at its start, after each multiple of so many rounds and at its end. A whole run with no search comes
/// first, since tables that are formed once leave public blocks at one party alone.
pub fn each_stop(watched: usize, step: usize, mut session: impl FnMut(Run, usize) -> bool) {
    session(Run { turn: 0, watched }, usize::MAX);
    for rounds in (0..).step_by(step) {
        let mut ended = false;
        assert_eq!(own(watched, |run| ended = session(run, rounds)), [0; 0], "after {rounds} rounds");
        if ended {
            return;
        }
    }
}
