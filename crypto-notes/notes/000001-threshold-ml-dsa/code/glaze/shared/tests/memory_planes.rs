//! An allocator refuses each long vector of the engine's check in turn. The step ends, and not the process.
#[allow(dead_code)]
mod engine_support;
use pingo::Abort;
use pingo::engine::{Engine, Layout, Next, Relay, Replies};
use pingo::params;
use std::alloc::{GlobalAlloc, Layout as Block, System};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

const LAYOUT: Layout = Layout { blocks: 2, attempts: 64 };
/// Blocks of these sizes are counted, and the one with the number in REFUSED is refused.
static SIZES: [AtomicUsize; 2] = [AtomicUsize::new(0), AtomicUsize::new(0)];
static LONGEST: AtomicUsize = AtomicUsize::new(0);
static COUNT: AtomicUsize = AtomicUsize::new(0);
static REFUSED: AtomicUsize = AtomicUsize::new(0);

struct Limit;

#[allow(unsafe_code)]
// SAFETY: each call goes to the system's allocator with the same arguments, or gives the null pointer.
unsafe impl GlobalAlloc for Limit {
    unsafe fn alloc(&self, block: Block) -> *mut u8 {
        LONGEST.fetch_max(block.size(), Relaxed);
        let counted = SIZES.iter().any(|x| x.load(Relaxed) == block.size());
        if counted && COUNT.fetch_add(1, Relaxed) == REFUSED.load(Relaxed) {
            return std::ptr::null_mut();
        }
        unsafe { System.alloc(block) }
    }

    unsafe fn dealloc(&self, at: *mut u8, block: Block) {
        unsafe { System.dealloc(at, block) }
    }
}

#[global_allocator]
static LIMIT: Limit = Limit;

/// The batch takes eight planes and a byte for each product, and each of the next two levels takes sixteen planes.
#[test]
fn each_long_vector_can_be_refused() {
    let held = engine_support::group(&params::row(5, 7, 3).unwrap(), 1);
    let start = |p: usize| Engine::start_on(&held[p].parts(), &[5; 64], LAYOUT).unwrap();
    let step = |e: Engine, p: usize, reply: &[u8]| match e.step_on(&held[p].parts(), reply)? {
        Next::Send(e, out) => Ok((e, out)),
        Next::Pass(_) => Err(Abort::Refused),
    };
    let (mut engines, mut sent): (Vec<_>, Vec<_>) = (0..5).map(start).unzip();
    let (mut relay, mut replies) = (Relay::new(&held[0].d, &[5; 64], LAYOUT), Vec::new());
    while let Replies::All(reply) = relay.round(&sent).unwrap() {
        (engines, sent) = engines.into_iter().enumerate().map(|(p, e)| step(e, p, &reply).unwrap()).unzip();
        replies.push(reply);
    }
    let before = |round: usize| replies[..round - 1].iter().fold(start(0).0, |e, m| step(e, 0, m).unwrap().0);
    let e = before(25);
    LONGEST.store(0, Relaxed);
    assert!(step(e, 0, &replies[24]).is_ok());
    let products = LONGEST.load(Relaxed) / 4;
    assert!(1 << 12 < products && products <= 1 << 15);
    let set = |sizes: [usize; 2]| (0..2).for_each(|x| SIZES[x].store(sizes[x], Relaxed));
    for (round, sizes, blocks) in
        [(25, [4 * products, products], 9), (26, [1 << 14, 0], 16), (27, [1 << 11, 0], 16)]
    {
        for refused in 0..=blocks {
            let e = before(round);
            COUNT.store(0, Relaxed);
            REFUSED.store(refused, Relaxed);
            set(sizes);
            let end = step(e, 0, &replies[round - 1]).err();
            set([0; 2]);
            assert_eq!(end, (refused < blocks).then_some(Abort::Own), "{round} {refused}");
        }
        assert_eq!(COUNT.load(Relaxed), blocks);
    }
}
