//! An allocator that refuses large blocks ends a run of the engine, and not the process. It also counts what a ready
//! pool holds.
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
mod engine_support;
use common::Source;
use harness::Meter;
use harness::seed::Seeds;
use pingo::Abort;
use pingo::bound;
use pingo::engine::{Engine, Layout, Next, Relay, Replies, levels};
use pingo::params;
use pingo::session::Pool;
use std::alloc::{GlobalAlloc, Layout as Block, System};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

const LAYOUT: Layout = Layout { blocks: 32, attempts: 64 };
static FREED: AtomicUsize = AtomicUsize::new(0);
static MOST: AtomicUsize = AtomicUsize::new(usize::MAX);

struct Limit;

#[allow(unsafe_code)]
// SAFETY: each call goes to the system's allocator with the same arguments, or gives the null pointer.
unsafe impl GlobalAlloc for Limit {
    unsafe fn alloc(&self, block: Block) -> *mut u8 {
        if block.size() > MOST.load(Relaxed) { std::ptr::null_mut() } else { unsafe { System.alloc(block) } }
    }

    unsafe fn dealloc(&self, at: *mut u8, block: Block) {
        FREED.fetch_add(block.size(), Relaxed);
        unsafe { System.dealloc(at, block) }
    }
}

#[global_allocator]
static LIMIT: Limit = Limit;

/// The round whose reply is refused if blocks are limited to most bytes from round from on.
fn refused(from: usize, most: usize) -> Option<usize> {
    let (held, layout) = (engine_support::group(&params::row(5, 7, 3).unwrap(), 1), LAYOUT);
    let (mut engines, mut sent): (Vec<_>, Vec<_>) =
        held.iter().map(|h| Engine::start_on(&h.parts(), &[5; 64], layout).unwrap()).unzip();
    let mut relay = Relay::new(&held[0].d, &[5; 64], layout);
    for round in 1.. {
        let Replies::All(reply) = relay.round(&sent).unwrap() else { break };
        sent.clear();
        for (h, e) in held.iter().zip(std::mem::take(&mut engines)) {
            MOST.store(if round >= from { most } else { usize::MAX }, Relaxed);
            let next = e.step_on(&h.parts(), &reply);
            MOST.store(usize::MAX, Relaxed);
            match next {
                Ok(Next::Send(e, out)) => (engines.push(e), sent.push(out)).0,
                other => return (other.err() == Some(Abort::Own)).then_some(round),
            }
        }
    }
    None
}

/// The batch has over 8^6 products, each of its planes four bytes for each, and the next two levels 8^6 and 8^5.
#[test]
fn the_check_refuses_if_memory_is_short_and_a_pool_counts_its_bytes() {
    let plan = levels(&params::row(5, 7, 3).unwrap(), LAYOUT);
    assert!(plan.len() == 7 && plan[0] >= 2);
    assert_eq!(refused(1, plan[0] << 20), None);
    assert_eq!(refused(1, 1 << 20), Some(25));
    assert_eq!(refused(26, (1 << 20) - 1), Some(26));
    assert_eq!(refused(27, (1 << 17) - 1), Some(27));
    let (seeds, layout) = (Seeds::Fixed("memory"), Layout { blocks: 40, attempts: 3 });
    let keys = common::dealt(&params::row(5, 7, 3).unwrap(), &[0, 1, 2, 3, 4], seeds).1;
    let mut run =
        common::pool(&mut Meter::new(7), &keys, layout, Source::Middle(0), seeds, 0, &|_, _| {}).unwrap();
    let pool = run.pools[0].take().unwrap();
    let (stored, before) = (pool.stored(), FREED.load(Relaxed));
    drop(pool);
    let freed = FREED.load(Relaxed) - before;
    assert_eq!(stored, size_of::<Pool>() + freed);
    for form in [bound::Form::Bound, bound::Form::Late] {
        let keys = common::bound::bind_as(&keys, form);
        let mut run =
            common::bound::pool(&mut Meter::new(7), &keys, layout, Source::Middle(0), seeds, 0, false)
                .unwrap();
        let pool = run.signers[0].take().unwrap().pool;
        let (stored, before) = (pool.stored(), FREED.load(Relaxed));
        drop(pool);
        let freed = FREED.load(Relaxed) - before;
        assert_eq!(stored, size_of::<bound::Pool>() + freed);
    }
}
