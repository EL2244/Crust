//! One altered message in one small block: it causes no panic, and it either ends the session or leaves attempts that
//! give no false signature. The online rounds are those of moulin-unaided, whose tests alter them. A run tries a sample of the
//! cases, and HOSTILE_SECONDS=0 tries all.
mod common;

use common::block;
use common::unaided::{Ended, Group, keygen, lucky, sign};
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;
use harness::{Meter, stock};
use moulin_block::suite::Ten;
use moulin_block::{BLOCKS, Tables};
use moulin_unaided::Crs;
use moulin_unaided::engine::Plain;
use moulin_unaided::engine::long::{Lattice, Serves};
use std::cell::RefCell;
use std::collections::HashMap;

#[global_allocator]
static WATCH: Watch = Watch;

const MESSAGE: &[u8] = b"the message that the signers approve";

/// A network that alters nothing, for the sessions around the one under test.
fn calm() -> Meter {
    Meter::new(3).with_threaded_parties()
}

/// A key of 2 of 3 with its tables, which each thread makes once for each seed.
fn started<T>(seeds: Seeds, work: impl FnOnce(&Tables<Ten>, &Group) -> T) -> T {
    type Start = (Tables<Ten>, Group);
    thread_local!(static KEPT: RefCell<HashMap<[u8; 8], Start>> = RefCell::default());
    KEPT.with_borrow_mut(|kept| {
        let (tables, group) = kept.entry(seeds.get("start", 0, 0)).or_insert_with(|| {
            let mut crs = Crs::new();
            let group = lucky(|n| keygen::<Plain>(&mut calm(), &mut crs, (2, 3), BLOCKS, seeds, n));
            let (group, mut tables) = (group.expect("a key"), Tables::new(crs));
            tables.prepare(&group.committee, &group.key, &[1, 3]).expect("a quorum");
            (tables, group)
        });
        work(tables, group)
    })
}

fn preprocessing<E: Serves + Send>() {
    let run = |meter: &mut Meter, seeds: Seeds| {
        started(seeds, |tables, group| {
            let mut ready = block::<E, Ten>(meter, tables, group, &[1, 3], seeds, 0)?;
            for number in ready.coordinator.left() {
                for signature in sign(&mut calm(), &mut ready, &[number], MESSAGE)? {
                    stock::assert_verifies(group.key.public_key(), b"", MESSAGE, &signature);
                }
            }
            Ok::<_, Ended>(())
        })
    };
    campaign(|| Meter::new(3), run).assert_clean();
}

#[test]
fn preprocessing_on_the_plain_engine() {
    preprocessing::<Plain>();
}

#[test]
#[ignore = "slow"]
fn preprocessing_on_the_lattice_engine() {
    preprocessing::<Lattice>();
}
