//! Each call of a party overwrites the frames that it has used. The test reads its stack as Linux shows it.
#![cfg(target_os = "linux")]
extern crate glaze_lasting_levers as own;
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
#[path = "../../../common/ct/tests/support/left.rs"]
mod left;
#[path = "../../lasting/tests/cases/stack.rs"]
mod stack;
#[path = "../../lasting/tests/cases/stack_setup.rs"]
mod stack_setup;

use common::host::Ask;
use common::play::Play;
use own::class::Class::{A, B, C, HashedA, HashedB, HashedC};
use own::coordinator::Block;
use own::params::Form;
use own::pool::Levers;
use own::zq::Zq;

const FORM: Form = Form::small(1, 1, [3, 2]);
/// Bytes of the public head of a store.
const HEAD: usize = 200;
type Bytes = Vec<Vec<u8>>;

/// Pools of three blocks and two groups, one in each class.
fn pools() -> Vec<Play> {
    let pool = |class| {
        let mut p = Play::new(5, 1, 3, 2);
        p.under(Levers { class, ..common::LEVERS });
        p
    };
    Vec::from([A, B, C, HashedA, HashedB, HashedC].map(pool))
}

fn over(p: &Play) -> bool {
    p.hub.over()
}

fn replies(p: &mut Play) -> Bytes {
    p.worded(true)
}

fn answers<F>(_: &mut Play, block: &Block, replies: Bytes, _: F) -> Bytes
where
    F: Fn(&mut Play, Ask, &[Vec<u8>]) -> Bytes,
{
    block.answer_requests(&replies).expect("requests")
}

fn false_tag(p: &mut Play) {
    p.hosts[2].loaded.store().parts(0).0.joined[0] += Zq::ONE;
}
