//! Each call of a party overwrites the frames that it has used. The test reads its stack as Linux shows it.
#![cfg(target_os = "linux")]
extern crate glaze_lasting as own;
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
#[path = "../../../common/ct/tests/support/left.rs"]
mod left;
#[path = "cases/stack.rs"]
mod stack;
#[path = "cases/stack_setup.rs"]
mod stack_setup;

use common::host::Ask;
use common::play::Play;
use glaze_joined::form::Form as Kind;
use glaze_lasting::coordinator::Block;
use glaze_lasting::params::Form;
use glaze_lasting::zq::Zq;

const FORM: Form = Form::small(1, 3);
/// Bytes of the public head of a store.
const HEAD: usize = 198;
type Bytes = Vec<Vec<u8>>;

/// Pools of three blocks and two groups.
fn pools() -> Vec<Play> {
    Vec::from([Kind::PLAIN, Kind::TOSSED].map(|kind| Play::new(kind, 5, 1, 3, 2)))
}

fn over(p: &Play) -> bool {
    p.round == p.request.rounds()
}

fn replies(p: &mut Play) -> Bytes {
    p.close()
}

fn answers(
    p: &mut Play,
    block: &Block,
    mut replies: Bytes,
    ask: fn(&mut Play, Ask, &[Vec<u8>]) -> Bytes,
) -> Bytes {
    if p.tossed() {
        replies = ask(p, Ask::Open, &[block.open_request(&replies).expect("a request")]);
    }
    block.answer_requests(&p.hub, &replies).expect("requests")
}

fn false_tag(p: &mut Play) {
    p.hosts[2].loaded.store().parts(0).0.tags.data[0] += Zq::ONE;
}
