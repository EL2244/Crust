//! What pools and calls on samples make public, and their refusals, for the watch on all freed blocks.
use crate::common::host::Host;
use crate::common::play::Play;
use crate::public::{ALL, blocks, by};
use crate::runs::{Bend, PROVE, Run, flip};
use crate::{AT_Z, COMMIT, COUNTERS};
use glaze_joined::form::Form as Kind;
use glaze_joined::keys::Group;
use glaze_joined::rotation;
use glaze_lasting::check;
use glaze_lasting::coordinator::Block;
use glaze_lasting::error::Abort;
use glaze_lasting::inner::{Label, Use, Vectors};
use glaze_lasting::samples::Counters;
use moulin_mpc::ring::I192;
use std::sync::Arc;

pub const KINDS: [Kind; 1] = [Kind::PLAIN];
/// The bits of packed values with their step, and the bytes of the lanes of a proof.
pub const WIDTHS: [[usize; 2]; 3] = [[44, 4], [59, 1], [64, 4]];
pub const SHARED: [usize; 1] = [4608];
/// A proof leaves whole, so none of its lists of small numbers waits.
pub const SMALL: [usize; 0] = [];

pub fn hosts(_: Kind) -> (Arc<Group>, Vec<Host>) {
    crate::common::play::hosts(5, 2, true)
}

/// The vectors of the own places, and the rotation.
pub fn listed(run: &mut Run) {
    let (sid, h) = (run.p.hub.public().sid, &mut run.p.hosts[0]);
    let all = [Use::Upload].into_iter().chain((0..3).map(Use::Block));
    for using in all.filter(|_| run.step == 1) {
        let label = Label { setup: *h.loaded.store().sid(), prover: 0, run: sid, using };
        (0..4).for_each(|x| by(Some(ALL), || drop(Vectors::new(&label, h.loaded.form().own(), 256 * x, 1))));
    }
    if run.step == 3 && h.signer.pooled() {
        let seeded = h.signer.seen().2;
        by(Some(ALL), || drop((rotation::expand(&seeded, 0, 0), rotation::matrix(&seeded, 0, 0))));
    }
}

pub fn answers(_: &mut Run, block: &Block, replies: Vec<Vec<u8>>) -> Option<Vec<Vec<u8>>> {
    block.answer_requests(&replies)
}

pub fn later(run: &Run) -> Vec<u8> {
    run.sent[PROVE..].concat()
}

/// Counters are public once a message holds them.
pub fn formed(_: Kind, seen: &[Vec<u8>], _: bool) {
    let mut all = Vec::new();
    blocks(|x| {
        all.extend(x.iter().filter(|x| x.0 == 0 && [COUNTERS, 420].contains(&x.1.len())).map(|x| x.1.clone()))
    });
    for counters in all.into_iter().map(Counters) {
        let mut bytes = Vec::new();
        counters.write(&mut bytes);
        if seen.iter().any(|m| m.windows(bytes.len()).any(|x| *x == bytes)) {
            by(Some(ALL), || {
                counters.write(&mut Vec::new());
                drop(counters);
            });
        }
    }
}

fn false_tag(p: &mut Play, _: &mut [Vec<u8>]) {
    p.hosts[2].loaded.store().parts(0).0.long[0] += 1 << 20;
}

/// The refusals up to the projections, and from Commit on.
pub fn refusals() -> Vec<(usize, Bend, Abort)> {
    vec![
        (0, |_, r| flip(&mut r[..1], 9, 1), Abort::Task),
        (2, |_, r| flip(&mut r[..1], -1, 1), Abort::Tag),
        (2, |p, _| p.hosts[3].signer.bend_pieces(), Abort::Opening),
        (3, |p, _| p.hosts[2].signer.session().tag_moved(0, Some(0), 0), Abort::Column),
        (
            AT_Z[0] - 1,
            |p, _| p.hosts[0].signer.session().masks_of_z()[9] = I192::from_i128(1 << 99),
            Abort::OwnProjection,
        ),
        (COMMIT, false_tag, Abort::Column),
        (PROVE - 1, |p, _| by(Some(0), || p.hosts[0].signer.retire(0)).expect("a block"), Abort::State),
        (PROVE, |_, r| flip(&mut r[..1], 20, 1), Abort::State),
        (PROVE, |p, _| p.hosts[0].signer.bend_share(Some(0), 0, 1 << 40), Abort::Nobody),
        (PROVE + 1, |_, r| flip(&mut r[..1], 12, 1), Abort::State),
        (PROVE + 1, |_, r| flip(r, -10, 1), Abort::LaneClass),
        (PROVE + 2, |_, r| flip(&mut r[..1], 12, 1), Abort::Tag),
        (PROVE + 2, |_, r| r[0].truncate(99), Abort::Form),
        (PROVE + 2, |_, r| flip(&mut r[..1], 20 + 4 * check::BYTES as isize, 1), Abort::Proof),
        (PROVE + 2, |_, r| flip(&mut r[..1], -3, 1), Abort::Tag),
    ]
}
