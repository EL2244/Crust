//! What a class changes for the watch on all freed blocks. The root of a test names class and count of blocks.
use crate::common::LEVERS;
use crate::common::host::Host;
use crate::common::play::Play;
use crate::runs::{Bend, flip};
use crate::shown::refusals;
use crate::{BLOCKS, CLASS};
use glaze_joined::form::Form as Kind;
use glaze_joined::keys::Group;
use glaze_lasting::error::Abort;
use glaze_lasting::pool::{Levers, Request};

/// A hashed class sends z beside the toss, one round earlier.
const EARLIER: usize = CLASS.hashed() as usize;
/// The step of Commit, and the count and bits of z.
pub const COMMIT: usize = 10 - EARLIER;
pub const Z: (usize, u32) = (CLASS.constants().rows, CLASS.constants().z_bits);
/// The step that brings the sum z, and the bytes after it, which are four tags of an echo.
pub const AT_Z: [usize; 2] = [4 - EARLIER, 128 * EARLIER];
/// The count of counters on the places of Upload.
pub const COUNTERS: usize = 20 * (Z.0 + 28).div_ceil(28);
/// The place of the sum z in its reply, after five entries of an echo, and the top bit of its first entry.
const SUM: isize = 480 * EARLIER as isize;
const TOP: u32 = Z.1 + 1;

pub fn request(group: &Group, hosts: &[Host]) -> Request {
    let (loaded, set, levers) =
        (&hosts[0].loaded, &hosts[0].signer.key().set, Levers { class: CLASS, ..LEVERS });
    Request::new(group, loaded.name(), loaded.form(), set, BLOCKS, 2, levers).expect("a request")
}

pub fn replies(p: &mut Play) -> Vec<Vec<u8>> {
    p.worded(true)
}

pub fn cases(_: Kind) -> Vec<(usize, Bend, Abort)> {
    // The squares of a block that opens on a word ride with the first openings of the others.
    let zeros = if BLOCKS > 2 { Abort::Square } else { Abort::LaneClass };
    let more: [(usize, Bend, Abort); 7] = [
        (AT_Z[0], |_, r| flip(r, SUM, 1), Abort::Early),
        (AT_Z[0], |_, r| flip(r, SUM + TOP as isize / 8, 1 << (TOP % 8)), Abort::Projection),
        (5 - EARLIER, |_, r| flip(&mut r[..1], -1, 1), Abort::Tag),
        (6 - EARLIER, |_, r| r.iter_mut().for_each(|x| x.fill(0)), Abort::Square),
        (7 - EARLIER, |_, r| r.iter_mut().for_each(|x| x.fill(0)), zeros),
        (7 - EARLIER, |_, r| flip(r, -40, 1), Abort::LaneClass),
        (8 - EARLIER, |_, r| r[0].fill(0xff), Abort::Form),
    ];
    [refusals(), more.to_vec()].concat()
}
