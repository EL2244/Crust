//! Vectors of links, base transfers and runs.
#[path = "../common/transfers.rs"]
mod common;
use common::{COUNT, Ends, SID, links};
use glaze_lasting::setup::links::{pair_name, seal};
use harness::vectors::Vectors;

#[test]
fn transfers() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/transfers.txt");
    let head = "glaze-lasting, section 5.1: the grower is party 1 and the holder party 0, with 341 transfers each way.";
    let mut v = Vectors::open(path, head);
    v.bytes("psid", &pair_name(&SID, 1, 0));
    v.bytes("link 1 to 2", &seal(&links(4)[1], &SID, &[3; 64], 2, 11, b"a message"));
    let (mut ends, mut sent) = (Ends::new([1, 0], COUNT, 1), Vec::new());
    ends.play(&mut |_, m| sent.push(m.clone())).expect("an honest pair passes");
    for turn in 0..7 {
        if [1, 4].contains(&turn) {
            v.digest(&format!("turn {turn}"), &sent[turn]);
        } else {
            v.bytes(&format!("turn {turn}"), &sent[turn]);
        }
    }
    for (end, name) in ["grower", "holder"].iter().enumerate() {
        let (both, (choices, picked)) =
            (ends.pair[end].sending().expect("strings"), ends.pair[end].receiving().expect("choices"));
        v.bytes(&format!("{name} first pair"), &both[..64]);
        v.digest(&format!("{name} pairs"), &both);
        v.bytes(&format!("{name} choices"), &choices);
        v.digest(&format!("{name} picked"), &picked);
    }
    v.finish();
}
