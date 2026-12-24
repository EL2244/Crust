//! Known answers of the calls. The first words are those of aggregate-proof-system.md, section 11.
use aggregate_hash::{Chain, One, Strings, frame, statement_key, stream_block, tree_call_from};
use harness::vectors::Vectors;

fn bytes(w: &[u64]) -> Vec<u8> {
    w.iter().flat_map(|x| x.to_le_bytes()).collect()
}

#[test]
fn known_answers() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/calls.txt");
    let mut v =
        Vectors::open(path, "Calls on the words 1 to 18 under the system byte 24 and the version byte 0x7d.");
    let words: Vec<u64> = (1..=18).collect();
    for (strings, name) in
        [(Strings::Outer, "outer"), (Strings::Flat, "flat-203"), (Strings::Flat142, "flat-142")]
    {
        let key = statement_key(&One, strings, 24, &words);
        let mut chain = Chain::keyed(One, strings, &key, 24);
        let row: [u64; 4] =
            tree_call_from(&One, chain.tree_start(), 18, |k| words[k], frame::tree_tail(1, 0, 5));
        chain.absorb_words(&words);
        v.bytes(&format!("{name}-key"), &bytes(&key));
        v.bytes(&format!("{name}-tree-1-row-5"), &bytes(&row));
        v.bytes(&format!("{name}-round-0-word-0"), &bytes(&[chain.squeeze()]));
    }
    v.bytes("id", &bytes(&aggregate_hash::list_id(&One, &words)));
    v.bytes("salt", &bytes(&aggregate_hash::list_salt(&One, 0x7d, &words)));
    v.bytes("any-salt", &bytes(&aggregate_hash::any_salt(&One)));
    v.bytes("matrix-block-0-at-1", &bytes(&stream_block(&One, &frame::MATRIX_START, 0, &[1])));
    v.finish();
}
