//! Known answers of the outer oracle (tools, section 11). Those of Register cover the identifier, H_mat and H_salt.
use aggregate_reference::constants::LABEL_OUTER_KEY;
use aggregate_reference::oracle::{Key, framed, outer_key, round, tree_row};

/// Bytes as hexadecimal.
fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// The words first to last as one string of bytes.
fn word_bytes(first: u64, last: u64) -> Vec<u8> {
    (first..=last).flat_map(|w| w.to_le_bytes()).collect()
}

#[test]
fn outer_answers() {
    // For system 24 and a body of the words 1 to 18: st, row 5 of tree 1, and round 0's blocks 0 and 1.
    let words: Vec<u64> = (1..=18).collect();
    let st = framed(LABEL_OUTER_KEY, &[0; 64], [18, 0, 0, 0, 0, 0, 24, 0], &[&word_bytes(1, 18)]);
    assert_eq!(hex(&st[..8]), "c16f6d98fc70122c");
    let key = Key(st);
    assert_eq!(hex(&tree_row(&key, &words, 5, 1)[0].to_le_bytes()), "cdccc3c5100fe0b2");
    let mut r = round(&key, 24, 0, &[0; 8], &words);
    assert_eq!(hex(&r.cv[0].to_le_bytes()), "7e2f8224f9e949e3");
    assert_eq!(hex(&r.word().to_le_bytes()), "23ae629269acc7fa");
    let mut other = round(&key, 26, 0, &[0; 8], &words);
    assert_ne!(hex(&other.word().to_le_bytes()), "23ae629269acc7fa", "control: another system byte");
}

#[test]
fn key_of_a_statement() {
    // For system 24, id the words 1 to 8 and the statement (1, 65535, 7, 8): st through its body (id, 0, stmt[1..]).
    let id: [u8; 64] = word_bytes(1, 8).try_into().unwrap();
    assert_eq!(hex(&outer_key(24, &id, &[1, 65535, 7, 8]).0[..8]), "c4f5825f19ac40d6");
    assert_ne!(hex(&outer_key(24, &id, &[1, 65535, 7, 9]).0[..8]), "c4f5825f19ac40d6", "control");
}
