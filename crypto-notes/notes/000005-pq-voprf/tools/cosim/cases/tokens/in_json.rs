use super::*;

/// An entry beyond MAX_KEYS, which a text of MAX_LEN bytes cannot hold.
/// runs: 1
pub fn most_keys(x: &[u64; 16]) -> Vec<u64> {
    let d = Directory { uri: Vec::new(), keys: crate::cosim::values::many(1024 + 1, x[0] as u8) };
    let Some(pieces) = lex(&write_directory(&d)) else { panic!() };
    [parse(&pieces).is_some() as u64].to_vec()
}

/// Outside every object and array, which `parse` refuses earlier.
/// runs: 1
pub fn outermost(x: &[u64; 16]) -> Vec<u64> {
    let p = Parser {
        next: COMMA_OR_END,
        stack: [0; 128],
        depth: 0,
        outer: 0,
        inner: 0,
        uri: Field::Absent,
        listed: false,
        kind: Field::Absent,
        key: Field::Absent,
        not_before: Field::Absent,
        not_after: Field::Absent,
        keys: Vec::new(),
    };
    let pieces = [Piece::Mark(93), Piece::Mark(125), Piece::Text(Vec::new()), Piece::Other];
    let out = [inside(&p, x[0] as u8) as u64, distinct(&pieces) as u64];
    [out[0], out[1], in_entry(&Parser { depth: 3, outer: KEYS, ..p }) as u64].to_vec()
}
