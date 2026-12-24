//! Reads the files that `vectors/README.md` describes, from that folder or from the one named by `VECTORS`.

/// Calls `check` on the fields of each line of the file and prints the number of lines.
pub fn for_each(file: &str, mut check: impl FnMut(&[&str])) {
    let stored = concat!(env!("CARGO_MANIFEST_DIR"), "/../../vectors");
    let path = format!("{}/{file}.txt", std::env::var("VECTORS").as_deref().unwrap_or(stored));
    let text = std::fs::read_to_string(&path).expect(&path);
    text.lines().for_each(|line| check(&line.split(' ').collect::<Vec<_>>()));
    assert!(!text.is_empty());
    println!("\npassed {file} {}", text.lines().count());
}

/// The bytes of a field.
pub fn unhex(field: &str) -> Vec<u8> {
    let digits = field.trim_start_matches('-').as_bytes();
    digits.chunks(2).map(|pair| u8::from_str_radix(str::from_utf8(pair).unwrap(), 16).unwrap()).collect()
}
