// A parser with a planted fault, which the fuzzer must find.
fn parse(b: &[u8]) -> u8 {
    if b.len() > 4 && b.starts_with(b"pq") && b[2] == 7 {
        b[b[3] as usize]
    } else {
        0
    }
}
fn main() {
    std::process::exit(parse(b"honest input").into())
}
