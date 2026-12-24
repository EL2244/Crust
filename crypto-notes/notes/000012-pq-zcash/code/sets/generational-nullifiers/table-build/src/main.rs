// Times sorting and tree building for a table of 3*2^d random keys. Usage: table_build d
use std::time::Instant;
fn h(k: u8, m: &[u8]) -> [u8; 32] {
    *blake3::keyed_hash(&[k; 32], m).as_bytes()
}
fn main() {
    let Some(d) = std::env::args().nth(1).and_then(|a| a.parse::<u32>().ok()).filter(|&d| d <= 32) else {
        eprintln!("usage: table_build d, with d at most 32");
        std::process::exit(2)
    };
    let n = 3usize << d;
    let mut v: Vec<[u8; 32]> = (0..n + 1).map(|i| h(1, &i.to_le_bytes())).collect();
    let t = Instant::now();
    v.sort_unstable();
    let sort = t.elapsed();
    let t = Instant::now();
    let mut l: Vec<[u8; 32]> = (0..n / 3).map(|j| h(2, v[3 * j..3 * j + 4].as_flattened())).collect();
    while l.len() > 1 {
        l = l.chunks(2).map(|c| h(3, c.as_flattened())).collect();
    }
    let tree = t.elapsed();
    println!(
        "{n} keys: sort {:.1} s, tree {:.1} s, {:.0} ns per key (root starts with {:02x})",
        sort.as_secs_f64(),
        tree.as_secs_f64(),
        (sort + tree).as_nanos() as f64 / n as f64,
        l[0][0]
    );
}
