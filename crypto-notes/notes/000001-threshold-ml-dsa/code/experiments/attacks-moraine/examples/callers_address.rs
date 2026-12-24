//! Finds two keys of one party with one address, and prints data/callers-address.txt. It takes about 50 minutes of
//! one core, and runs on all cores. An argument cuts the address to that many bits.
#[path = "../tests/callers_kit/near.rs"]
#[allow(dead_code, reason = "the example takes the search alone")]
mod near;

fn main() {
    let bits = std::env::args().nth(1).map_or(64, |x| x.parse().unwrap());
    let threads = std::thread::available_parallelism().unwrap().get();
    let keys = near::Near::new(&[7; 32]);
    let (a, b, calls) = keys.search(bits, threads);
    println!(
        "# The base key comes from 32 seed bytes 7. Lines: the numbers of two keys, their addresses, the calls."
    );
    println!("{a:016x} {b:016x}");
    println!("{:016x} {:016x}", near::address(&keys.key(a)), near::address(&keys.key(b)));
    println!("{calls} = 2^{:.2}", (calls as f64).log2());
}
