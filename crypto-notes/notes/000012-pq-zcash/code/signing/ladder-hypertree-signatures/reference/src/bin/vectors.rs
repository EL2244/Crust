//! Test vectors of the guarded signer for the device: vectors SHARE COUNT. Prints the constants, a key and its cache, then messages and replies, in hex.
use ladder::hash::*; use ladder::signer::{guarded::*, *};
fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{x:02x}")).collect() }
fn dg(d: &Dg) -> String { hex(&d.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>()) }
fn main() { let a: Vec<u64> = std::env::args().skip(1).map(|x| x.parse().unwrap()).collect();
    let c = Scheme { s: Set::coded(&[10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], 4, 75, 8), share: a[0] == 1 }; let mut r = Rng::new(9);
    let g = Guarded::new(r.dg(), &c, if c.share { 1 << 16 } else { 26210 }); let path = [1, 2, 3, 0]; let k = g.keygen(&path, Z);
    println!("{} {} {} {}", g.v, g.t0, g.calls[0], dg(&fingerprint(&c, g.v).0));
    println!("{} {} {} {} {}", dg(&g.seed), dg(&path), dg(&k.0), dg(&k.1), hex(&g.session(&Request { path, ak: Z, tau: Z, m: Z, stop: None }, &|| Z, true, Z, &[]).unwrap().out));
    for _ in 0..a[1] { let m = r.dg(); let o = g.session(&Request { path, ak: k.0, tau: k.1, m, stop: Some(0) }, &|| m, true, Z, &[]).unwrap().out;
        assert!(c.verify(&k.0, &m, &c.expand(&k.0, &m, &o, &k.2))); println!("{} {}", dg(&m), hex(&o)); } }
