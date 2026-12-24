//! attack t FILE FILE [swap] [nk in hex] : tries to recover the tag key from two replies.
use seed_proof::*;
fn main() { let a: Vec<String> = std::env::args().collect(); let rd = |i: usize| words(&std::fs::read(&a[i]).unwrap());
    let nk = a[4..].iter().find(|s| s.len() == 64).map(|s| words(&(0..32).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect::<Vec<_>>()).try_into().unwrap());
    let o = attack::recover(a[1].parse().unwrap(), &rd(2), &rd(3), a[4..].iter().any(|s| s == "swap"), nk);
    println!("{} {} {} {}", o.columns, o.unknowns, o.open, o.ask.map_or("-".into(), |k| bytes(&k).iter().map(|b| format!("{b:02x}")).collect::<String>())); }
