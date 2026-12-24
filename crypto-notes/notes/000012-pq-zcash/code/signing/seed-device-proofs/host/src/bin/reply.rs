//! reply t seed network account m rho1 rho2 beta rnd : prints the reference reply in hex.  reply check t FILE : verifies a reply.
use seed_proof::*;
fn hex(s: &str) -> Vec<u64> { words(&(0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect::<Vec<_>>()) }
fn main() { let a: Vec<String> = std::env::args().collect(); let d = |i: usize| -> Dg { hex(&a[i]).try_into().unwrap() }; let check = a.get(1).is_some_and(|s| s == "check");
    if a.len() < if check { 3 } else { 10 } { eprintln!("usage: reply t seed network account m rho1 rho2 beta rnd | reply check t FILE.."); std::process::exit(2); }
    if check { let t = a[2].parse().unwrap(); for f in &a[3..] { let b = std::fs::read(f).unwrap(); println!("{}", (b.len() == 8 * reply_words(t) && verify::verify(t, &target(), &words(&b)).0.is_some()) as u8); } return; }
    let k = Keys::derive(&d(2), a[3].parse().unwrap(), a[4].parse().unwrap()); let t = a[1].parse().unwrap();
    let r = prove::sign(t, &k, &target(), &d(5), [hex(&a[6]).try_into().unwrap(), hex(&a[7]).try_into().unwrap()], prove::Build { beta: d(8), rnd: d(9), ..Default::default() }).unwrap();
    println!("{}", bytes(&r.words).iter().map(|b| format!("{b:02x}")).collect::<String>()); }
