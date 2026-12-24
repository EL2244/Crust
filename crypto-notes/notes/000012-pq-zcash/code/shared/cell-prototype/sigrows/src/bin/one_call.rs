//! The preimage-proof signature in the standard mode as a filter, for comparing device firmware with this prover. One request a line; t is decimal and the other values are hexadecimal bytes:
//! "sign t seed path message rnd build" prints the public key, the reply and the second value returned by prove (the keys come from the seed as in Rows, so the path is not used); "check t key message reply" prints 1 or 0.
use sigrows::one_call::*; use base::{bytes, words, Dg}; use prover::circuit::Cx; use std::io::BufRead;
fn un(s: &str) -> Vec<u64> { words(&(0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect::<Vec<_>>()) }
fn hex(w: &[u64]) -> String { bytes(w).iter().map(|b| format!("{b:02x}")).collect() }
fn main() { for l in std::io::stdin().lock().lines() { let l = l.unwrap(); let a: Vec<&str> = l.split(' ').collect(); assert!(matches!((a[0], a.len()), ("sign", 7) | ("check", 5)), "sign takes six values and check four"); let t = a[1].parse().unwrap(); let d = |i: usize| -> Dg { un(a[i]).try_into().unwrap() };
    if a[0] == "sign" { let (k, cs) = (base::h2("ap.ask", &bytes(&d(2))), base::h2("ap.cn", &bytes(&d(2)))); let ak = akey(&k); let (p, n) = prove(t, &k, &ak, &d(4), &cs, Ch { strict: true, rnd: d(5), beta: d(6), ..Ch::default() }); println!("{} {} {n}", hex(&ak), hex(&p)); }
    else { let mut c = Cx::native(); let (k, m) = (c.cd(&d(2)), c.cd(&d(3))); let n = verify_read(&mut c, t, &k, &m, &un(a[4])); println!("{}", (c.ok && a[4].len() == 16 * n) as u8); } } }
