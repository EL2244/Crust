//! The Rust signer and verifier of the cell prototype, in the byte format of the device. One request a line, in hex:
//!   sign SET seed m rho    -> kappa signature      (network, key type and bid are the constants of line.rs)
//!   verify SET kappa m signature -> 0 or 1
use sigrows::line::*;
fn words(s: &str) -> Vec<u64> { (0..s.len() / 16).map(|i| u64::from_str_radix(&s[16 * i..16 * i + 16], 16).unwrap().swap_bytes()).collect() }
fn hex(w: &[u64]) -> String { w.iter().map(|x| format!("{:016x}", x.swap_bytes())).collect() }
fn four(s: &str) -> [u64; 4] { words(s).try_into().unwrap() }
fn main() {
    for l in std::io::stdin().lines() {
        let l = l.unwrap(); let t: Vec<&str> = l.split(' ').collect(); let z = if t.get(1) == Some(&"0") { Set::Four } else { Set::Three }; let n = z.o_r() + 14;
        if t[0] == "sign" {
            let seed: Vec<u8> = words(t[2]).iter().flat_map(|x| x.to_le_bytes()).collect();
            let s = sign_r(z, &gen(z, &seed), &four(t[3]), &four(t[4]), &|_, _, _| ());
            println!("{} {}{}{}", hex(&s[..20]), hex(&s[20..n]), s[n..n + 15].iter().map(|x| format!("{x:02x}")).collect::<String>(), hex(&s[n + 15..]));
        } else {
            let b = 16 * (n - 20);
            if t.len() != 5 || t[2..].iter().zip([16 * 20, 64, b + 46]).any(|(x, len)| x.len() != len || !x.bytes().all(|c| c.is_ascii_hexdigit())) { println!("0"); continue; }
            let mut s = words(t[2]); let ak = z.akof(&s);
            s.extend(words(&t[4][..b])); s.extend((0..15).map(|i| u64::from_str_radix(&t[4][b + 2 * i..b + 2 * i + 2], 16).unwrap())); s.extend(words(&t[4][b + 30..]));
            println!("{}", verify(z, &ak, &four(t[3]), &s) as u8);
        }
    }
}
