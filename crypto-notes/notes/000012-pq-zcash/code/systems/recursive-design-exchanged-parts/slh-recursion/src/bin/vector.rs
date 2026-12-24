//! vector N: a key from the seeds (N, N + 1, N + 2 in every byte), a message and its signature, in hexadecimal
use slh_recursion::fips205::{be, Key};
fn main() {
    let n: u8 = std::env::args().nth(1).unwrap().parse().unwrap();
    let (key, m) = (Key::from_seeds(&[n; 16], &[n + 1; 16], &[n + 2; 16]), ledger::word(&[n + 3; 32]));
    for x in [ledger::bytes(&[key.vk]), ledger::bytes(&[m]), be(&key.sign(&m))] {
        println!("{}", x.iter().map(|b| format!("{b:02x}")).collect::<String>());
    }
}
