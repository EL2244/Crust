//! Reads lines of a tweak and NI input words in hexadecimal, and prints the hash call's output words for each.
use hashes::hash::*;
fn main() {
    for line in std::io::stdin().lines() {
        let w: Vec<u64> = line.unwrap().split(' ').map(|x| u64::from_str_radix(x, 16).unwrap()).collect();
        println!("{}", h(w[0], &w[1..].try_into().unwrap()).map(|x| format!("{x:x}")).join(" "));
    }
}
