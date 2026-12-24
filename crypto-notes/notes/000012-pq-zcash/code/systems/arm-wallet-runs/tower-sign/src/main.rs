//! Derives a key and signs with it, 32 times. Prints the mean time and a digest of the signatures.
use ledger::{blake3, net::Net, signer::Scheme, word::*};

fn main() {
    let (scheme, mut all) = (Scheme::new(&Net::standard().chain_id), vec![]);
    let start = std::time::Instant::now();
    for i in 0..32 {
        let signature = scheme.keygen(&num(i)).sign(&num(100 + i)).unwrap();
        all.push(signature);
    }
    let time = start.elapsed().as_secs_f64() / 32.0;
    let words: Vec<W> = all.iter().flat_map(|s| s.to_bytes()).map(|b| num(b as u64)).collect();
    println!("digest {:016x}\nsign\t{time:.5}", blake3::hash_words(&words)[0]);
}
