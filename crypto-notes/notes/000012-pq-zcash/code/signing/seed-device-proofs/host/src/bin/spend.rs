//! spend N : prints the seed and the request for a payment from N notes.  spend N FILE : proves the payment with the device's reply in FILE, and verifies the wallet proof.
use base::Rng; use prover::circuit::Shape; use seed_proof::{wallet::*, *};
fn main() { let v: Vec<String> = std::env::args().collect(); let (k, tt, mut r) = (Kind::Device(33), target(), Rng::new(9)); let seed = r.dg(); let a = Account::new(&k, &seed, false); let (ch, n) = aged(&a, v[1].parse().unwrap(), &mut r); let theta = r.dg();
    let (x, _, mut w) = a.pay(&ch, &tt, &n, [(r.dg(), r.dg(), 300_000), (r.dg(), r.dg(), 100_000)], &theta, Default::default()).unwrap(); let hex = |b: Vec<u8>| b.iter().map(|b| format!("{b:02x}")).collect::<String>();
    if v.len() == 2 { return println!("{} {}", hex(bytes(&seed)), hex(a.request(&ch.p, &x, &theta, 2, &n))); }
    w.reply = words(&std::fs::read(&v[2]).unwrap()); let ci = setup(&ch.p, &k, &tt, &Shape::parse(&shape(&ch.p, &k, &tt, 934, 12))); let (y, p) = prove_wallet(&ch.p, &k, &tt, &ci, &w, 1);
    println!("{}", prover::verify::verify(&ci, &y, &p).0 && y[1..5] == digest(&public(&ch.p, &ch.anchor(), &x, w.reply[12] as u8))); }
