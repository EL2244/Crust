//! Prints a key, a message and a signature for the Lean tests. See rust_vectors.py.
use faest::{Params, Scheme, SecretKey, Variant};
use tf_core::prg::os_random;

fn put(name: &str, bytes: &[u8]) {
    println!("{name} {}", bytes.iter().map(|b| format!("{b:02x}")).collect::<String>());
}

fn main() {
    let set = std::env::args().nth(1).unwrap();
    let scheme = Scheme { params: *Params::from_name(&set).unwrap(), variant: Variant::Prime };
    let (msg, key, rho) = (os_random::<77>(), SecretKey::generate(scheme), os_random());
    put("msg", &msg);
    put("k", key.secret());
    put("x", &key.public_key().x);
    put("y", &key.public_key().y);
    put("rho", &rho);
    put("sig", &key.sign_with(&msg, &rho));
}
