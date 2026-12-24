//! The part of scripts/taint.sh that calls the libraries directly, with all parties in one process. Messages
//! keep their marks here, and the public outputs of the MPC lose them. One part holds the planted leaks.

mod marks;
#[cfg(taint)]
mod sites;

use faest::{Scheme, SecretKey, Variant, params};
use marks::{declassify, is_tainted};
use std::hint::black_box;
use tf_cli::Backend;
use tf_core::mlkem::Matrix;
use tf_core::prg::os_random;
use tf_core::{BitMatrix, Prg};
use tf_mpc::{Abb, Input, Product, Security, Shared};
use tf_net::{Net, Result, memory};
use tf_threshold::potluck::{self, Order};
use tf_threshold::reshare::{self, Terms};
use tf_threshold::{KeyShare, MemoryStore, NodeCode, PartySet, Request, RoundPrice, keygen, v3};

#[global_allocator]
static ALLOCATOR: tf_core::alloc::WipingAllocator = tf_core::alloc::WipingAllocator;

/// A box whose public outputs are untainted. Everything else stays secret, messages included.
struct Declassifying(Box<dyn Abb>);

/// Guards against the tool losing track, which would hide everything downstream.
fn assert_tracked(share: &Shared) {
    assert!(share.planes().iter().all(|plane| is_tainted(plane.words())), "taint was lost");
}

impl Abb for Declassifying {
    fn net(&mut self) -> &mut Net {
        self.0.net()
    }
    fn corruptions(&self) -> usize {
        self.0.corruptions()
    }
    fn one(&self) -> &[bool] {
        self.0.one()
    }
    fn random(&mut self, rows: usize, lanes: usize) -> Result<Shared> {
        self.0.random(rows, lanes).inspect(assert_tracked)
    }
    fn input(&mut self, inputs: &[Input]) -> Result<Vec<Shared>> {
        self.0.input(inputs)
    }
    fn mul(&mut self, products: &[Product]) -> Result<Vec<Shared>> {
        self.0.mul(products).inspect(|shares| shares.iter().for_each(assert_tracked))
    }
    /// The result stays tainted: it is unverified, so nothing may branch on it.
    fn mul_masked(&mut self, product: Product, mask: &Shared) -> Result<BitMatrix> {
        self.0.mul_masked(product, mask)
    }
    fn gf256_inverse(&mut self, bytes: &Shared) -> Result<Shared> {
        self.0.gf256_inverse(bytes).inspect(assert_tracked)
    }
    fn chi(&mut self, rows: &Shared) -> Result<Shared> {
        self.0.chi(rows).inspect(assert_tracked)
    }
    fn gf128_mul(&mut self, x: &Shared, y: &Shared) -> Result<Shared> {
        self.0.gf128_mul(x, y).inspect(assert_tracked)
    }
    fn open(&mut self, values: &[&Shared]) -> Result<Vec<BitMatrix>> {
        self.0.open(values).inspect(|values| values.iter().for_each(|value| declassify(value.words())))
    }
    fn open_to(&mut self, receiver: usize, value: &Shared) -> Result<Option<BitMatrix>> {
        self.0.open_to(receiver, value)
    }
}

fn start(backend: &str, net: Net, security: Security) -> Result<Declassifying> {
    backend.parse::<Backend>().unwrap().start(net, security).map(Declassifying)
}

/// Key generation and import, and then signatures: for v3 one, and otherwise one by `t` signers among
/// themselves and one by all signers through a coordinator.
fn threshold(scheme: Scheme, backend: &str, parties: usize, security: Security) -> Vec<KeyShare> {
    let secret = SecretKey::generate(scheme);
    declassify(std::slice::from_ref(secret.public_key()));
    let (everyone, message) = (PartySet::all(parties), b"message");
    let party = |net| -> Result<_> {
        let abb = &mut start(backend, net, security)?;
        let threshold = abb.corruptions() + 1;
        let key = keygen::generate(abb, scheme, threshold)?;
        keygen::confirm(abb.net(), &key)?;
        let store = MemoryStore::new(&key);
        let mut request = Request::new(everyone, everyone, 2);
        // At this price the inner tree uses the circuit with fewer rounds and the leaves do not, so both circuits run.
        request.round_price = RoundPrice::LOW;
        request.node_code = if parties == 5 { NodeCode::Sketch } else { NodeCode::Table };
        let presignatures = match scheme.variant {
            Variant::Prime => potluck::presign(abb, &key, &store, &request)?,
            // The higher price also uses the circuit with fewer rounds for the gates' Keccak.
            Variant::V3 => v3::sign(abb, &key, everyone, RoundPrice::HIGH, message).map(|_| Vec::new())?,
        };
        let own = (abb.net().me() == 0).then_some(&secret);
        keygen::import(abb, threshold, secret.public_key(), 0, own)?;
        Ok((key, store, presignatures))
    };
    let outputs = memory::run(parties, |net| party(net).unwrap());
    if let (key, _, [first, second]) = (&outputs[0].0, (), &outputs[0].2[..]) {
        let quorum = PartySet::all(key.threshold());
        memory::run(quorum.len(), |mut net| {
            let (key, store, _) = &outputs[net.me()];
            let order = Order { sid: first.sid(), quorum, message };
            potluck::sign(&mut net, quorum, key, store, first, &order).unwrap();
        });
        let order = Order { sid: second.sid(), quorum: everyone, message };
        let shares = outputs.iter().map(|(key, store, _)| potluck::round1(key, store, &order).unwrap());
        let tickets = second.tickets(key.public_key(), message, &shares.collect::<Vec<_>>()).unwrap();
        let answer = |(key, store, _): &(_, MemoryStore, _), ticket| {
            potluck::round2(key, store, order.sid, message, ticket)
        };
        assert!(answer(&outputs[0], &tickets[1]).is_err());
        let shares = outputs.iter().zip(&tickets).map(|(party, ticket)| answer(party, ticket).unwrap());
        second.combine(key.public_key(), message, &tickets[0], &shares.collect::<Vec<_>>()).unwrap();
    }
    outputs.into_iter().map(|(key, ..)| key).collect()
}

/// Moves a key from `old` to `holders` parties, who come first.
fn reshare(old: &[KeyShare], backend: &str, holders: usize) {
    let terms = Terms { public_key: *old[0].public_key(), access: holders.div_ceil(2).into(), holders };
    let parties = old.len().max(holders);
    let parts = memory::run(parties, |mut net| {
        let old = old.get(net.me());
        std::sync::Mutex::new(reshare::hand_over(&mut net, &terms, old).unwrap())
    });
    let new = memory::run(holders, |net| {
        let part = parts[net.me()].lock().unwrap().take().unwrap();
        part.finish(&mut start(backend, net, Security::Malicious128).unwrap()).unwrap()
    });
    memory::run(parties, |mut net| {
        let new = new.get(net.me());
        black_box(reshare::confirm(&mut net, &terms.public_key, holders, new).unwrap().replaces(&old[0]));
    });
}

/// The handshake passes on only ciphertexts with a valid tag, so an altered one is tried here.
fn decapsulate() {
    let matrix = Matrix::expand([1; 32]);
    let key = matrix.key_pair(&os_random(), os_random());
    let (_, mut ciphertext) = matrix.encapsulate(&key.public, &os_random());
    declassify(&ciphertext);
    black_box(matrix.decapsulate(&key, &ciphertext));
    ciphertext[0] ^= 1;
    black_box(matrix.decapsulate(&key, &ciphertext));
}

/// The leaks that report.py must find, at the end of a typical data path.
fn planted() {
    let mut prg = Prg::from_os();
    let product = BitMatrix::from_elements(&[prg.gf128() * prg.gf128(); 128]).transpose();
    let secret: [u8; 64] = tf_core::shake::tagged_hash("", &[&product.to_bytes()]).bytes();
    planted_lookup(secret[0]);
    planted_branch(secret[0]);
    planted_comparison(&secret);
    planted_top_of_mask(secret[3]);
    planted_top_of_product(secret[4]);
    black_box(planted_selection(black_box(&secret), black_box(&[1; 64])));
    black_box(planted_division(black_box(secret[2].into())));
    std::fs::write("planted", secret).unwrap();
    planted_after_a_file(std::fs::read("planted").unwrap()[1]);
    declassify(&secret);
    not_after_declassifying(black_box(&secret)[0]);
}

#[inline(never)]
fn planted_lookup(byte: u8) {
    black_box(black_box(&[0u8; 256])[usize::from(byte)]);
}

#[inline(never)]
fn planted_branch(byte: u8) {
    if byte & 1 == 0 {
        black_box(0);
    }
}

#[inline(never)]
fn planted_comparison(bytes: &[u8; 64]) {
    black_box(black_box(&bytes[..]) == black_box(&[0; 64][..]));
}

#[inline(never)]
fn planted_top_of_mask(byte: u8) {
    if black_box(tf_core::ct::mask(byte & 1 == 1) >> 63) == 1 {
        black_box(3);
    }
}

/// MemorySanitizer does not carry marks upwards through a product.
#[inline(never)]
fn planted_top_of_product(byte: u8) {
    if black_box(black_box(u64::from(byte)).wrapping_mul(black_box(0x9e37_79b9_7f4a_7c15)) >> 63) == 1 {
        black_box(4);
    }
}

/// LLVM's optimiser makes this a selection, which its code generator turns into a branch.
#[inline(never)]
fn planted_selection(bytes: &[u8; 64], table: &[u64; 64]) -> u64 {
    bytes.iter().zip(table).fold(1, |state, (&byte, &entry)| {
        let product = state.wrapping_mul(state);
        if byte & 1 == 0 { product } else { entry }
    })
}

/// Only a patched Valgrind sees this.
#[inline(never)]
fn planted_division(dividend: u64) -> u64 {
    (dividend as u32 / black_box(3)).into()
}

#[inline(never)]
fn planted_after_a_file(byte: u8) {
    if byte & 1 == 0 {
        black_box(1);
    }
}

#[inline(never)]
fn not_after_declassifying(byte: u8) {
    if byte & 1 == 0 {
        black_box(2);
    }
}

/// The argument selects a part, so that the parts can run side by side.
fn main() {
    let em_128f = Scheme { params: params::EM_128F, variant: Variant::Prime };
    let v3 = Scheme { params: params::FAEST_128F, variant: Variant::V3 };
    match std::env::args().nth(1).unwrap().as_str() {
        "planted" => planted(),
        "decapsulate" => decapsulate(),
        "rep3" => reshare(&threshold(em_128f, "rep3", 3, Security::Malicious128), "shamir:dealt", 5),
        "shamir" => reshare(&threshold(em_128f, "shamir", 5, Security::Malicious128), "rep3", 3),
        "v3" => drop(threshold(v3, "rep3", 3, Security::Malicious128)),
        "rep3-semi-honest" => drop(threshold(em_128f, "rep3", 3, Security::SemiHonest)),
        "shamir-semi-honest" => drop(threshold(em_128f, "shamir", 5, Security::SemiHonest)),
        _ => panic!("no such part"),
    }
}
