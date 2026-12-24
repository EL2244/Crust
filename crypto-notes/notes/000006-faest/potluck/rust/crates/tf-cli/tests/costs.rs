//! The counts in the paper's appendix on the MPC, for one presignature among three parties, and the checks of a batch.
//! With `--nocapture` the tests print them. Folds and lengths of streams are only checked here;
//! `examples/counts.rs` prints them.

use faest::{EM_128F, Params, Scheme, SecretKey, Variant};
use tf_core::{BitMatrix, tally};
use tf_mpc::sboxes::{self, Direct, Sboxes};
use tf_mpc::{Abb, Field, Input, Product, Result, Security, Shared};
use tf_net::{Net, memory};
use tf_rep3::Rep3;
use tf_threshold::{MemoryStore, PartySet, Request, RoundPrice, keygen, potluck};

/// The paper's settings.
const SETTINGS: [(&str, RoundPrice); 3] =
    [("least traffic", RoundPrice::ZERO), ("default", RoundPrice::LOW), ("fewer rounds", RoundPrice::HIGH)];

#[derive(Default)]
struct Counts {
    sboxes: usize,
    sbox_layers: usize,
    ands: usize,
    large_products: usize,
    /// Calls that evaluate products, each weighted by its rounds.
    product_rounds: usize,
    /// The rounds and bytes of each check of products.
    checks: Vec<(u32, u64)>,
    stream_blocks: u64,
}

/// A three-party box that counts what it is asked for.
struct Counter(Rep3, Counts);

impl Counter {
    fn count<T>(&mut self, rounds: usize, call: impl FnOnce(&mut Rep3) -> Result<T>) -> Result<T> {
        self.0.net().meter().take();
        let output = call(&mut self.0);
        let costs = self.0.net().meter().take();
        // A check without products takes one round.
        let checks = costs.iter().filter(|cost| cost.activity == "check" && cost.rounds > 2);
        self.1.checks.extend(checks.map(|cost| (cost.rounds, cost.sent)));
        self.1.product_rounds += rounds;
        output
    }
}

impl Abb for Counter {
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
        self.0.random(rows, lanes)
    }
    fn input(&mut self, inputs: &[Input]) -> Result<Vec<Shared>> {
        self.0.input(inputs)
    }
    fn mul(&mut self, products: &[Product]) -> Result<Vec<Shared>> {
        let bits = products.iter().filter(|product| product.field == Field::Gf2);
        self.1.ands += bits.map(|product| product.vector.rows() * product.vector.lanes()).sum::<usize>();
        self.count(1, |abb| abb.mul(products))
    }
    fn mul_masked(&mut self, product: Product, mask: &Shared) -> Result<BitMatrix> {
        self.count(1, |abb| abb.mul_masked(product, mask))
    }
    fn gf256_inverse(&mut self, bytes: &Shared) -> Result<Shared> {
        self.1.sboxes += bytes.lanes();
        self.1.sbox_layers += 1;
        self.count(4, |abb| abb.gf256_inverse(bytes))
    }
    fn chi(&mut self, rows: &Shared) -> Result<Shared> {
        self.1.ands += 5 * rows.lanes();
        self.count(1, |abb| abb.chi(rows))
    }
    fn gf128_mul(&mut self, x: &Shared, y: &Shared) -> Result<Shared> {
        self.1.large_products += x.rows();
        self.count(1, |abb| abb.gf128_mul(x, y))
    }
    fn open(&mut self, values: &[&Shared]) -> Result<Vec<BitMatrix>> {
        self.count(0, |abb| abb.open(values))
    }
    fn open_to(&mut self, receiver: usize, value: &Shared) -> Result<Option<BitMatrix>> {
        self.count(0, |abb| abb.open_to(receiver, value))
    }
}

fn presign(params: &'static Params, round_price: RoundPrice) -> Counts {
    presign_batch(params, round_price, 1)
}

fn presign_batch(params: &'static Params, round_price: RoundPrice, batch: usize) -> Counts {
    let secret = SecretKey::generate(Scheme { params: *params, variant: Variant::Prime });
    let (keys, all) = (keygen::split(&secret, 2, 3).unwrap(), PartySet::all(3));
    let request = Request { round_price, ..Request::new(all, all, batch) };
    let run = |net: Net| {
        let key = &keys[net.me()];
        let mut abb = Counter(Rep3::new(net, Security::Malicious128).unwrap(), Counts::default());
        potluck::presign(&mut abb, key, &MemoryStore::new(key), &request).unwrap();
        // A stream records its length when it is dropped.
        drop(abb.0);
        Counts { stream_blocks: tally::take()["stream blocks"], ..abb.1 }
    };
    memory::run(3, run).remove(0)
}

/// The table of non-linear work. The numbers of S-boxes are those of most IVs: each carry in a counter or a tweak
/// adds about a quarter of a percent.
#[test]
fn non_linear_work() {
    let expected =
        [(3.38e6, 130, "5.2e3"), (5.01e6, 140, "5.3e3"), (3.31e7, 160, "5.2e3"), (4.92e7, 170, "5.3e3")];
    for (params, expected) in Params::ALL.into_iter().zip(expected) {
        let Counts { sboxes, sbox_layers, ands, large_products, .. } = presign(params, RoundPrice::ZERO);
        println!(
            "{}: {} leaves, {sboxes} S-boxes in {sbox_layers} layers, {ands} ANDs, {large_products} products in K",
            params.name(),
            params.leaves()
        );
        assert!((0.995..1.03).contains(&(sboxes as f64 / expected.0)));
        let [ands, large_products] = [ands, large_products].map(|count| format!("{:.1e}", count as f64));
        assert_eq!((sbox_layers, &large_products[..]), (expected.1, expected.2));
        assert_eq!(ands, "2.2e7");
    }
}

#[test]
fn rounds_checks_and_streams() {
    for params in Params::ALL {
        for (setting, price) in SETTINGS {
            let Counts { product_rounds, checks, stream_blocks, .. } = presign(params, price);
            println!(
                "{}, {setting}: {product_rounds} rounds of products, checks of (rounds, bytes) {checks:?}",
                params.name()
            );
            // A check with f folds takes 4 + 2f rounds, and f is 3 or 4.
            assert!(checks.iter().all(|(rounds, _)| [10, 12].contains(rounds)));
            assert!(*params != EM_128F || stream_blocks < 1 << 21);
        }
    }
    let [plain, masked] = [RoundPrice::ZERO, RoundPrice::HIGH].map(|price| presign(&EM_128F, price));
    assert_eq!([plain.product_rounds, masked.product_rounds], [550, 121]);
    assert!(matches!(plain.checks[..], [(10, 45_000..46_000)]));
    // Sixteen presignatures leave more than 256 MiB of wires, so one check runs early.
    let checks = [8, 16].map(|batch| presign_batch(&EM_128F, RoundPrice::LOW, batch).checks.len());
    assert_eq!(checks, [1, 2]);
}

#[test]
fn bits_sent_per_sbox() {
    const LANES: usize = 1 << 14;
    // Two layers, evaluated directly, with masks, or as a pair.
    let bits = |widest_pair: Option<usize>| {
        let run = |net: Net| {
            let mut abb = Rep3::new(net, Security::SemiHonest).unwrap();
            let mut bytes = abb.random(8, LANES).unwrap();
            let layers = |sboxes: &mut dyn Sboxes, bytes: &mut Shared| {
                *bytes = sboxes.invert_before(bytes, &Shared::clone)?;
                *bytes = sboxes.invert(bytes)?;
                Ok(())
            };
            abb.net().meter().take();
            match widest_pair {
                None => layers(&mut Direct(&mut abb), &mut bytes),
                Some(widest) => sboxes::masked(&mut abb, widest, &mut bytes, layers),
            }
            .unwrap();
            abb.net().meter().take().iter().map(|cost| cost.sent).sum::<u64>() * 8 / LANES as u64
        };
        memory::run(3, run).remove(0)
    };
    let [direct, masked, pair] = [None, Some(0), Some(LANES)].map(bits);
    println!("bits per S-box: {} direct, {} masked, {pair} for a pair", direct / 2, masked / 2);
    assert_eq!([direct, masked, pair], [2 * 18, 2 * 38, 1518]);
}
