//! Runs on one key and their rows, for the benchmarks of glaze and glaze-engine.
use crate::common::{self, Counts, Maker, Plan};
use glaze::session::{Group, Key, Signer};
use harness::seed::Seeds;
use harness::{Meter, Row, Setting, bench, stock};
use std::sync::Arc;

/// The number that follows name= among the arguments.
pub fn number(name: &str) -> Option<usize> {
    std::env::args().find_map(|a| Some(a.strip_prefix(name)?.strip_prefix('=')?.parse().expect("a number")))
}

/// Where the coins come from.
#[derive(Clone, Copy)]
pub struct Source {
    /// The value of the word coins in a setting.
    pub name: &'static str,
    pub make: Maker,
    /// The most attempts in the pool of a long run, or none for two blocks for each signature that is asked.
    pub attempts: Option<usize>,
    /// The blocks of a pool for a first signature, and the count of such runs after each long run.
    pub first: (usize, usize),
}

/// Coins from a dealer, whose work no row counts.
pub const DEALT: Source = Source { name: "dealt", make: common::prepare, attempts: None, first: (1, 5) };

/// The runs of one setting.
#[derive(Default)]
pub struct Runs {
    long: Vec<Meter>,
    first: Vec<Meter>,
    counts: Vec<Counts>,
    blocks: usize,
    stores: (usize, usize),
    key: Vec<u8>,
}

fn stock() -> usize {
    let stock = number("stock").unwrap_or(4);
    assert!(stock > 0, "one block or more is committed before the message");
    stock
}

/// An entry for one set and row, and the public part: key, t0 and u_0, with the list and the file if there are any.
/// Values of share, rest and u_0 take 8 bytes, as the digest of an entry reads them, and those of t0 take 13 bits.
fn store(g: &Group, k: &Key) -> usize {
    let entry = 8 * 256 * (k.share.len() + k.tested.rest.x.len()) + 4 * 128 + 32 * k.pairs.len() + 64 + 11;
    let t0 = 256 * 13 / 8 * g.row().format.k();
    let centre = g.centre().as_ref().map_or(0, |u| 8 * 256 * u.len());
    let list = k.list.as_ref().map_or(0, |l| 5 + l.rows().len() + 4 * l.sets().len());
    let file = g.name().map_or(0, |_| glaze::centred::FILE_BYTES + size_of::<glaze::centred::Passed>());
    entry + g.public().pk.len() + t0 + centre + list + file
}

impl Runs {
    /// Uses up one pool, and then makes first signatures on small pools.
    pub fn add(&mut self, source: &Source, g: &Arc<Group>, keys: Vec<Key>, signatures: usize, run: u64) {
        let (t, quick) = (g.row().signers, bench::quick());
        let whole = source.attempts.filter(|_| !quick).map_or(2 * signatures, |most| most / g.per_block());
        self.blocks = number("blocks").unwrap_or(whole);
        self.stores = (store(g, &keys[0]), common::pool_bytes(g, self.blocks, stock()));
        self.key = g.public().pk.clone();
        let mut signers: Vec<Signer> = keys.into_iter().map(|k| Signer::new(g.clone(), k)).collect();
        let set: Vec<usize> = (0..t).collect();
        let mut sign = |plan, run| {
            let mut m = Meter::new(t).with_long_steps();
            let counts =
                common::sign_all(&mut m, g, &mut signers, &set, (source.make, plan), Seeds::Run(run));
            (m, counts)
        };
        let (long, counts) = sign(Plan::Whole(self.blocks, stock()), run);
        self.long.push(long);
        self.counts.push(counts);
        for x in 0..number("firsts").unwrap_or(if quick { 1 } else { source.first.1 }) {
            self.first.push(sign(Plan::First(source.first.0), run + ((x as u64 + 1) << 32)).0);
        }
    }

    /// Prints the rows, under a setting that names the stock in blocks and the pool in attempts, and gives it back.
    pub fn report(&self, design: &str, setting: Setting, per_block: usize) -> Setting {
        let setting = setting.with("stock", stock()).with("pool", self.blocks * per_block);
        let first = |r: &&Row| r.what.ends_with("-first");
        let counts: Vec<_> = self.counts.iter().map(|c| (c, c.signed)).collect();
        common::long_rows(design, &setting, &self.long, &counts).iter().for_each(Row::print);
        if !self.first.is_empty() {
            bench::rows(design, &setting, &self.first).iter().filter(first).for_each(Row::print);
        }
        let mean = |what, unit, of: &dyn Fn(&Counts) -> (u64, u64)| {
            let each: Vec<_> = self.counts.iter().map(of).map(|(total, by)| (total as f64, by)).collect();
            Row::mean(design, &setting, what, unit, &each).print();
        };
        mean("attempts", "count", &|c| (c.attempts, c.signed));
        mean("blocks", "count", &|c| (c.blocks, c.signed));
        mean("format-pass", "count", &|c| (c.signed, c.passes));
        mean("rounds-pool", "count", &|c| (c.pool[0], 1));
        mean("bytes-pool", "B", &|c| (c.pool[1], 1));
        mean("in-bytes-pool", "B", &|c| (c.pool[2], 1));
        mean("rounds-commit", "count", &|c| (c.ahead, c.signed));
        Row::exact(design, &setting, "store", self.stores.0, "B").print();
        Row::exact(design, &setting, "store-pool", self.stores.1, "B").print();
        let (message, sig) = &self.counts.last().expect("a run").last;
        Row::exact(design, &setting, "verify-bytes", sig.len(), "B").print();
        Row::time(design, &setting, "verify-time", || stock::ml_dsa(&self.key, b"", message, sig)).print();
        setting
    }
}
