//! Prints the sizes that the security bounds and the documents quote for one presignature: the longest
//! stream, the largest check, the stored secret and the shares in the public part.
//!
//! Run it with `cargo run --release -p tf-cli --example counts`. Arguments such as `3-of-5` name other
//! groups than 2-of-3, and arguments such as `EM-128f` select parameter sets.

use faest::{Params, Scheme, SecretKey, Variant};
use tf_cli::Backend;
use tf_core::tally;
use tf_mpc::{Security, clear::Clear};
use tf_net::{Result, memory, meter::Cost};
use tf_threshold::{KeyShare, MemoryStore, NodeCode, Request, RoundPrice, Store, keygen, potluck};

const PRICES: [(&str, RoundPrice); 4] = [
    ("0", RoundPrice::ZERO),
    ("low", RoundPrice::LOW),
    ("high", RoundPrice::HIGH),
    ("2^20", RoundPrice::MAX),
];
const TALLIES: [&str; 5] = ["stream blocks", "check bytes", "check blocks", "check folds", "certify coins"];

fn keys(params: &'static Params, t: usize, n: usize) -> Result<Vec<KeyShare>> {
    keygen::split(&SecretKey::generate(Scheme { params: *params, variant: Variant::Prime }), t, n)
}

/// The tallies, the bytes sent in checks and the rounds of S-boxes, each at the party where it is highest.
fn counts(params: &'static Params, t: usize, n: usize, round_price: RoundPrice) -> Result<Vec<u64>> {
    let keys = keys(params, t, n)?;
    let parties = memory::run(n, |net| -> Result<Vec<u64>> {
        let key = &keys[net.me()];
        let mut abb = Backend::for_committee(n).start(net, Security::Malicious128)?;
        let request = Request { round_price, ..Request::new(key.parties(), key.parties(), 1) };
        potluck::presign(&mut *abb, key, &MemoryStore::new(key), &request)?;
        let costs = abb.net().meter().take();
        let sent = costs.iter().filter(|cost| cost.activity == "check").map(|cost| cost.sent).sum();
        let sboxes = |cost: &&Cost| ["tree", "leaves"].contains(&cost.stage) && cost.activity != "check";
        let rounds = costs.iter().filter(sboxes).map(|cost| u64::from(cost.rounds)).sum();
        drop(abb);
        let largest = tally::take();
        Ok(TALLIES.iter().map(|name| largest.get(name).copied().unwrap_or(0)).chain([sent, rounds]).collect())
    });
    let parties = parties.into_iter().collect::<Result<Vec<_>>>()?;
    Ok((0..parties[0].len()).map(|i| parties.iter().map(|party| party[i]).max().unwrap()).collect())
}

/// The lengths of a signer's secret and of the public part, for three signers.
fn sizes(params: &'static Params, t: usize, node_code: NodeCode) -> Result<[usize; 2]> {
    let keys = keys(params, t, 3)?;
    let mut parties = memory::run(3, |net| {
        let key = &keys[net.me()];
        let (store, request) =
            (MemoryStore::new(key), Request { node_code, ..Request::new(key.parties(), key.parties(), 1) });
        let public = potluck::presign(&mut Clear::new(net, [1; 32]), key, &store, &request)?.remove(0);
        Ok([store.read(public.sid())?.len(), public.to_bytes().len()])
    });
    parties.remove(0)
}

fn main() -> Result<()> {
    let group = |text: &str| text.split_once("-of-").and_then(|(t, n)| t.parse().ok().zip(n.parse().ok()));
    let mut groups: Vec<(usize, usize)> = std::env::args().filter_map(|text| group(&text)).collect();
    let mut sets: Vec<_> = std::env::args().filter_map(|text| Params::from_name(&text)).collect();
    let unknown = groups.len() + sets.len() + 1 != std::env::args().len();
    if unknown || groups.iter().any(|&(t, n)| t == 0 || t > n) {
        eprintln!("usage: counts [T-of-N]... [SET]...");
        std::process::exit(2);
    }
    if groups.is_empty() {
        groups.push((2, 3));
    }
    if sets.is_empty() {
        sets.extend(Params::ALL);
    }

    println!("The longest stream has q blocks. Wires, blocks and folds are those of the largest check, and");
    println!(
        "coins those of the largest certification. Sent covers all checks, rounds the tree and leaves.\n"
    );
    println!(
        "| group | set | price | q | log2 q | log2 q^2/2^129 | wires (B) | blocks | folds | coins | sent (B) | rounds |"
    );
    println!("| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |");
    for &(t, n) in &groups {
        for (&params, (name, price)) in sets.iter().flat_map(|set| PRICES.map(|price| (set, price))) {
            let counts = counts(params, t, n, price)?;
            let (q, log) = (counts[0], (counts[0] as f64).log2());
            let rest: Vec<_> = counts[1..].iter().map(u64::to_string).collect();
            let (set, term, rest) = (params.name(), 2.0 * log - 129.0, rest.join(" | "));
            println!("| {t}-of-{n} | {set} | {name} | {q} | {log:.2} | {term:.1} | {rest} |");
        }
    }

    println!("\n| set | node code | secret (B) | public part, 2-of-3 (B) | masked share (B) |");
    println!("| --- | --- | ---: | ---: | ---: |");
    for (&params, (name, code)) in sets.iter().flat_map(|set| NodeCode::ALL.map(|code| (set, code))) {
        // A threshold of 3 leaves one masked share instead of two.
        let ([secret, public], [_, shorter]) = (sizes(params, 2, code)?, sizes(params, 3, code)?);
        println!("| {} | {name} | {secret} | {public} | {} |", params.name(), public - shorter);
    }
    Ok(())
}
