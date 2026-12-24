//! The parties generate a key, T of them make a pool with their own coins and sign a message through the coordinator,
//! and the stock verifiers accept the signature. Above 13 parties a dealer makes the key, to save time.
//! Run: cargo run --release -p pingo --example demo [T N ACTIVE] [plain | bound], for ACTIVE signers that draw
//! nonces in a block. The last word names another form than the bound form with late binding.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Source, bound, keys};
use harness::Meter;
use harness::seed::Seeds;
use pingo::bound::Form;
use pingo::engine::Layout;
use pingo::{keygen, params};
use std::sync::Arc;

fn main() {
    let given = std::env::args().skip(1).filter(|a| a != "bound" && a != "plain");
    let given: Vec<usize> = given.map(|a| a.parse().unwrap_or(0)).collect();
    let [t, n, active] = if given.is_empty() { [7, 10, 4] } else { given.try_into().unwrap_or([0; 3]) };
    let Some(row) = params::row(t, n, active) else {
        eprintln!(
            "use: demo [T N ACTIVE] [plain | bound], one of {:?}",
            params::ROWS.map(|r| [r.t, r.n, r.active])
        );
        std::process::exit(2);
    };
    let (mut meter, set): (_, Vec<usize>) = (Meter::new(n), (n - t..n).collect());
    let (layout, seeds) = (Layout { blocks: 12, attempts: 8 }, Seeds::Fresh);
    // A run ends at the key check for about one key in two hundred or fewer. Approvals take the digest of the
    // description, the kid that the group named when it made the key and the set chosen above. They read none of these
    // from a pool or a store. The description of a dealer lists no keys.
    let dealer = keygen::digest(&keygen::describe(&row, &[]).expect("a description"));
    let form = if std::env::args().any(|a| a == "bound") { Form::Bound } else { Form::Late };
    let (sig, block) = if std::env::args().all(|a| a != "plain") {
        let (names, keys) = if n <= 13 {
            let made = (0..4).find_map(|run| keys::describe_bound(&mut meter, &row, form, seeds, run).ok());
            let (description, named, stores) = made.expect("a key");
            let load = |&i: &usize| stores[i].key(&set).expect("a key for the set");
            ((keygen::digest(&description), *named.kid()), set.iter().map(load).collect())
        } else {
            let (named, keys) = common::dealt(&row, &set, seeds);
            ((dealer, named.kid), bound::bind_as(&keys, form))
        };
        let mut run =
            bound::pool(&mut meter, &keys, layout, Source::Engine, seeds, 0, false).expect("a pool");
        run.strict = false;
        run.file(&names, &set);
        (run.sign(&mut meter, b"demo", b"a message").expect("a signature"), run.next)
    } else {
        let (names, keys) = if n <= 13 {
            let made = (0..4).find_map(|run| keys::make(&mut meter, &row, seeds, run).ok()).expect("a key");
            let load = |&i: &usize| Arc::new(made.stores[i].key(&set).expect("a key for the set"));
            ((keygen::digest(&made.description), made.group.kid), set.iter().map(load).collect())
        } else {
            let (named, keys) = common::dealt(&row, &set, seeds);
            ((dealer, named.kid), keys)
        };
        let mut run =
            common::pool(&mut meter, &keys, layout, Source::Engine, seeds, 0, &|_, _| {}).expect("a pool");
        run.strict = false;
        run.file(&names, &set);
        (run.sign(&mut meter, b"demo", b"a message").expect("a signature"), run.next)
    };
    println!(
        "{t} of {n}, {active} active: a signature of {} bytes from block {block}, accepted by the stock verifiers",
        sig.len()
    );
}
