//! attacks ideal DESIGN FORM: every attack intact and with its checks deleted, on relations run directly.
//! attacks forced NAME: every attack against the real provers, which run on whatever witness the attack supplies.
use rayon::prelude::*;
use sc_ledger::{attack, rules::*, setups};
use std::sync::atomic::Ordering;

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let forced = (a[1] == "forced").then(|| setups::real(&a[2], 1));
    let (design, r) = match a[2].as_str() { "standard" => (Design::Standard, 3), "variant" => (Design::FlatHash, 4), _ => (Design::Sealed, 0) };
    let form = match a.get(3).map(|s| s.as_str()) { Some("0") => Form::Bare, Some("1") => Form::OneLayer, _ => Form::Tower };
    if let Some(s) = &forced { s.proofs.force.store(true, Ordering::Relaxed); }
    let setup = || forced.clone().unwrap_or_else(|| setups::ideal(design, form, r));
    let list = attack::list::<kem::Toy>(&setup());
    let pool = rayon::ThreadPoolBuilder::new().num_threads(4).stack_size(64 << 20).build().unwrap();
    let out: Vec<_> = if forced.is_some() { list.iter().map(|x| attack::run(&setup, x, false)).collect() }
        else { pool.install(|| list.par_iter().map(|x| attack::run(&setup, x, true)).collect()) };
    for o in &out {
        let after = match &o.without { Some(Ok(())) => format!("; wins without {}", o.deleted.join(", ")), Some(e) => format!("; STILL {e:?}"), None => "".into() };
        let intact = match &o.intact { Err(e) => { let mut e = e.clone(); e.dedup(); format!("refused at {}", e.join(", ")) }, Ok(()) => "WINS".into() };
        println!("{}: {intact}{after}{}", o.name, if o.partly { "; WINS WITH ONE KEPT" } else { "" });
    }
    let bad = out.iter().filter(|o| !o.ok()).count();
    let idle: Vec<String> = attack::checks().into_iter().filter(|c| out.iter().all(|o| !o.deleted.contains(&c.as_str()))).collect();
    println!("{} attacks, {bad} off; {} named checks in this crate, with no attack here: {}", out.len(), attack::checks().len(), idle.join(" "));
    std::process::exit((bad > 0) as i32);
}
