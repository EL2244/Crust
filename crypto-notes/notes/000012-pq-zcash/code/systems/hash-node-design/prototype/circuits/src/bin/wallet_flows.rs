//! wallet_flows [standin | test | real] [full]: proofs, joins, greatest private rank and time of each workflow, as key, tab, number.
use circuits::{registry::*, wallet::{flows::*, kit::*}}; use step::System;
fn usage() -> ! { eprintln!("usage: wallet_flows [standin | test | real] [full]"); std::process::exit(2) }
fn main() { let a: Vec<String> = std::env::args().collect(); let mode = a.get(1).map_or("standin", |s| s); if !["standin", "test", "real"].contains(&mode) { usage() }
    let cf = Config { p: facts::Params::SMALL, shapes: if mode == "real" { Shapes::SMALL } else { Shapes::TEST }, system: if mode == "standin" { System::StandIn } else { System::Real }, cyclic: false, tower: false };
    let r = registry(&cf); let pv = Prover::new(&r, &cf, Default::default());
    workflows(&pv, a.len() > 2, |name, s| { println!("{name}.proofs\t{}\n{name}.joins\t{}\n{name}.rank_below_last\t{}", s.len(), s.iter().filter(|x| x.0 == J).count(), s[..s.len() - 1].iter().map(|x| x.1).max().unwrap_or(0));
        if mode == "real" { println!("{name}.ms\t{:.0}", s.iter().map(|x| x.2).sum::<f64>()); } }); }
