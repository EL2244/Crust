//! mine SYSTEM RULES [big]: mines every kind of payment, the last two on the registry with ML-DSA-87 in class F. SYSTEM is standin, test (small insecure shapes) or real; RULES is short or specified.
use circuits::{ml::{Class, SHIFT}, registry::*}; use delivery::{Dk, L34}; use ledger::{chain::Rules, world::*, Params}; use step::System;
fn usage() -> ! { eprintln!("usage: mine standin|test|real short|specified [big]"); std::process::exit(2) }
fn main() { let a: Vec<String> = std::env::args().collect();
    if a.len() < 3 || !["standin", "test", "real"].contains(&&a[1][..]) || !["short", "specified"].contains(&&a[2][..]) { usage() }
    let r = if a[2] == "short" { Rules::short(Params::SMALL, L34::CT) } else { Rules { filler: true, ..Rules::specified(Params::SMALL, L34::CT) } };
    let cf = config(&r, if a[1] == "standin" { System::StandIn } else { System::Real }, if a[1] == "real" { Shapes::SMALL } else { Shapes::TEST });
    let report = |n: &str, w: &World<L34>| { let b = w.c.blocks.iter().rev().find(|b| !b.stamps.is_empty()).unwrap();
        println!("{n}: height {}, {} cells, wallet steps {}, stamps {:?} B, balanced", b.header.height, b.txs.iter().map(|t| t.cells()).sum::<usize>(), w.pv.steps().len(), b.stamps.iter().map(|s| s.object.len()).collect::<Vec<_>>()) };
    ledger::scenes::run(&mut World::new(r.clone(), cf, Box::leak(Box::new(build(&cf))), 1), a.len() > 3, report);
    if a[1] != "test" { ledger::scenes::mldsa(&mut World::new(Rules { shift: SHIFT, ..r }, cf, Box::leak(Box::new(Class::F.registry(&cf, Class::F.shape()))), 2), report); } }
