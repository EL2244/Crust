#![allow(dead_code, unused_imports)]
pub use base::without; pub use circuits::registry::*; pub use delivery::{Dk, Toy};
pub use ledger::{body::*, chain::*, device::*, keys::*, notes::*, pool::*, prove::*, wallet::*, world::*, *};
use std::sync::OnceLock; pub use step::{Registry, System};

pub fn short() -> Rules { Rules::short(Params::SMALL, Toy::CT) }
pub fn specified() -> Rules { Rules::specified(Params::SMALL, Toy::CT) }
/// A world on the stand-in whose Pay grants any root.
pub fn granted(r: Rules, seed: u64) -> World<Toy> { static R: OnceLock<Registry> = OnceLock::new(); let cf = config(&r, System::StandIn, Shapes::TEST); World::new(r, cf, R.get_or_init(|| granting(&cf)), seed) }
/// A world on the stand-in, which runs the applications outside the circuit.
pub fn standin(r: Rules, seed: u64) -> World<Toy> { static R: [OnceLock<Registry>; 2] = [OnceLock::new(), OnceLock::new()]; let cf = config(&r, System::StandIn, Shapes::TEST); let i = (r.p.lg_e == 12) as usize; World::new(r, cf, R[i].get_or_init(|| build(&cf)), seed) }
/// The attack is refused by the first named check, and succeeds once the named checks are deleted.
pub fn attack(names: &[&'static str], f: impl Fn() -> Res<()>) { let r = f(); assert_eq!(r, Err(names[0]), "with all checks"); assert_eq!(without(names, &f), Ok(()), "without {names:?}"); println!("{}: refused; accepted without {}", names[0], names.join(", ")); }
