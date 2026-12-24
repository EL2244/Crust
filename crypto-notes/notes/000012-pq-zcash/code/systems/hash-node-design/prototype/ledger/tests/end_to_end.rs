mod common; use common::*;
#[test] fn everything_is_mined_under_the_specified_intervals() { let mut r = specified(); r.filler = true; ledger::scenes::run(&mut standin(r, 2), false, |_, _| ()); }
#[test] fn everything_is_mined_on_the_stand_in() { let mut w = standin(short(), 1); ledger::scenes::run(&mut w, true, |n, w| println!("{n}: height {}, pool {}", w.c.tip(), w.c.pool)); }
