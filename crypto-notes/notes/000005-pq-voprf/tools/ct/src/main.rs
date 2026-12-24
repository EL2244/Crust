//! cases list | cases run NAME SEED. LEVEL=base or v3 sets the level.
use ctcheck::{Env, cases};
use sylvanite_ct::cpu::{Level, level, limit};

#[global_allocator]
static ALLOCATOR: sylvanite_ct::Wiping<std::alloc::System> = sylvanite_ct::Wiping(std::alloc::System);

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if let Some(l) = std::env::var("LEVEL").ok().and_then(|l| [("base", Level::Base), ("v3", Level::V3)].into_iter().find(|x| x.0 == l)) {
        limit(l.1);
        assert!(level() == l.1, "the processor lacks AVX2");
    }
    let all = cases::all();
    if a[1] == "list" {
        return all.iter().enumerate().for_each(|(i, c)| println!("{i} {} {}", c.name, c.timed));
    }
    let case = all.iter().find(|c| c.name == a[2]).expect("no such case");
    (case.run)(&mut Env::new(case.name, a[3].parse().unwrap(), None))
}
