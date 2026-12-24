//! Rules that the table of circuits must meet (Sections A.1, BA.1 and BA.2).
use circuits::{ml::Class, registry::*}; use facts::Params; use step::{Registry, System};
fn rules(r: &Registry, top: u64) { let all = || r.e.iter().flatten(); let takers = |id| all().filter(move |e| e.slots.iter().any(|s| s.ids.contains(&id))).map(|e| e.id).collect::<Vec<_>>();
    for id in [NULL, ARR, PAY, CELL2, CO, SIGF, REL, TOP] { let e = r.entry(id); assert!(e.shape.zk && e.padded && e.trapdoor); }
    assert!(all().all(|e| e.shape.bits() >= 132.));
    assert!(takers(SEAL).is_empty() && takers(TOP) == [SEAL] && takers(REL) == [WA, DA] && r.entry(SEAL).band == (top, top) && r.entry(TOP).band == (top - 1, top - 1));
    for e in all().filter(|e| e.id >= WR) { assert!(e.slots[0].ids.iter().all(|i| *i == PAY || *i >= WR) && e.band.0 > r.entry(PAY).band.1); } }
#[test] fn tables() { for (p, shapes) in [(Params::SMALL, Shapes::SMALL), (Params::LARGE, Shapes::LARGE)] { let cf = Config { p, shapes, system: System::StandIn, cyclic: false, tower: true };
    let r = build(&cf); assert_eq!(r.e.iter().flatten().count(), 21); rules(&r, 255); for c in [Class::F, Class::S] { rules(&c.registry(&cf, c.shape()), 281); } } }
