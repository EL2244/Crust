//! Writes one step of each masked circuit for Lean: the filled table, from the end of the zone, and the children.
//! DIR, which holds no steps yet, gets honest steps. NEW gets the circuits with a planted constant, their registry key,
//! and steps on the branch.
use crate::common::*;
use circuits::host::setting;
use prover::{hash::bytes_of, hash::Dg, matrix::Circuit, registry};

fn write(c: &Chain, dir: &str, td: Option<Dg>) {
    let mut rng = Rng::new(21, 0);
    for id in c.ids(true) {
        let s = *c.of(id, usize::MAX).last().unwrap();
        let branch = td.map(|td| (td, rng.digest()));
        let t = filled(c.shape(id), &c.table(s, &c.sys.relations.filling(&s.wit), &c.draws(id, &mut rng), branch).0);
        let words: Vec<u64> = (256 * 64..256 * 3968).map(|x| if x % 256 < 208 { t.get(x) } else { 0 }).collect();
        std::fs::write(format!("{dir}/table.{id}"), bytes_of(&words)).unwrap();
        for (j, a) in s.children.iter().enumerate() {
            circuits::trial::save(&format!("{dir}/child.{id}.{j}"), a);
        }
    }
}
pub fn main(dir: &str, new: &str) {
    let (td, tau) = crate::branch::plant(dir, new, &mut Rng::new(30, 0));
    let specs = setting(dir).1.specs;
    let files: Vec<_> = specs.iter().map(|s| Circuit::load(&s.shape, &format!("{new}/c.{}", s.id)).unwrap()).collect();
    let lines: Vec<_> = specs
        .iter()
        .zip(&files)
        .map(|(s, circuit)| registry::Line { rank: s.rank, slots: s.slots.len(), iota: s.iota, circuit })
        .collect();
    std::fs::remove_file(format!("{new}/key")).unwrap();
    std::fs::write(format!("{new}/key"), bytes_of(&registry::key(&lines))).unwrap();
    std::fs::write(format!("{new}/tau"), bytes_of(&tau)).unwrap();
    write(&Chain::new(dir, None, 3), dir, None);
    write(&Chain::new(new, Some(tau), 3), new, Some(td));
}
