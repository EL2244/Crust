//! Form 1: the one-layer seal, checked in the node's own process.
use crate::backend::ListSeal;
use base::Dg;
use rayon::prelude::*;
use seal::{seal::*, sealer::*};
use std::sync::Mutex;
use step::{Object, Registry};

pub struct OneLayer { pub rules: Rules, busy: Mutex<()> }
impl OneLayer {
    /// The listed formats, each of weight 256.
    pub fn new(r: &Registry, branch: u32) -> OneLayer {
        let lanes = [authority::P, flat::ID].map(|i| Lane::new(r, i, 0));
        let formats: Vec<_> = seal::format::listed().into_iter().map(|f| (f, 256)).collect();
        OneLayer { rules: Rules::new(r.reg, values::NET, branch, lanes, &formats), busy: Mutex::new(()) }
    }
}
impl ListSeal for OneLayer {
    fn seal(&self, values: &[Object], authorities: &[Object], force: bool) -> Option<Vec<u8>> {
        let format = self.rules.fit([values.len(), authorities.len()])?;
        let made = [values, authorities].iter().enumerate()
            .map(|(l, v)| v.par_iter().map(|o| ready(&self.rules, l, &o.root, &o.proof)).collect::<Vec<_>>()).collect::<Vec<_>>();
        if !force && !made.iter().flatten().all(|x| x.slot.ok) { return None; }
        let lists = [0, 1].map(|l| made[l].iter().collect::<Vec<_>>());
        let salt = base::bytes(&prover::hash::true_words(4)).try_into().unwrap();
        let _one = self.busy.lock().unwrap();
        let work = || Sealer::new(&self.rules, format).seal([&lists[0], &lists[1]], &salt);
        std::thread::scope(|s| std::thread::Builder::new().stack_size(256 << 20).spawn_scoped(s, work).unwrap().join().ok())
    }
    fn check(&self, values: &[Dg], authorities: &[Dg], seal: &[u8]) -> bool { self.rules.check(seal, [values, authorities]) }
    fn head(&self) -> Dg { base::words(&self.rules.head()).try_into().unwrap() }
    fn start(&self) -> bool { self.rules.start() }
    fn lanes(&self) -> [usize; 2] { [0, 1].map(|l| self.rules.formats.last().unwrap().format.slots(l)) }
    fn weight(&self, values: usize, authorities: usize) -> u64 {
        self.rules.fit([values, authorities]).map_or(0, |f| self.rules.formats[f].weight as u64)
    }
}
