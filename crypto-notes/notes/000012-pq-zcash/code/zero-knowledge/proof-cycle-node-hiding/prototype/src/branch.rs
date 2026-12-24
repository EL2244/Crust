//! Theorem 12: the circuits laid out again around a planted constant, and the simulator.
use crate::common::*;
use crate::view::{targets, Job};
use circuits::{compile::*, fill::Plan, host::setting, program::*};
use ledger::stamp::{Host, NoLifts};
use ledger::witness::{null, Check};
use ledger::{chain::Anchor, keys::HostKey};
use prover::hash::{compress64, Dg};
use prover::node::Failure;

/// Lays out the circuits of dir again in new, around the constant of a fresh trapdoor.
pub fn plant(dir: &str, new: &str, rng: &mut Rng) -> (Dg, [u64; 8]) {
    let (td, (_, mut f)) = (rng.digest(), setting(dir));
    let k = f.consts.td;
    let tau: [u64; 8] =
        compress64(&td, &[k[0], k[1], k[2], k[3], 255, 0, 0, 0], 0, 33 | 27 << 32).concat().try_into().unwrap();
    f.consts.tau = tau;
    std::fs::create_dir_all(new).unwrap();
    let planted: Vec<u64> = f.specs.iter().filter(|s| s.trap).map(|s| s.id).collect();
    for e in std::fs::read_dir(dir).unwrap().map(|e| e.unwrap()) {
        if !planted.iter().any(|id| e.file_name().to_str() == Some(&format!("c.{id}"))) {
            _ = std::os::unix::fs::symlink(
                e.path().canonicalize().unwrap(),
                format!("{new}/{}", e.file_name().to_str().unwrap()),
            );
        }
    }
    par(&planted, |&id| {
        let read = |x: &str| words(&std::fs::read(format!("{dir}/{x}.{id}")).unwrap());
        let (parts, (mut cx, ports)) = (parse(&read("p")), f.setup(id));
        let zone = cx.one() & !255;
        let mut t = Target::new(&mut cx);
        let c = compile(&mut t, &parts, &ports.columns().iter().map(|c| c - zone).collect::<Vec<_>>());
        assert!(Plan::new(&c, t.copies()).to_words() == read("w"), "the same layout");
        cx.finish(id).1.unwrap().save(&format!("{new}/c.{id}")).unwrap();
    });
    (td, tau)
}
pub fn main(dir: &str, new: &str) {
    let mut rng = Rng::new(30, 0);
    let (td, tau) = plant(dir, new, &mut rng);
    let c = Chain::new(new, Some(tau), 3);
    println!("the chain runs under the planted constant: {} steps", c.steps.len());
    println!("Sim on a random root: passes Check; accepted as the child of an honest step; with a wrong trapdoor");
    let sim = |s: &Step, kids: &[&prover::node::Object], t: (Dg, Dg), rng: &mut Rng| {
        c.frames().step(&c.sys.proofs, s.id, kids, &c.sys.relations.filling(&s.wit), &rng.strings(), Some(t))
    };
    let mut jobs = vec![];
    for id in c.ids(true) {
        let (s, root) = (c.of(id, 1)[0], rng.digest());
        let a = sim(s, &s.kids(), (td, root), &mut rng).unwrap();
        let wrong = sim(s, &s.kids(), (root, root), &mut rng);
        // a step of the chain that has a child of this id, with that child simulated on the same root
        let parent = c.steps.iter().find_map(|p| Some((p, p.children.iter().position(|k| k.id == id)?)));
        let child = parent.map(|(p, i)| {
            let (b, mut kids) = (sim(s, &s.kids(), (td, p.children[i].out), &mut rng).unwrap(), p.kids());
            kids[i] = &b;
            c.sys.step(&kids, &p.wit).is_ok_and(|o| c.sys.proofs.check(&o))
        });
        let refused = wrong == Err(Failure::Circuit);
        println!("{:>5}: {}; {child:?}; refused {refused}", c.name(id), a.out == root && c.sys.proofs.check(&a));
        jobs.push(Job::new(&c, c.table(s, &c.sys.relations.filling(&s.wit), &c.draws(id, &mut rng), Some((td, root)))));
    }
    // bases from public data alone: idle signature checks under a fixed key, and the first anchor
    let (net, zero) = (setting(new).0, [0; 4]);
    let (mut h, key, a) = (
        Host::new(&net, Recorder(&c.sys, vec![], Rng::new(31, 0))),
        HostKey::new(&net, &zero),
        Anchor::new(&net, 0, zero, zero, zero),
    );
    let approval = key.sign(zero);
    let idle = || Check { active: false, policy: &key.account.policy, approval: &approval };
    let (wit, count) = null(&net, zero, &key.account.policy, [idle(), idle()], true);
    let n = h.step(&[], &wit, count.word(&net), zero);
    let n = h.pass(&NoLifts, &a, &n, n.y).unwrap();
    h.mv(&NoLifts, &a, &n, [&[], &[], &[n.y]], &[n.y]).unwrap();
    h.mg(&NoLifts, &a, &n, &n).unwrap();
    for s in &h.prover.1 {
        let root = rng.digest();
        let passes = sim(s, &s.kids(), (td, root), &mut rng).is_ok_and(|a| a.out == root && c.sys.proofs.check(&a));
        println!("Sim on the public base of {} passes Check: {passes}", c.name(s.id));
    }
    println!("steering the view of tables that take the branch");
    targets(&c, &jobs, 5);
}
