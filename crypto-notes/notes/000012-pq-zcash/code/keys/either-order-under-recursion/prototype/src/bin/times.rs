//! times BASE DIR [RUNS]: the recursive design (circuits in BASE) and the twice-shifted key (in DIR), side by side on one core.
//! A time covers the host's whole call: witnesses, proofs and each step's own check. Signing is left out. Medians, in seconds.
use circuits::host::{setting, Timed};
use ledger::chain::{Block, Chain};
use ledger::{scenario, stamp, Rng};
use std::time::Instant;
use twice::{host::*, registry::*, wallet::*};

fn time<T>(v: &mut Vec<f64>, f: impl FnOnce() -> T) -> T {
    let t = Instant::now();
    let r = f();
    v.push(t.elapsed().as_secs_f64());
    r
}
fn median(v: &[f64]) -> f64 {
    let mut v = v.to_vec();
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}
fn main() {
    let arg: Vec<String> = std::env::args().collect();
    let runs = arg.get(3).map_or(3, |x| x.parse().unwrap_or(0));
    if arg.len() < 3 || !(1..=12).contains(&runs) {
        eprintln!("usage: times BASE DIR [RUNS], with RUNS from 1 to 12");
        std::process::exit(2)
    }
    prover::keep_memory();
    let (net, frames) = setting(&arg[1]);
    let (net, mut rng) = (&net, Rng::seeded(1));
    let (base, ring) = (circuits::host::System::load(net, &arg[1], frames), &Ring::new(net));
    let sys = System::load(&arg[2], net, ring, Setting::DESIGN);
    let (b, h) = (&mut stamp::Host::new(net, Timed { system: &base, times: vec![] }), &mut Host::new(&sys));
    let (mut alice, mut bob, mut c) = (scenario::Wallet::single(net, 1), Wallet::new(net, ring, 1, 1, 1), Chain::genesis(net));
    let mints = (0..128)
        .flat_map(|_| [mint(net, &mut rng, alice.addr.pk, &mut alice.notes), mint(net, &mut rng, bob.addr.pk, &mut bob.notes)])
        .collect();
    c.push(net, &Block { packs: vec![], mints });
    c.push_empty(net, 4);
    let (l, a, tip, to) = (3, c.anchors[3], c.tip(), rng.word());
    let mut t: [[Vec<f64>; 2]; 6] = Default::default();
    let (mut s, mut x) = (vec![], vec![]);
    for _ in 0..64 {
        let plan = alice.plan(net, &mut rng, 2, &[to], 10, 60);
        let (body, ok) = (plan.body(net, a.e, 3), alice.devices[0].approve(net, alice.label, &alice.account, &plan).unwrap());
        s.push(time(&mut t[0][0], || {
            let v = b.prove_value(&plan, &body, &a, &|cm| c.path(net, cm, l), &c.epochs, None).unwrap();
            b.release(&c, &a, &alice.account, &plan, &body, &v, &[ok]).unwrap()
        }));
        let plan = bob.plan(net, ring, &mut rng, 1, to, &[0]);
        let (body, rows) = (plan.body(net, a.e, 3), bob.approve(net, ring, &plan).unwrap());
        let node = time(&mut t[0][1], || {
            let (v, k) = (h.value(&c, l, &plan, &body).unwrap(), h.link(&plan.links(ring)).unwrap());
            h.attach(&c, &a, &bob.account.policy, &plan, &body, &v, &k).unwrap()
        });
        x.push(Tx { body, rows, node });
        let (p, q) = (s.last().unwrap(), x.last().unwrap());
        let (e, f) = (p.node.object.bytes(), q.node.object.bytes());
        assert!(time(&mut t[1][0], || base.check(net, &p.bodies, &a.word, false, &e)));
        assert!(time(&mut t[1][1], || sys.check_tx(Validator::SOUND, &q.body, &q.rows, &a.word, &f)));
    }
    for i in 0..5 * runs {
        time(&mut t[2][0], || b.merge(&c, &tip, &s[i], &s[i + 1]).unwrap());
        time(&mut t[2][1], || h.merge(&c, &tip, None, &[&x[i], &x[i + 1]]).unwrap());
        let p = time(&mut t[3][0], || b.cut(&c, &tip, &s[i], |_| true).map(|y| b.seal(&y)).unwrap());
        let q = time(&mut t[3][1], || h.merge(&c, &tip, None, &[&x[i]]).map(|y| h.seal(&y)).unwrap());
        let (e, f) = (p.node.object.bytes(), q.node.object.bytes());
        assert!(time(&mut t[4][0], || base.check(net, &p.bodies, &tip.word, true, &e)));
        assert!(time(&mut t[4][1], || sys.check(Validator::SOUND, &q.bodies, &tip.word, true, &f)));
    }
    for _ in 0..2 * runs - 1 {
        time(&mut t[5][0], || b.merge_wide(&c, &tip, &s.iter().collect::<Vec<_>>()).map(|y| b.seal(&y)).unwrap());
        time(&mut t[5][1], || h.merge_wide(&c, &tip, &x.iter().collect::<Vec<_>>()).map(|y| h.seal(&y)).unwrap());
    }
    let names = ["wallet's proving", "check a transaction", "merge two", "one into a block", "check a block", "64 into a block"];
    for (n, t) in names.iter().zip(&t) {
        let (p, q) = (median(&t[0]), median(&t[1]));
        println!("{n}: baseline {p:.4}, twice-shifted {q:.4}, ratio {:.2}", q / p);
    }
    for (name, s, times) in [("baseline", &base, &b.prover.times), ("twice-shifted", &sys.base, &h.base.prover.times)] {
        let of = |id| times.iter().filter(|x| x.0 as u64 == id).map(|x| x.1).collect::<Vec<_>>();
        let l: Vec<_> = s
            .proofs
            .frames
            .specs
            .iter()
            .filter(|x| !of(x.id).is_empty())
            .map(|x| format!("{} {:.3}", x.name, median(&of(x.id))))
            .collect();
        println!("proofs, {name}: {}", l.join(", "));
    }
}
