//! times SIGNER DIR steps | wide N..: the host's times in seconds on one core, for the signer hash, Y or X on the circuits in
//! DIR.
//! A time is the sum over the prover's steps, each with its own final check. The device's work is left out, and the fastest run
//! counts.
use circuits::host::{self, System};
use ledger::fixture::Fixture;
use ledger::stamp::{Host, Prover, Stamp};
use ml_cycle::{ml::*, *};
use prover::node::Object;
use std::sync::Arc;
use std::time::Instant;

fn fastest(v: Vec<f64>) -> f64 {
    v.into_iter().fold(f64::MAX, f64::min)
}
type Times<P> = fn(&mut P) -> &mut Vec<(usize, f64)>;

fn run<P: Prover<Object = Object>>(h: &mut Host<P>, times: Times<P>, check: &dyn Fn(&Stamp<Object>, bool) -> bool, a: &[String]) {
    let net = h.net;
    let lap = |h: &mut Host<P>| times(&mut h.prover).drain(..).map(|x| x.1).sum::<f64>();
    let numbers = || a[1..].iter().map(|x| x.parse::<usize>().unwrap());
    let mut f = Fixture::new(net, numbers().max().unwrap_or(16), 0, 0);
    let (mut rows, mut stamps): ([Vec<f64>; 7], Vec<Stamp<Object>>) = Default::default();
    for p in f.payments(net) {
        let v = f.before(h, &p);
        rows[0].push(lap(h));
        stamps.push(f.after(h, &p, &v));
        rows[1].push(lap(h));
    }
    if a[0] == "wide" {
        for n in numbers() {
            let mut once = |_| {
                let all = h.merge_wide(&f, &f.later, &stamps[..n].iter().collect::<Vec<_>>()).unwrap();
                assert!(check(&h.seal(&all), true));
                lap(h)
            };
            println!("{n} payments to a block proof: {:.2}", fastest((0..3).map(&mut once).collect()));
        }
        return;
    }
    let mut bytes = [0; 2];
    for w in stamps.windows(2) {
        let m = h.merge(&f, &f.anchor, &w[0], &w[1]).unwrap();
        rows[2].push(lap(h));
        let fresh = h.cut(&f, &f.anchor, &m, |_| true).unwrap();
        rows[3].push(lap(h));
        let block = h.seal(&fresh);
        rows[4].push(lap(h));
        for (i, s) in [&m, &block].into_iter().enumerate() {
            let t = Instant::now();
            assert!(check(s, i == 1));
            rows[5 + i].push(t.elapsed().as_secs_f64());
            bytes[i] = s.node.object.bytes().len();
        }
    }
    let names = ["before approval", "after approval", "merge of two", "rerandomize", "seal", "check mergeable", "check block"];
    for (n, r) in names.iter().zip(rows) {
        println!("{n}: {:.4}", fastest(r[1..].to_vec()));
    }
    println!("bytes: mergeable {}, block {}", bytes[0], bytes[1]);
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    prover::keep_memory();
    println!("signer {}", a[1]);
    if a[1] == "hash" {
        let (net, specs) = host::setting(&a[2]);
        let s = System::load(&net, &a[2], specs);
        let check = |x: &Stamp<Object>, block| s.check(&net, &x.bodies, &x.node.anchor, block, &x.node.object.bytes());
        return run(&mut Host::new(&net, host::Timed { system: &s, times: vec![] }), |p| &mut p.times, &check, &a[3..]);
    }
    let ml = Arc::new(Ml::new(if a[1] == "X" { Form::X } else { Form::Y }));
    let net = network(&ml, &a[2]);
    let s = St::load(&ml, &net, &a[2]);
    if a[3] == "steps" {
        let reply = net.stock.as_ref().unwrap().reply(&[1; 4], &[2; 4], &[3; 4], &[4; 4]);
        let once = |_| {
            let t = Instant::now();
            s.prove_ml(&[3; 4], &reply).unwrap();
            t.elapsed().as_secs_f64()
        };
        println!("ml alone: {:.4}", fastest((0..16).map(once).collect()));
    }
    let check = |x: &Stamp<Object>, block| s.host.check(&net, &x.bodies, &x.node.anchor, block, &x.node.object.bytes());
    run(&mut Host::new(&net, Timed { st: &s, times: vec![] }), |p| &mut p.times, &check, &a[3..]);
}
