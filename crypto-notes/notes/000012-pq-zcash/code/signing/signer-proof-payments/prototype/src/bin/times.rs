//! times BASE DIR steps | make N OUT | blocks OUT N..: the times of Section 6, on one core, beside the baseline's.
//! BASE holds the baseline's circuits and DIR ours. Times include the assembly of witnesses, and leave out the devices.
//! make proves N payments in each design on eight threads, and keeps their objects in OUT for blocks.
use circuits::host::{setting, System};
use circuits::program::words;
use ledger::chain::Chain;
use ledger::fixture::{Fixture, Payment as Signed};
use ledger::stamp::{self, Node, Stamp};
use ledger::witness::Book;
use ledger::Rng;
use prover::hash::bytes_of;
use prover::node::Object;
use signer_proof::{host::*, merge::Merged, registry::system, statement::*, validator::*, world::*, Setting};
use std::{rc::Rc, time::Instant};

fn timed<T>(f: impl FnOnce() -> T) -> (T, f64) {
    let t = Instant::now();
    (f(), t.elapsed().as_secs_f64())
}

fn line(name: &str, mut v: Vec<f64>, unit: f64, per: &str) {
    v.sort_by(f64::total_cmp);
    println!(
        "{name}: median {:.3}, from {:.3} to {:.3} {per} ({} runs)",
        unit * v[v.len() / 2],
        unit * v[0],
        unit * v[v.len() - 1],
        v.len()
    );
}

fn baseline(dir: &str) -> System {
    let (net, frames) = setting(dir);
    System::load(&net, dir, frames)
}

/// n plans of a single device, each with its reply
fn plans(s: &Setting, n: usize) -> (Chain, Vec<(File, Vec<(usize, KeyProof)>)>) {
    let (rng, mut w) = (&mut Rng::seeded(2), Wallet::single(s, 1, Kind::Single { wary: false }));
    let chain = genesis(s, rng, &mut [&mut w], n);
    let mut one = |_| {
        let mut file = w.plan(s, rng, w.addr.pk, 2, 60);
        let reply = w.approve(s, rng, &mut file, 0);
        (file, vec![reply])
    };
    (chain, (0..n).map(&mut one).collect())
}

fn steps(s: &Setting, base: &str, dir: &str) {
    let (mut b, n) = (baseline(base), 12);
    let (h, mut f) = (&mut stamp::Host::new(&s.net, Real(&mut b)), Fixture::new(&s.net, n, 0, 0));
    let (mut t, mut stamps): ([Vec<f64>; 4], Vec<Stamp<Object>>) = Default::default();
    for p in f.payments(&s.net) {
        let (v, before) = timed(|| f.before(h, &p));
        let (x, after) = timed(|| f.after(h, &p, &v));
        let e = x.node.object.bytes();
        t[0].push(before);
        t[1].push(after);
        t[2].push(timed(|| assert!(h.prover.0.check(&s.net, &x.bodies, &x.node.anchor, false, &e))).1);
        stamps.push(x);
    }
    t[3] = stamps.windows(2).map(|w| timed(|| h.merge(&f, &f.anchor, &w[0], &w[1]).unwrap()).1).collect();
    for (name, v) in ["before approval", "after approval", "admission", "merge of two"].iter().zip(t) {
        line(&format!("baseline, {name}"), v[1..].to_vec(), 1., "s");
    }

    let mut ours = system(s, dir);
    let (h, (chain, mut plans)) = (&mut Host::new(s, Real(&mut ours)), plans(s, n));
    let (mut t, mut pool): ([Vec<f64>; 12], Vec<Version<Object>>) = Default::default();
    for (file, reply) in &mut plans {
        let ((body, a, st), value) = timed(|| h.value(&chain, file, 2, 3).unwrap());
        let (link, early) = timed(|| h.finish(file, &body, &a, st, &[]).unwrap());
        let (v, release) = timed(|| h.release(file, &body, &link, &borrowed(reply)).unwrap());
        let e = riding_evidence(&h.steps.prover, &v);
        t[0].push(value + early);
        t[1].push(release);
        t[2].push(timed(|| assert!(admit(s, &h.steps.prover, &body, &a.word, &e))).1);
        pool.push(v);
    }
    let (rng, mut w) = (&mut Rng::seeded(3), Wallet::shared(s, 1, 4, 5));
    let other = genesis(s, rng, &mut [&mut w], n);
    for _ in 0..n {
        let mut file = w.plan(s, rng, w.addr.pk, 2, 60);
        let replies: Vec<_> = (0..4).map(|i| w.approve(s, rng, &mut file, i)).collect();
        let ((body, a, st), value) = timed(|| h.value(&other, &file, 2, 3).unwrap());
        t[3].push(value);
        t[4].push(timed(|| h.finish(&file, &body, &a, st, &borrowed(&replies)).unwrap()).1);
        t[5].push(timed(|| file.dummy(s, h.code, &borrowed(&replies)).unwrap()).1);
    }
    let (a, mut lists): (_, Vec<Merged<Object>>) = (chain.anchors[2], vec![]);
    for p in pool.chunks(2) {
        let (m, both) = timed(|| h.gather(&chain, &a, &[&p[0], &p[1]]).unwrap());
        t[6].push(both);
        lists.push(m);
    }
    for (i, w) in lists.windows(2).enumerate() {
        let (m, both) = timed(|| h.merge(&chain, &a, &w[0], &w[1]).unwrap());
        let (bodies, e) = (m.payments.iter().map(|p| p.body.clone()).collect::<Vec<_>>(), merged_evidence(&h.steps.prover, &m));
        t[7].push(both);
        t[8].push(timed(|| h.add(&chain, &a, &w[1], &pool[2 * i]).unwrap()).1);
        t[9].push(timed(|| assert!(accept(s, &h.steps.prover, &bodies, &a.word, false, &e))).1);
        t[10].push(timed(|| h.merger(&pool[..10].iter().map(|v| &v.rider).collect::<Vec<_>>()).unwrap()).1);
        t[11].push(timed(|| h.merge(&chain, &a, &m, &w[0]).unwrap()).1);
    }
    let names = [
        "single device, before approval",
        "single device, test of the reply",
        "admission of a riding payment",
        "other accounts, before approval",
        "other accounts, link with four key proofs",
        "other accounts, dummy",
        "merge of two riding payments",
        "merge of two lists",
        "merge of a list and a riding payment",
        "admission of a list",
        "merger on ten key proofs",
        "merge of two lists that overlap",
    ];
    for (name, v) in names.iter().zip(t) {
        line(name, v[1..].to_vec(), 1., "s");
    }
    let v = &pool[0];
    println!("bytes: object {}, blinded key and key proof {}", v.node.object.bytes().len(), v.extra().len());
}

const THREADS: usize = 8;
/// Blocks of this many payments or more go through the wide circuits, in both designs.
const WIDE: usize = 6;

fn make(base: &str, dir: &str, n: usize, out: &str) {
    let part = |i: usize| {
        let s = &Setting::test();
        let put = |name: &str, j: usize, o: &Object| {
            std::fs::write(format!("{out}/{name}.{j}"), bytes_of(&[&o.out[..], &o.acc, &o.proof].concat())).unwrap()
        };
        let mut b = baseline(base);
        let (h, mut f) = (&mut stamp::Host::new(&s.net, Real(&mut b)), Fixture::new(&s.net, n, 0, 0));
        for (j, p) in f.payments(&s.net).iter().enumerate().skip(i).step_by(THREADS) {
            let v = f.before(h, p);
            put("baseline", j, &f.after(h, p, &v).node.object);
        }
        let mut ours = system(s, dir);
        let (h, (chain, mut plans)) = (&mut Host::new(s, Real(&mut ours)), plans(s, n));
        for (j, (file, reply)) in plans.iter_mut().enumerate().skip(i).step_by(THREADS) {
            put("ours", j, &h.pay(&chain, file, 2, 3, reply).unwrap().node.object);
        }
    };
    std::thread::scope(|t| (0..THREADS).for_each(|i| _ = t.spawn(move || part(i))));
}

fn blocks(s: &Setting, base: &str, dir: &str, out: &str, sizes: &[usize]) {
    let made = std::fs::read_dir(out).unwrap().count() / 2;
    let get = |name: &str, j: usize| {
        let w = words(&std::fs::read(format!("{out}/{name}.{j}")).unwrap());
        Rc::new(Object { id: 11, rank: 2, out: w[..4].try_into().unwrap(), acc: w[4..169].to_vec(), proof: w[169..].to_vec() })
    };
    let runs = |n: usize| if n > 100 { 1 } else { 3 };
    let mut b = baseline(base);
    let (h, mut f) = (&mut stamp::Host::new(&s.net, Real(&mut b)), Fixture::new(&s.net, made, 0, 0));
    let signed = f.payments(&s.net);
    let stamp = |(j, p): (usize, Signed)| {
        let y = Book::default().join(&s.net, &p.body.words(&s.net));
        Stamp { bodies: vec![p.body], node: Node { id: 11, y, anchor: f.anchor.word, object: get("baseline", j) } }
    };
    let stamps: Vec<_> = signed.into_iter().enumerate().map(stamp).collect();
    for &n in sizes {
        let v: Vec<_> = stamps[..n].iter().collect();
        let mut run = |_| {
            h.steps.clear();
            let (block, t) = timed(|| {
                let all = match n {
                    1 => h.cut(&f, &f.later, v[0], |_| true),
                    2..WIDE => h.gather(&f, &f.later, &v),
                    _ => h.merge_wide(&f, &f.later, &v),
                };
                h.seal(&all.unwrap())
            });
            assert!(h.prover.0.check(&s.net, &block.bodies, &f.later.word, true, &block.node.object.bytes()));
            t
        };
        let t = (0..runs(n)).map(&mut run).collect();
        line(&format!("baseline, {n} payments, {} steps", h.steps.len()), t, 1e3 / n as f64, "ms each");
    }
    drop(b);
    let mut ours = system(s, dir);
    let (h, (chain, plans)) = (&mut Host::new(s, Real(&mut ours)), plans(s, made));
    let version = |(j, (file, reply)): (usize, &(File, Vec<(usize, KeyProof)>))| {
        let payment = Payment { body: file.plan.body(&s.net, 0, 3), u: file.u(s) };
        let node =
            Node { id: 11, y: s.word(&mut Book::default(), &payment), anchor: chain.anchors[2].word, object: get("ours", j) };
        Version { payment, node, rider: reply[0].1.clone() }
    };
    let (pool, tip): (Vec<_>, _) = (plans.iter().enumerate().map(version).collect(), chain.tip());
    for &n in sizes {
        let v: Vec<_> = pool[..n].iter().collect();
        let mut run = |_| {
            h.steps.steps.clear();
            let (block, t) = timed(|| {
                let all = if n < WIDE { h.gather(&chain, &tip, &v) } else { h.merge_wide(&chain, &tip, &v) };
                h.seal(&all.unwrap())
            });
            let (p, bodies) = (&h.steps.prover, block.payments.iter().map(|p| p.body.clone()).collect::<Vec<_>>());
            assert!(accept(s, p, &bodies, &tip.word, true, &merged_evidence(p, &block)));
            t
        };
        let t = (0..runs(n)).map(&mut run).collect();
        line(&format!("with key proofs, {n} payments, {} steps", h.steps.steps.len()), t, 1e3 / n as f64, "ms each");
    }
}

fn main() {
    let (a, s): (Vec<String>, _) = (std::env::args().collect(), Setting::test());
    match &a[3][..] {
        "steps" => steps(&s, &a[1], &a[2]),
        "make" => make(&a[1], &a[2], a[4].parse().unwrap(), &a[5]),
        _ => blocks(&s, &a[1], &a[2], &a[4], &a[5..].iter().map(|x| x.parse().unwrap()).collect::<Vec<_>>()),
    }
}
