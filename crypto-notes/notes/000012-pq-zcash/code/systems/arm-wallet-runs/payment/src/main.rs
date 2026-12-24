//! The proofs of one payment in the recursive design, apart from the rest of a wallet's work.
//!   payment store DIR                            stores the compiled circuits
//!   payment record DIR FILE AGE INPUTS SIGNERS   writes the witnesses of a payment whose inputs are AGE epochs old
//!   payment prove DIR FILE [RUNS]                starts from the stored circuits and proves them
//!   payment count DIR FILE                       counts the steps
//!   payment history DIR FILE [RUNS]              makes only the first history proof
//!   payment sign DIR                             signs 16 payments and prints their total time
//!   payment evidence DIR FILE                    writes a mergeable proof and a block proof, with their statements
//!   payment check DIR FILE [RUNS]                verifies them
//! SEED changes the wallet that record draws.
//! All draws are fixed, so the digests that prove prints are the same on every build. Times are in seconds.
use circuits::host::{setting, Relations, System, Timed};
use circuits::program::words;
use inner::{EpochTree, Read};
use ledger::bundle::Note;
use ledger::chain::Anchor;
use ledger::fixture::Fixture;
use ledger::net::{tag, Log, Net};
use ledger::scenario::Wallet;
use ledger::stamp::{Host, NoLifts, Prover};
use ledger::witness::{Inner, Vars, Witness};
use ledger::{Rng, W, Z};
use prover::hash::{bytes_of, plain};
use prover::node::{App, Object, Strings};
use prover::par::SEARCH;
use std::sync::atomic::Ordering::SeqCst;
use std::time::Instant;

/// Writes each step: whether it follows approval, the numbers of its children, and its witness.
#[derive(Default)]
struct Recorder {
    file: Vec<u64>,
    steps: usize,
    after: bool,
}
fn list(o: &mut Vec<u64>, v: &[u64]) {
    o.push(v.len() as u64);
    o.extend(v);
}
impl Prover for Recorder {
    type Object = usize;
    fn step(&mut self, children: &[&usize], w: &Witness) -> usize {
        let o = &mut self.file;
        o.extend([self.after as u64, w.id as u64, w.parts.len() as u64, w.sigs.len() as u64, w.inner.is_some() as u64]);
        list(o, &children.iter().map(|c| **c as u64).collect::<Vec<_>>());
        list(o, &w.out);
        for (name, v) in &w.parts {
            list(o, &name.bytes().map(u64::from).collect::<Vec<_>>());
            list(o, v.w.as_flattened());
            list(o, &v.n);
            list(o, &v.b.iter().map(|b| *b as u64).collect::<Vec<_>>());
            list(o, &v.moved);
        }
        w.sigs.iter().for_each(|s| list(o, s));
        if let Some(x) = &w.inner {
            assert!(!x.service);
            list(o, &x.hist);
            for (j, p) in x.ports.iter().enumerate() {
                list(o, &[p.0 as u64, p.1[0], p.1[1], p.1[2], p.1[3], p.2, x.reads[j].len() as u64]);
                for r in &x.reads[j] {
                    list(o, &[&[r.epoch, r.leaf, r.at as u64], &r.prev[..], r.quads.as_flattened().as_flattened()].concat());
                }
            }
        }
        self.steps += 1;
        self.steps - 1
    }
    fn bytes(&self, _: &usize) -> Vec<u8> {
        vec![]
    }
}
struct Step {
    after: bool,
    children: Vec<usize>,
    witness: Witness,
}
fn steps(file: &[u64]) -> Vec<Step> {
    let (mut at, mut all) = (0, vec![]);
    let word = |v: &[u64]| -> W { v.try_into().unwrap() };
    while at < file.len() {
        let head = &file[at..at + 5];
        at += 5;
        let mut list = || {
            let n = file[at] as usize;
            at += n + 1;
            &file[at - n..at]
        };
        let children = list().iter().map(|c| *c as usize).collect();
        let mut w = Witness::new(head[1] as usize, word(list()), vec![]);
        for _ in 0..head[2] {
            let name = list().iter().map(|b| *b as u8 as char).collect();
            let (words, n) = (list().chunks(4).map(word).collect(), list().to_vec());
            w.parts.push((name, Vars { w: words, n, b: list().iter().map(|b| *b == 1).collect(), moved: word(list()) }));
        }
        w.sigs = (0..head[3]).map(|_| list().to_vec()).collect();
        if head[4] == 1 {
            let (hist, mut reads) = (word(list()), vec![]);
            let ports = std::array::from_fn(|_| {
                let p = list();
                let quads = |r: &[u64]| r.chunks(16).map(|q| std::array::from_fn(|i| word(&q[4 * i..4 * i + 4]))).collect();
                let read =
                    |r: &[u64]| Read { epoch: r[0], leaf: r[1], at: r[2] as usize, prev: word(&r[3..7]), quads: quads(&r[7..]) };
                reads.push((0..p[6]).map(|_| read(list())).collect());
                (p[0] == 1, word(&p[1..5]), p[5])
            });
            w.inner = Some(Inner { service: false, hist, ports, words: vec![], reads });
        }
        all.push(Step { after: head[0] == 1, children, witness: w });
    }
    all
}
fn record(net: &Net, age: u64, inputs: usize, signers: u8) -> Vec<u64> {
    let seed = std::env::var("SEED").map_or(0, |s| s.parse().unwrap());
    let mut rng = Rng::seeded(age + (seed << 32));
    let mut wallet =
        if signers == 1 { Wallet::single(net, 9 + seed as u8) } else { Wallet::shared(net, 9, signers as u64, signers) };
    wallet.notes = (0..inputs).map(|_| Note { pk: wallet.addr.pk, v: 1000, psi: rng.word(), rcm: rng.word() }).collect();
    let leaves: Vec<W> = wallet.notes.iter().map(|n| n.cm(net)).collect();
    let mut epochs: Vec<EpochTree> = vec![];
    for e in 0..age {
        let prev = epochs.last().map_or(Z, |t| t.record);
        epochs.push(EpochTree::new(&net.chid, e, (0..3000).map(|_| rng.word()).collect(), prev));
    }
    let root = net.root(tag::NODE, net.d_h, &[net.root(tag::NODE, net.d_i, &leaves)]);
    let anchor = Anchor::new(net, age, root, epochs.last().map_or(Z, |t| t.record), rng.word());
    let mut log = Log::new(tag::NODE);
    leaves.iter().for_each(|x| log.push(net, *x));
    let path = |cm: &W| {
        leaves.iter().position(|x| x == cm).map(|i| [log.path(net, inputs, net.d_i, i), vec![(false, Z); net.d_h]].concat())
    };
    let payee = rng.word();
    let plan = wallet.plan(net, &mut rng, inputs, &[payee], 1200, 1 << 31);
    let body = plan.body(net, age, 3);
    let approvals: Vec<_> =
        wallet.devices.iter().map(|d| d.approve(net, wallet.label, &wallet.account, &plan).unwrap()).collect();
    let mut h = Host::new(net, Recorder::default());
    let value = h.prove_value(&plan, &body, &anchor, &path, &epochs, None).unwrap();
    h.prover.after = true;
    h.release(&NoLifts, &anchor, &wallet.account, &plan, &body, &value, &approvals).unwrap();
    h.prover.file
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let number = |i: usize| a.get(i).map_or(1, |x| x.parse::<u64>().unwrap());
    let start = Instant::now();
    let (net, frames) = setting(&a[2]);
    match &a[1][..] {
        "store" => System::load(&net, &a[2], frames).proofs.save(&a[2]).unwrap(),
        "record" => std::fs::write(&a[3], bytes_of(&record(&net, number(4), number(5) as usize, number(6) as u8))).unwrap(),
        "prove" => {
            let steps = steps(&words(&std::fs::read(&a[3]).unwrap()));
            let mut ids: Vec<u64> = steps.iter().map(|s| s.witness.id as u64).collect();
            ids.sort();
            ids.dedup();
            let mut system = System::stored(&net, &a[2], frames, &ids);
            (system.strings, system.relations.salt) = (Some(Strings::default()), Some(Z));
            println!("start {:.4}", start.elapsed().as_secs_f64());
            for _ in 0..number(4) {
                let (mut objects, mut time): (Vec<Object>, _) = (vec![], [0.0; 3]);
                for s in &steps {
                    let (t, searched) = (Instant::now(), SEARCH[2].load(SeqCst));
                    let o = system.step(&s.children.iter().map(|c| &objects[*c]).collect::<Vec<_>>(), &s.witness).unwrap();
                    let history = if s.witness.inner.is_some() { system.relations.inner_time.get() } else { 0.0 };
                    time[0] += history;
                    time[1 + s.after as usize] +=
                        t.elapsed().as_secs_f64() - history - (SEARCH[2].load(SeqCst) - searched) as f64 * 1e-9;
                    objects.push(o);
                }
                let digests: Vec<String> = objects.iter().map(|o| format!("{}:{:016x}", o.id, plain(&o.bytes())[0])).collect();
                let [tries, mean, search] = [0, 1, 2].map(|i| SEARCH[i].swap(0, SeqCst));
                println!(
                    "history proof {:.4}
before approval {:.4}
after approval {:.4}
search {:.4}",
                    time[0],
                    time[1],
                    time[2],
                    search as f64 * 1e-9
                );
                println!("tries {tries} mean {mean} steps {} after {}", steps.len(), steps.iter().filter(|s| s.after).count());
                println!("digests {}", digests.join(" "));
            }
        }
        "count" => {
            let steps = steps(&words(&std::fs::read(&a[3]).unwrap()));
            println!("steps {} history proofs {}", steps.len(), steps.iter().filter(|s| s.witness.inner.is_some()).count());
        }
        "history" => {
            let steps = steps(&words(&std::fs::read(&a[3]).unwrap()));
            let mut relations = Relations::load(&net, &a[2], &[5]);
            relations.salt = Some(Z);
            for _ in 0..number(4) {
                let filling = relations.filling(&steps[0].witness);
                println!(
                    "history proof {:.4}
digests {:016x}",
                    relations.inner_time.get(),
                    plain(bytes_of(&filling.view()))[0]
                );
            }
        }
        "sign" => {
            let mut wallet = Wallet::single(&net, 9);
            let mut rng = Rng::seeded(1);
            wallet.notes = (0..32).map(|_| Note { pk: wallet.addr.pk, v: 1000, psi: rng.word(), rcm: rng.word() }).collect();
            let (mut time, mut digest) = (0.0, Z);
            for _ in 0..16 {
                let payee = rng.word();
                let plan = wallet.plan(&net, &mut rng, 2, &[payee], 1200, 1 << 31);
                let t = Instant::now();
                let approval = wallet.devices[0].approve(&net, wallet.label, &wallet.account, &plan).unwrap();
                time += t.elapsed().as_secs_f64();
                digest = plain(bytes_of(&[&digest[..], &approval.sig].concat()));
            }
            println!("sign {:.4}\ndigests {:016x}", time, digest[0]);
        }
        "evidence" => {
            let mut system = System::stored(&net, &a[2], frames, &[5, 11, 6, 7, 65]);
            (system.strings, system.relations.salt) = (Some(Strings::default()), Some(Z));
            let (h, mut f) = (&mut Host::new(&net, Timed { system: &system, times: vec![] }), Fixture::new(&net, 2, 0, 0));
            let payments = f.payments(&net);
            let pay = |p| {
                let v = f.before(h, &p);
                f.after(h, &p, &v)
            };
            let s: Vec<_> = payments.into_iter().map(pay).collect();
            let merged = h.merge(&f, &f.anchor, &s[0], &s[1]).unwrap();
            let fresh = h.cut(&f, &f.anchor, &merged, |_| true).unwrap();
            let mut o = vec![];
            for s in [&merged, &h.seal(&fresh)] {
                s.bodies.iter().for_each(|b| list(&mut o, b.words(&net).as_flattened()));
                list(&mut o, &s.node.anchor);
                list(&mut o, &words(&s.node.object.bytes()));
            }
            std::fs::write(&a[3], bytes_of(&o)).unwrap();
        }
        _ => {
            let (file, mut at) = (words(&std::fs::read(&a[3]).unwrap()), 0);
            let mut list = || {
                at += file[at] as usize + 1;
                at
            };
            let ends: Vec<usize> = std::iter::once(0).chain((0..8).map(|_| list())).collect();
            let part = |i: usize| &file[ends[i] + 1..ends[i + 1]];
            let quads = |i: usize| -> Vec<W> { part(i).chunks(4).map(|w| w.try_into().unwrap()).collect() };
            let system = System::stored(&net, &a[2], frames, &[]);
            println!("start {:.4}", start.elapsed().as_secs_f64());
            for (k, name) in [(0, "mergeable proof"), (4, "block proof")] {
                let mut best = f64::MAX;
                for _ in 0..=number(4) {
                    let t = Instant::now();
                    assert!(system.check_words(&net, &[quads(k), quads(k + 1)], &quads(k + 2)[0], k > 0, bytes_of(part(k + 3))));
                    best = best.min(t.elapsed().as_secs_f64());
                }
                let changed = |i: usize| {
                    let mut e = bytes_of(part(k + 3)).to_vec();
                    let at = 40 + i * (e.len() - 140) / 15;
                    e[at] ^= 1;
                    system.check_words(&net, &[quads(k), quads(k + 1)], &quads(k + 2)[0], k > 0, &e)
                };
                println!("with one byte changed, {} of 16 accepted", (0..16).filter(|i| changed(*i)).count());
                println!("{name} {best:.5}\ndigests {:016x}", plain(bytes_of(part(k + 3)))[0]);
            }
        }
    }
}
