//! The registries with shorter proofs, on the ledger's relations. DIR is a directory that lay has filled.
//! shorter run WIDE DIR: the ledger's scenario, with every proof of rl, mv and seal sent in compact form.
//! shorter faults STEP DIR: changes every STEP-th byte of an upload and of a block proof.
//! shorter time ROUNDS DIR..: times on one core, with the registries taking turns, and ratios to the first.
//! shorter memory 0 DIR: the memory of a wallet that loads pay and rl and makes a payment, after `timings DIR store`.
//! The last two also take the original registries.
use circuits::host::{setting, System};
use circuits::{program::words, variant};
use ledger::fixture::{Fixture, Payment};
use ledger::scenario::{self, ToyLane};
use ledger::stamp::{self, Host, Prover};
use ledger::{witness::Witness, Rng};
use prover::fold::Folder;
use prover::node::{App, Object, Pass, Strings};
use prover::shorter::SPLIT;
use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::time::Instant;

struct Steps<'a> {
    system: &'a System,
    /// the padded lengths, if proofs are sent in compact form
    caps: Option<[usize; 2]>,
    split: bool,
    /// whether the proofs of rl and mv are to be sent
    sent: bool,
    seconds: f64,
    /// id and length before padding of each proof encoded
    lengths: RefCell<Vec<(u64, usize)>>,
    again: Cell<usize>,
    /// if counted, the uploads that Check decodes to the object that was made
    decoded: Option<usize>,
    /// the times of the inner and the outer step of each split merge
    halves: [Vec<f64>; 2],
}
impl Steps<'_> {
    fn cap(&self, id: u64) -> Option<usize> {
        self.caps.map(|c| c[(id == 65) as usize])
    }
    fn one(&self, id: u64, children: &[&Object], app: &dyn App) -> Object {
        let (frames, strings) = (&self.system.proofs.frames, Strings::new(&[0; 4], None, [0; 4]));
        let cap = self.cap(id).filter(|_| id == 65 || self.sent && (id == 7 || id == 11));
        let fits = |a: &Object| {
            let Some(cap) = cap else { return true };
            let n = frames.encode(&self.system.proofs.key, a, 0).unwrap_err();
            self.lengths.borrow_mut().push((id, n));
            self.again.set(self.again.get() + !(1..=cap).contains(&n) as usize);
            (1..=cap).contains(&n)
        };
        frames.step_until(&self.system.proofs, id, children, app, &strings, None, &fits).unwrap_or_else(|e| panic!("circuit {id}: {e:?}"))
    }
    fn check(&self, id: u64, out: &ledger::W, b: &[u8]) -> bool {
        let (frames, key, oracle) = (&self.system.proofs.frames, &self.system.proofs.key, &mut Folder::values(&self.system.proofs.registry));
        match self.cap(id) {
            Some(cap) => frames.check_bytes(key, id, out, b, cap, oracle).is_some(),
            None => {
                let (w, s) = (words(b), frames.spec(id));
                let n = frames.dims(s.iota).words();
                frames.check(key, &Object { id, rank: s.rank, out: *out, acc: w[..n].to_vec(), proof: w[n..].to_vec() }, oracle)
            }
        }
    }
}
impl Prover for Steps<'_> {
    type Object = Object;
    fn step(&mut self, children: &[&Object], wit: &Witness) -> Object {
        let (t, id) = (Instant::now(), wit.id as u64);
        let o = match SPLIT.iter().find(|s| self.split && s.0 == id) {
            Some(s) => {
                let inner = self.one(s.1, children, &self.system.relations.filling_of(s.1, wit));
                let first = t.elapsed().as_secs_f64();
                let outer = self.one(s.2, &[&inner], &Pass);
                self.halves[0].push(first);
                self.halves[1].push(t.elapsed().as_secs_f64() - first);
                outer
            }
            None => self.one(id, children, &self.system.relations.filling(wit)),
        };
        self.seconds += t.elapsed().as_secs_f64();
        if let (Some(n), 7 | 11) = (self.decoded, id) {
            let (p, cap) = (&self.system.proofs, self.cap(id).unwrap());
            let back = p.frames.check_bytes(&p.key, id, &o.out, &self.bytes(&o), cap, &mut Folder::values(&p.registry));
            self.decoded = Some(n + (back.as_ref() == Some(&o)) as usize);
        }
        o
    }
    fn bytes(&self, o: &Object) -> Vec<u8> {
        self.cap(o.id).map_or_else(|| o.bytes(), |cap| self.system.proofs.frames.encode(&self.system.proofs.key, o, cap).unwrap())
    }
}
fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}
/// Peak and present resident memory, in MB.
fn memory() -> [f64; 2] {
    let s = std::fs::read_to_string("/proc/self/status").unwrap();
    let kb = |k: &str| s.lines().find_map(|l| l.strip_prefix(k)).unwrap().split_whitespace().next().unwrap().parse::<f64>().unwrap();
    [kb("VmHWM:") / 1e3, kb("VmRSS:") / 1e3]
}
/// Runs f, and gives the time of the steps that it made.
fn timed<T>(h: &mut Host<Steps>, f: impl FnOnce(&mut Host<Steps>) -> T) -> (T, f64) {
    let t = h.prover.seconds;
    (f(h), h.prover.seconds - t)
}
/// Two payments, their merge and its block proof. Returns an upload, the block proof, and two readings of each time.
fn round(h: &mut Host<Steps>, f: &Fixture, p: &[Payment]) -> ([Rc<Object>; 2], [[f64; 2]; 6]) {
    let mut pay = |p| {
        let (v, before) = timed(h, |h| f.before(h, p));
        let (s, after) = timed(h, |h| f.after(h, p, &v));
        (s, before, after)
    };
    let (x, y) = (pay(&p[0]), pay(&p[1]));
    let (both, merge) = timed(h, |h| h.merge(f, &f.anchor, &x.0, &y.0).unwrap());
    h.prover.sent = false;
    let (fresh, again) = timed(h, |h| h.cut(f, &f.anchor, &both, |_| true).unwrap());
    h.prover.sent = true;
    let (block, seal) = timed(h, |h| h.seal(&fresh));
    let check = |o: &Object| {
        let b = h.prover.bytes(o);
        [0; 2].map(|_| {
            let t = Instant::now();
            assert!(h.prover.check(o.id, &o.out, &b));
            t.elapsed().as_secs_f64()
        })
    };
    let t = [[x.1, y.1], [x.2, y.2], [merge; 2], [again + seal; 2], check(&x.0.node.object), check(&block.node.object)];
    ([x.0.node.object, block.node.object], t)
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (mode, n, dirs) = (&a[1][..], a[2].parse::<usize>().unwrap(), &a[3..]);
    if mode != "memory" {
        prover::keep_memory();
    }
    let open = |dir: &String| {
        let (net, frames) = setting(dir);
        let system = if mode == "memory" { System::stored(&net, dir, frames, &[5, 11]) } else { System::load(&net, dir, frames) };
        (net, system, variant::shorter(dir), dir.rsplit('/').next().unwrap().to_string())
    };
    let all: Vec<_> = dirs.iter().map(open).collect();
    let mut hosts = vec![];
    for (net, system, short, _) in &all {
        let (caps, split) = (short.as_ref().map(|s| s.caps), system.proofs.frames.specs.len() > 16);
        let ((lengths, again, halves), decoded) = (Default::default(), (mode == "run").then_some(0));
        hosts.push(Host::new(net, Steps { system, caps, split, sent: true, seconds: 0.0, lengths, again, decoded, halves }));
    }
    let (h, net, name) = (&mut hosts[0], &all[0].0, &all[0].3);
    match mode {
        "run" => {
            let mut lane = ToyLane(Rng::seeded(2));
            let run = scenario::run(h, &mut lane, n, 1);
            let count = |id| h.steps.iter().filter(|x| **x as u64 == id).count();
            let steps: Vec<_> = prover::node::sixteen().iter().map(|s| format!("{} {}", s.name, count(s.id))).collect();
            println!("{name}: steps {}", steps.join(", "));
            let (mut good, mut bad) = (0, 0);
            for (p, e) in run.blocks.iter().flat_map(|b| &b.packs).zip(&run.objects) {
                let bundles: Vec<_> = p.bodies.iter().map(|b| b.words(net)).collect();
                let out = stamp::root(net, &bundles, &run.chain.anchors[p.anchor as usize].word).unwrap();
                good += h.prover.check(65, &out, e) as usize;
                bad += h.prover.check(65, &[out[0] ^ 1, out[1], out[2], out[3]], e) as usize;
            }
            println!("  {} block proofs mined: {good} accepted, {bad} accepted for another output", run.objects.len());
            println!("  {} uploads: {} decoded and accepted", count(7) + count(11), h.prover.decoded.unwrap());
            for (what, block) in [("uploads", false), ("block proofs", true)] {
                let v: Vec<usize> = h.prover.lengths.borrow().iter().filter(|x| (x.0 == 65) == block).map(|x| x.1).collect();
                let (mean, cap) = (v.iter().sum::<usize>() / v.len(), h.prover.caps.unwrap()[block as usize]);
                let (lo, hi, over) = (v.iter().min().unwrap(), v.iter().max().unwrap(), v.iter().filter(|&&x| x > cap).count());
                println!("  {what}: {} encoded, {lo} to {hi} bytes, mean {mean}, {over} over {cap} and made again", v.len());
            }
        }
        "faults" => {
            let mut f = Fixture::new(net, 2, 0, 0);
            let p = f.payments(net);
            for o in round(h, &f, &p).0 {
                let b = h.prover.bytes(&o);
                let refused = |b: &[u8]| !h.prover.check(o.id, &o.out, b);
                let changed = |at: &usize| {
                    let mut b = b.clone();
                    b[*at] ^= 1 << (at % 8);
                    refused(&b)
                };
                let places: Vec<usize> = (0..b.len()).step_by(n).chain(b.len() - 40..b.len()).collect();
                let (k, cut) = (places.iter().filter(|at| changed(at)).count(), refused(&b[1..]) && refused(&[&b[..], &[0]].concat()));
                println!("{name}, circuit {}: {k} of {} changed bytes refused; other lengths refused: {cut}", o.id, places.len());
            }
        }
        "memory" => {
            let mut f = Fixture::new(net, 1, 0, 0);
            let (p, loaded) = (f.payments(net), memory()[1]);
            std::fs::write("/proc/self/clear_refs", "5").unwrap();
            let v = f.before(h, &p[0]);
            f.after(h, &p[0], &v);
            println!("{name}: {loaded:.0} MB loaded, peak {:.0} MB while paying", memory()[0]);
        }
        _ => {
            let mut f: Vec<Fixture> = all.iter().map(|s| Fixture::new(&s.0, 2 * n + 2, 0, 0)).collect();
            let p: Vec<Vec<Payment>> = f.iter_mut().zip(&all).map(|(f, s)| f.payments(&s.0)).collect();
            let mut t = vec![vec![vec![]; 6]; all.len()];
            for i in 0..=n {
                for (s, h) in hosts.iter_mut().enumerate() {
                    let row = round(h, &f[s], &p[s][2 * i..]).1;
                    // the first round warms the process
                    t[s].iter_mut().zip(row).filter(|_| i > 0).for_each(|(t, x)| t.extend(x));
                }
            }
            println!("medians of {n} rounds: before approval, after, together, merge, rerandomize and seal (s); verify upload, block (ms)");
            let row = |t: &Vec<Vec<f64>>| {
                let m: Vec<f64> = t.iter().cloned().map(median).collect();
                [m[0], m[1], m[0] + m[1], m[2], m[3], 1e3 * m[4], 1e3 * m[5]]
            };
            for (s, h) in hosts.iter().enumerate() {
                let (x, ratio) = (row(&t[s]), row(&t[s]).iter().zip(row(&t[0])).map(|(a, b)| a / b).collect::<Vec<_>>());
                println!("{}: {x:.3?}, ratios {ratio:.2?}, made again {}", all[s].3, h.prover.again.get());
                if h.prover.split {
                    println!("  m2 and mg: {:.3?}", h.prover.halves.clone().map(median));
                }
            }
        }
    }
}
