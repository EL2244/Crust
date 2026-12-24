//! Counts the recursive steps of mined payments by their number of actions, up to half of them spends of new notes.
//! With the argument `real` the proofs are real, and times go to stderr.
use prime_ledger::attacks::Proofs;
use prime_ledger::params::*;
use prime_ledger::proof::*;
use prime_ledger::sim::*;
use prime_ledger::word::{int, Word};
use prime_rows::{gadgets::Hd, step::Wit};
use std::sync::{Arc, Mutex};
use std::time::Instant;

/// A prover that logs its steps.
#[derive(Clone)]
struct Logged<R>(R, Arc<Mutex<Vec<(String, f64)>>>);

impl<R: Prover> Prover for Logged<R> {
    type Proof = R::Proof;

    fn step(&self, c: &str, kids: &[Option<&Object<R::Proof>>], w: &Wit, header: Hd) -> Option<Object<R::Proof>> {
        let start = Instant::now();
        let object = self.0.step(c, kids, w, header);
        self.1.lock().unwrap().push((c.into(), start.elapsed().as_secs_f64()));
        object
    }

    fn bytes(&self, object: &Object<R::Proof>) -> Vec<u8> {
        self.0.bytes(object)
    }

    fn read(&self, header: Hd, bytes: &[u8]) -> Option<Object<R::Proof>> {
        self.0.read(header, bytes)
    }
}

impl<R: ProofCheck> ProofCheck for Logged<R> {
    fn accepts(&self, key: &Word, form: Form, anchor: &Word, y: &Word, proof: &[u8]) -> bool {
        self.0.accepts(key, form, anchor, y, proof)
    }
}

fn run<R: Proofs>(prover: R, key: Word) {
    let log = Arc::new(Mutex::new(vec![]));
    let mut s = Sim::new(params(vec![first_branch(key)]).unwrap(), Logged(prover, log.clone()), true);
    let alice = Party::new(2);
    s.skip_to(DEEP + 10);
    let funding = s.shield(&alice, &[10; 2]);
    s.send(&funding).unwrap();
    let mut notes: Vec<_> = funding.laid.outputs().into_iter().map(|n| alice.own(n, 0)).collect();
    for n in [4, 15, 16, 74, 511, 512, 2048, 4095] {
        let spends: Vec<_> = notes.drain(..notes.len().min(n / 2)).collect();
        let coin = s.coin();
        let plan = s.plan(&alice, &spends, &vec![(&alice, 10); n - spends.len()], 0, s.clear(vec![coin], vec![]));
        let p = s.approve(&alice, plan);
        log.lock().unwrap().clear();
        let stamp = s.prove(&p, &s.tip(), 0).unwrap();
        let steps = std::mem::take(&mut *log.lock().unwrap());
        let before = steps.iter().position(|x| x.0 == "sg" || x.0 == "r").unwrap();
        s.mine(s.wrapped(&stamp)).unwrap();
        notes.extend(p.laid.outputs().into_iter().map(|x| alice.own(x, 0)));
        let time = |l: &[(String, f64)]| l.iter().fold(0., |s, x| s + x.1);
        println!(
            "{n} actions, {} spends: {before} steps before approval, {} after",
            spends.len(),
            steps.len() - before
        );
        eprintln!(
            "{n} actions: {:.1} s before approval, {:.1} s after",
            time(&steps[..before]),
            time(&steps[before..])
        );
    }
    assert!(s.audit().is_empty());
}

fn main() {
    let start = || {
        if std::env::args().any(|a| a == "real") {
            let prover = Recursive::new(prime_rows::circuits::registry());
            let key = prover.key();
            run(prover, key);
        } else {
            run(Ideal::new(int(7)), int(7));
        }
    };
    std::thread::Builder::new().stack_size(256 << 20).spawn(start).unwrap().join().unwrap();
}
