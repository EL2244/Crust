//! code/pw over a host whose randomness and OPRF outputs are secret. Argon2id is replaced by a hash.
use sylvanite_core::params::REF_LEN;
use crate::{Case, Env};
use sylvanite_ct::public_slice;
use sylvanite_pw::fail::Error;
use sylvanite_pw::hashing::frame;
use sylvanite_pw::host::{Host, Named, Shape};
use sylvanite_pw::limit::{self, Ledger, Limit, Step};
use sylvanite_pw::quota::Rate;
use sylvanite_pw::stretch::Stretch;
use sylvanite_pw::{harden, porter};

struct Toy(Vec<u8>);

impl Host for Toy {
    type Key = u8;
    type State = Vec<u8>;
    type Secret = u8;
    fn rand(&mut self, n: usize) -> Result<Vec<u8>, Error> {
        Ok(self.0.split_off(self.0.len() - n))
    }
    fn hard(&mut self, _: Stretch, salt: &[u8], y: &[u8]) -> Result<Vec<u8>, Error> {
        Ok(frame(b"hard").put(salt).put(y).hash(48))
    }
    fn shape(&self, _: &[u8]) -> Option<Shape> {
        Some(Shape { verifiable: true, min_request: 8, max_request: 8, response: 8 })
    }
    fn blind(&mut self, _: &u8, _: &[u8], x: &[u8]) -> Option<(Vec<u8>, Vec<u8>)> {
        Some((vec![1; 8], x.to_vec()))
    }
    fn finalize(&mut self, x: Vec<u8>, r: &[u8]) -> Option<Vec<u8>> {
        Some(frame(b"out").put(&x).put(r).hash(48))
    }
    fn evaluate(&mut self, k: &u8, _: &[u8], _: &[u8]) -> Option<Vec<u8>> {
        Some(vec![*k; 8])
    }
}

struct Free;

const COSTS: Stretch = Stretch { kib: 19 << 10, passes: 2, lanes: 1 };
const RATES: [Rate; 2] = [Rate { burst: 9, every_ms: 1 }; 2];

impl Ledger for Free {
    fn read(&mut self, _: usize) -> Result<u64, Error> {
        Ok(0)
    }
    fn write(&mut self, _: usize, _: u64) -> Result<(), Error> {
        Ok(())
    }
}

fn book() -> Limit<Free> {
    Limit { ledger: Free, rate: RATES[0], now: 0 }
}

fn done<T, S>(s: Step<Result<T, Error>, S>) -> Result<T, Error> {
    match s {
        Step::Done(r) => r,
        Step::Refused(e, _) => Err(e),
    }
}

fn key(k: u8) -> Named<u8> {
    Named { kref: vec![k; REF_LEN], key: k }
}

/// A message, which is public once it is sent.
fn sent(m: Vec<u8>) -> Vec<u8> {
    public_slice(&m);
    m
}

fn start(e: &mut Env) -> (Toy, Vec<u8>) {
    (Toy(e.secrets(2000, |x| x as u8)), e.secrets(12, |x| x as u8))
}

fn hardening(e: &mut Env) {
    let (mut h, pw) = start(e);
    let w = harden::Web { tenant: vec![1], keys: vec![key(1)], stretch: COSTS, decoy: e.secrets(32, |x| x as u8) };
    e.shown(|| {
        let (_, p, secret) = harden::enrol(&mut h, &w, b"a", &pw, None).unwrap();
        let record = sent(done(limit::enrolled(&mut h, &mut book(), p, &secret, &[1; 8])).unwrap());
        let (_, p, stale) = harden::verify(&mut h, &w, b"a", &pw, Some(&record)).unwrap();
        done(limit::verified(&mut h, &mut book(), p, stale, &[1; 8])).unwrap();
        let (_, p, secret) = harden::enrol(&mut h, &w, b"c", &pw, None).unwrap();
        let record = sent(harden::enrolled(&mut h, p, &secret, &[1; 8]).unwrap());
        let (_, p, stale) = harden::verify(&mut h, &w, b"c", &pw, Some(&record)).unwrap();
        harden::verified(&mut h, p, stale, &[1; 8]).unwrap();
        let (_, p, stale) = harden::verify(&mut h, &w, b"b", &pw, None).unwrap();
        std::hint::black_box(done(limit::verified(&mut h, &mut book(), p, stale, &[1; 8])).is_ok());
        record
    });
}

/// One record, which the store shows.
struct Shelf(Option<Vec<u8>>);

impl porter::Records for Shelf {
    fn get(&mut self, _: &[u8]) -> Result<Option<Vec<u8>>, Error> {
        Ok(self.0.clone())
    }
    fn swap(&mut self, _: &[u8], _: &Option<Vec<u8>>, new: &[u8]) -> Result<(), Error> {
        self.0 = Some(sent(new.to_vec()));
        Ok(())
    }
}

fn door(e: &mut Env) {
    let (mut h, pw) = start(e);
    let (new, decoy) = (e.secrets(12, |x| x as u8), e.secrets(32, |x| x as u8));
    let site = |k: &[u8]| harden::Web { tenant: vec![1], keys: k.iter().map(|&k| key(k)).collect(), stretch: COSTS, decoy: decoy.clone() };
    e.shown(|| {
        let mut r = Shelf(None);
        let mut visit = |w: harden::Web<u8>, v| {
            let mut at = porter::begin(&mut h, &w, &mut book(), &mut r, v);
            loop {
                match at {
                    porter::Next::Send(_, job) => at = porter::resume(&mut h, &mut book(), &mut r, job, Ok(vec![1; 8])),
                    porter::Next::Passed(n) => at = porter::renew(&mut h, &w, &mut book(), n),
                    porter::Next::Done(x) => return x.is_ok(),
                    porter::Next::Retired => return false,
                }
            }
        };
        let account = b"a".to_vec();
        [
            visit(site(&[1]), porter::Visit::Check { account: account.clone(), password: pw.clone() }),
            visit(site(&[1]), porter::Visit::Enrol { account: account.clone(), password: pw.clone() }),
            visit(site(&[2, 1]), porter::Visit::Check { account: account.clone(), password: pw.clone() }),
            visit(site(&[2]), porter::Visit::Change { account: account.clone(), password: pw.clone(), new: new.clone() }),
            visit(site(&[3]), porter::Visit::Check { account, password: new.clone() }),
        ]
    });
}

/// Seed 0: the strings differ in the last byte only.
fn near(e: &mut Env) {
    let a = e.secrets(48, |x| x as u8);
    let b = e.near(&a);
    e.shown(|| [sylvanite_pw::strings::same(&a, &b)]);
}

pub fn cases() -> Vec<Case> {
    let c = |name, run, timed| Case { name, run, timed };
    vec![c("pw_harden", hardening as fn(&mut Env), true), c("pw_door", door, true), c("pw_near", near, true)]
}
