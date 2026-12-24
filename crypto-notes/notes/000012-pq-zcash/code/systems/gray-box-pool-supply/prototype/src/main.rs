//! Prototype of the gray-box pool.
//!
//! With no arguments, run the tests. With LOG_RECORDS LOG_DOMAIN GRINDING_BITS LOG_BATCH...,
//! run full batches, and print their sizes on standard output and CPU times on standard error.
//! DEV=1 adds the device's proof, and UNIQUE=1 sets the query counts for unique decoding.
mod aggregator;
mod authority;
#[path = "../../../../shared/blake3-lanes/compress.rs"]
mod compress;
mod field;
mod host;
mod oracle;
mod program;
mod relation;
mod tests;
mod validator;
use {
    aggregator::*, field::*, host::*, oracle::*, program::*, rayon::prelude::*, relation::*, std::sync::Arc,
    validator::*,
};

/// Everything that a run needs: the parameters, the aggregator's table with the outputs' nonces,
/// one validator, and the sketch that all wallets use to check the folded table.
#[derive(Clone)]
pub struct Network {
    pub p: Params,
    pub tb: Table,
    pub hd: Vec<Vec<u8>>,
    pub v: Validator,
    pub ws: Sketch,
}

/// The transparent account that funds all deposits.
pub const MINER: Dg = [7; 4];

/// A fresh stream of test randomness, seeded by a counter.
pub fn rng() -> Xof {
    static C: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
    Xof::new("rng", &[C.fetch_add(1, std::sync::atomic::Ordering::Relaxed); 4])
}

impl Network {
    /// A ledger whose table starts with `base` synthetic records.
    pub fn new(p: Params, base: usize) -> Network {
        let tb = Table::new(base);
        let v = Validator {
            sk: Sketch::new([1; 4], p.lb, &tb),
            nf: Default::default(),
            an: vec![(base, [0; 4])],
            late: vec![],
            pool: 0,
            acct: Default::default(),
        };
        let mut n = Network { v, ws: Sketch::new([2; 4], 10, &tb), p, tb, hd: vec![] };
        n.v.coinbase(MINER, 1 << 60);
        n
    }

    /// Height and length of the newest prefix.
    pub fn tip(&self) -> (u32, usize) {
        (self.v.an.len() as u32 - 1, self.tb.len())
    }

    /// A dummy input.
    pub fn dm(&self) -> Note {
        dummy(&mut rng(), self.tb.len())
    }

    /// A wallet's session at the tip. `vb` is the public exit (or deposit, if negative), `ed` the two
    /// edges, and `tp` a way of cheating in the witness (0 for none).
    pub fn host(
        &self,
        w: &Wallet,
        i: [&Note; 2],
        o: [(&Address, u64); 2],
        fee: u32,
        vb: i64,
        ed: [Option<(i64, Dg)>; 2],
        tp: u8,
    ) -> Host {
        let account = if vb < 0 { MINER } else { w.vs };
        Host::new(&self.p, &mut rng(), w, i, o, fee, vb, account, ed, &self.tb, self.tip(), tp)
    }

    /// A session with two dummy inputs, paid for from the transparent account.
    pub fn deposit(&self, o: [(&Address, u64); 2]) -> Host {
        let w = Wallet::new(&self.p.sy, rng().u(), self.p.dev);
        self.host(&w, [&self.dm(), &self.dm()], o, 1, -((o[0].1 + o[1].1 + 1) as i64), [None; 2], 0)
    }

    /// Run a batch session. Empty slots are filled with wallets that drop out at once.
    pub fn sess(&self, hs: &mut Vec<Host>, hook: Hook) -> Session {
        while hs.len() < self.p.n {
            let a = hs[0].it.out[0].0.clone();
            let mut h = self.deposit([(&a, 0); 2]);
            h.drop = 0;
            hs.push(h)
        }
        let (h, len) = self.tip();
        let header = [&h.to_le_bytes()[..], &[self.p.lg as u8], &[9; 32]].concat();
        let authentic = |co: &Challenges, f: &[L]| self.ws.check(co, &[], f, len, &[]);
        session(&self.p, header, &self.v.an[h as usize].1, &self.tb, len, hs, &authentic, hook)
    }

    /// Verify a posting, and append its records.
    pub fn apply(&mut self, b: &[u8]) -> R<Effect> {
        let e = self.v.block(&self.p, b)?;
        self.ws.add(self.tb.len(), &e.rows);
        self.tb.real.extend(&e.rows);
        self.hd.extend(e.hd.clone());
        Ok(e)
    }

    /// The unspent notes of a wallet's first two addresses.
    pub fn scan(&self, w: &Wallet) -> Vec<Note> {
        w.scan(&self.p.sy, 2, &self.tb, &self.hd, &self.v.nf)
    }
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(|a, b| a.total_cmp(b));
    v[v.len() / 2]
}

/// Batches of spends that are measured, after one batch of deposits.
const RUNS: usize = 3;

/// One batch of deposits, then RUNS batches that each spend the outputs of the one before.
fn bench(n: &mut Network, w: &Wallet) {
    let p = n.p.clone();
    let address = w.addr(&p.sy, 0);
    let (mut notes, mut values) = (vec![], [50, 70]);
    let (mut sizes, mut times) = (vec![], vec![]);
    let (mut slot, mut upload, mut half) = (0, 0, 0);
    for run in 0..=RUNS {
        let out = [(&address, values[0] - (run > 0) as u64), (&address, values[1])];
        let mut hosts: Vec<Host> = (0..p.n)
            .map(|i| match run {
                0 => n.deposit(out),
                _ => n.host(w, [&notes[2 * i], &notes[2 * i + 1]], out, 1, 0, [None; 2], 0),
            })
            .collect();
        values = [out[0].1, out[1].1];
        let s = n.sess(&mut hosts, &|_, _, _, _| ());
        let t = Instant::now();
        let live = s.check(&[3; 4]);
        let admit = t.s();
        assert!(live.iter().all(|x| *x));
        let (shared, tp) = s.prove(&live);
        let posting = s.block(&live, &shared);
        if run == RUNS && p.n > 1 {
            // The same session, posted after every second slot has dropped out.
            let live: Vec<bool> = (0..p.n).map(|i| i % 2 == 0).collect();
            let posting = s.block(&live, &s.prove(&live).0);
            n.v.clone().block(&p, &posting).unwrap();
            half = posting.len().div_ceil(p.n / 2);
        }
        let first = n.tb.len();
        let t = Instant::now();
        let e = n.apply(&posting).unwrap();
        let verify = t.s();
        notes = (0..2 * p.n)
            .map(|i| Note {
                s: w.s(0),
                k: nkey(&address.ck, &e.hd[i]),
                v: values[i % 2],
                i: first + i,
                dl: false,
            })
            .collect();
        if run == 0 {
            continue;
        }
        (slot, upload) = (e.slots / p.n, s.up);
        sizes.push(posting.len().div_ceil(p.n));
        // A wallet's time for each step is the median over the slots.
        let h: Vec<f64> = (0..9).map(|j| median(hosts.iter().map(|h| h.tm[j] * 1e3).collect())).collect();
        let wallet = h[..8].iter().sum::<f64>() + s.tm[4] * 1e3;
        let aggregator = s.tm.iter().sum::<f64>() + admit + tp.iter().sum::<f64>();
        times.push([
            wallet,
            h[7],
            h[0],
            h[1],
            h[2] + h[3],
            h[4],
            h[5],
            h[6],
            s.tm[4] * 1e3,
            h[8],
            aggregator,
            s.tm[0],
            s.tm[1],
            s.tm[2],
            s.tm[3] + tp[3],
            admit,
            tp[0] + tp[1] + tp[2],
            verify * 1e3,
            e.tm[2] * 1e3,
        ]);
    }
    println!(
        "batch {}: m {} ell {} tau {} t {}; Sigma: k1 {} rate 2^-{} t1 {}, k2 {} rate 2^-{} t2 {}, clear messages {:?}",
        p.n, M, p.k, p.s, p.t, p.lg + p.lp, p.lr, p.tq, p.l2, p.r2, p.t2, p.clr.map(|x| x as u8)
    );
    println!("  bytes per payment {:?}, of which the slot's own {}; upload {}", sizes, slot, upload);
    if p.n > 1 {
        println!(
            "  a slot that drops out leaves {} bytes; with half dropped, {} per payment",
            65 + 32 * p.t,
            half
        );
    }
    let t: Vec<f64> = (0..times[0].len()).map(|j| median(times.iter().map(|t| t[j]).collect())).collect();
    eprintln!("batch {}", p.n);
    eprintln!(
        "  wallet ms: total {:.1}; witness {:.1}, commit {:.1}, z {:.1}, nullifiers and folds {:.1}, \
         check of F_J {:.1}, P {:.1}, u and columns {:.1}, expanding challenges {:.1}",
        t[0], t[1], t[2], t[3], t[4], t[5], t[6], t[7], t[8]
    );
    if p.dev {
        eprintln!("  device ms: {:.2}", t[9]);
    }
    eprintln!(
        "  aggregator core-s: total {:.2}; root R_0 {:.2}, pass over the table {:.2}, commitments {:.2}, \
         grinding {:.2}, direct check of the slots {:.2}, steps 2 to 7 of Sigma {:.2}",
        t[10], t[11], t[12], t[13], t[14], t[15], t[16]
    );
    eprintln!(
        "  validator ms: posting {:.1}, of which sketch {:.1}; per payment {:.3}",
        t[17],
        t[18],
        t[17] / p.n as f64
    );
}

fn main() {
    let a: Vec<usize> = std::env::args().skip(1).map(|x| x.parse().unwrap()).collect();
    if a.len() < 4 {
        return tests::run();
    }
    let dev = std::env::var("DEV").is_ok();
    let (log_records, log_domain, grinding) = (a[0], a[1], a[2] as u32);
    let setup = Arc::new(Setup::new(aes(AC, 14), 1, 0, false).unwrap());
    let params = |log_batch| Params::new(&setup, dev, log_batch, log_records, log_domain, grinding, false);
    let mut n = Network::new(params(0), (1 << log_records) - (1 << 14));
    println!(
        "2^{} records, 2^{} points, {} grinding bits; validator's sketch {} MB",
        log_records,
        log_domain,
        grinding,
        (RW * 16 << n.p.lb) / 1000000
    );
    if dev {
        println!("device's proof {} bytes", authority::CORE);
    }
    let w = Wallet::new(&setup, 5, dev);
    for &log_batch in &a[3..] {
        n.p = params(log_batch);
        bench(&mut n, &w);
    }
    let t = Instant::now();
    std::hint::black_box(scan(&[1; 4], T_GRIND, 32, 0, 1 << 24));
    eprintln!("grinding: {:.0} million hashes per core-second", (1 << 24) as f64 / 1e6 / t.s());
}
