//! A test ledger: the registry of circuits, transactions with their leaf proofs, and the inner proof that aggregates them.
use auth::*;
use base::*;
use payment::schedule::Params;
use payment::{leaf::*, ledger::*, proofs::*, tx::*, wallet::*};
use prover::circuit::Shape;
use stamp::*;

pub fn params() -> Params {
    let q = Params::tps50k();
    Params::new(4, 5, 7, [2, 2, 0, 0, 2, 3, 126], [q.dblk, q.depo, q.dglo, q.ddir, q.dtile])
}

/// Twelve leaf classes, with a wide node and a terminal wrap sized for them.
pub fn registry() -> Real {
    let p = params();
    let classes = |ins| (0..4).map(|k| Class { ins, outs: [2, 4, 8, 32][k], bus: false }).collect::<Vec<_>>();
    let groups = [(2, LEAF_959), (4, LEAF_2175), (8, LEAF_2527)].map(|(i, s)| (s, classes(i)));
    let mut cfg = Config::of(Profile::Throughput);
    cfg.cover = 0;
    cfg.wide = Some(("15,52,1,0,0,0,376,6,12,105,19,4,12,46,18,4,11,31,18@17".into(), vec![16, 8, 8], 8));
    cfg.deep.as_mut().unwrap().1 = "11,52,1,0,0,1,304,6,17,23,26,4,17,17,23@20".into();
    let mut id = 0;
    let mut setup = |c: &Class, s: &str| {
        id += 1;
        setup_id(&p, c, &Shape::parse(s), id).0
    };
    let circuits = groups.iter().map(|(s, c)| c.iter().map(|c| setup(c, s)).collect()).collect();
    let classes = groups.iter().flat_map(|g| g.1.clone()).collect();
    Real { tower: Tower::with(circuits, cfg), p, classes, cert: None }
}

pub struct World {
    pub chain: Chain,
    pub jobs: Vec<(Tx, Wit)>,
    pub rng: Rng,
}

pub fn coinbase(ch: &Chain) -> Vec<u8> {
    Tx { expiry: ch.tip() as u32 + 1, ..Default::default() }.encode(&params())
}

impl World {
    /// n transactions of two inputs and two outputs, on notes placed directly in the ledger
    pub fn new(n: usize, seed: u64) -> World {
        let p = params();
        let mut rng = Rng::new(2 * seed - 1);
        let signer = Single::new(rng.dg(), 0, TEST, SignMode::C);
        let pol = signer.pol();
        let mut notes = Rng::new(2 * seed);
        let mut fresh = |v| {
            let nk = notes.dg();
            Coin { note: Note { a: 0, v, rcm: notes.dg(), pk: pk(&nk, &pol) }, nk, pol, ..Default::default() }
        };
        let mut coins: Vec<Coin> = (0..2 * n).map(|_| fresh(1_000_000)).collect();
        let mut chain = Chain::new(&p, &coins.iter().map(|c| (c.note, [0; 16])).collect::<Vec<_>>());
        let at: std::collections::HashMap<Dg, Pos> = chain.ar.outs[0].iter().map(|o| (o.x, o.pos)).collect();
        coins.iter_mut().for_each(|c| c.pos = at[&c.note.cm()]);
        while chain.lane_c.len() < 7 || chain.anchor().f < chain.lane_c[6].b {
            chain.apply(&Ideal, &Block { txs: vec![coinbase(&chain)], ..Default::default() }).unwrap();
        }
        let mut log = Log::default();
        let mut job = |c: &[Coin]| {
            let ins: Vec<InW> = c.iter().flat_map(|c| slots(&chain, c, true, 0, &mut log).unwrap()).collect();
            assert_eq!(ins.len(), 2);
            let outs = (0..2).map(|_| (OutW { note: fresh(1_000_000).note, ..Default::default() }, [0; 16])).collect();
            let plan = Plan { ins, outs, memo: vec![0; 82], base: 7, k: 2, theta: c[0].nk, pol, ctx: chain.anchor(), ..Default::default() };
            let tx = Tx { expiry: p.expiry(chain.tip() / 2 + 1), parts: vec![plan.part(&p)], ..Default::default() };
            let w = plan.wit(&p, &tx, 0, signer.sign(&plan.msg(&p, &tx)));
            (tx, w)
        };
        let jobs = coins.chunks(2).map(&mut job).collect();
        World { chain, jobs, rng }
    }

    pub fn leaves(&self, r: &Real) -> Vec<Stamp> {
        self.jobs.iter().enumerate().map(|(i, j)| r.prove(&j.1, &[i as u64; 4]).unwrap()).collect()
    }
}

/// merges leaf proofs into the inner proof
pub fn merge(t: &Tower, leaves: Vec<Stamp>) -> Stamp {
    let a = t.aggregate(leaves).unwrap();
    let a = if a.agg.id <= t.ids.wm { t.step(t.ids.wrap, &[&a], None).unwrap() } else { a };
    t.step(t.ids.deep, &[&a], None).unwrap()
}

/// the ordinary wrap of an inner proof
pub fn wrap(t: &Tower, inner: &Stamp) -> Stamp {
    t.step(t.ids.td, &[inner], None).unwrap()
}

/// A stored inner proof: the number of transactions (4 bytes), their digests, and the stamp.
pub fn store(s: &Stamp) -> Vec<u8> {
    let active = s.active();
    let digests = active.iter().flatten().flat_map(|w| w.to_le_bytes());
    (active.len() as u32).to_le_bytes().into_iter().chain(digests).chain(s.encode()).collect()
}

pub fn load(t: &Tower, b: &[u8]) -> Option<Stamp> {
    let n = u32::from_le_bytes(b.get(..4)?.try_into().unwrap()) as usize;
    let word = |c: &[u8]| u64::from_le_bytes(c.try_into().unwrap());
    let active: Vec<Dg> = b.get(4..4 + 32 * n)?.chunks(32).map(|d| std::array::from_fn(|i| word(&d[8 * i..8 * i + 8]))).collect();
    t.decode(&b[4 + 32 * n..], &active)
}

/// processor time of all threads, in seconds
pub fn core_seconds() -> f64 {
    extern "C" {
        fn clock_gettime(id: i32, t: *mut [i64; 2]) -> i32;
    }
    let mut t = [0; 2];
    unsafe { clock_gettime(2, &mut t) };
    t[0] as f64 + t[1] as f64 * 1e-9
}
