//! Sample payments at full tree depths, for benchmarks: a chain with the real schedule and depths but 2-block epochs,
//! old enough that every note uses all its lookups.
use crate::{leaf::*, ledger::*, proofs::*, schedule::Params, tx::*, witness::*};
use auth::*;
use base::*;
use rayon::prelude::*;
use stamp::*;

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Scale { S, L }
/// The signature set and the number of signature checks in the wallet circuit.
#[derive(Clone, Copy, Default, Debug)]
pub struct Signing { pub plain: bool, pub one: bool }

pub struct Sample { pub p: Params, pub chain: Chain, pub jobs: Vec<(Tx, Wit)>, pub lookups: usize }

impl Scale {
    pub fn parse(s: &str) -> Scale { if s == "S" { Scale::S } else { Scale::L } }
    /// Geometries for 2, 4 and 8 input slots.
    pub fn geometries(self) -> [&'static str; 3] { if self == Scale::S { GEO_S } else { GEO_L } }
}

pub fn params(scale: Scale, sg: Signing) -> Params {
    let q = if scale == Scale::S { Params::tps100() } else { Params::tps50k() };
    let mut p = Params::new(4, 5, 7, [2, 2, 0, 0, 2, 3, 126], [q.dblk, q.depo, q.dglo, q.ddir, q.dtile]);
    p.sig = if sg.plain { &hypertree::WIDE } else { q.sig };
    p.one = sg.one;
    p
}

/// The twelve wallet circuits of the specification, grouped by geometry.
pub fn all_classes(scale: Scale) -> Vec<(&'static str, Vec<Class>)> {
    [2, 4, 8].into_iter().zip(scale.geometries()).map(|(ins, g)| (g, [2, 4, 8, 32].map(|outs| Class { ins, outs, bus: false }).to_vec())).collect()
}

pub fn coinbase(ch: &Chain, p: &Params) -> Vec<u8> { Tx { expiry: ch.tip() as u32 + 1, ..Default::default() }.encode(p) }

impl Sample {
    /// n independent payments with ni inputs and no outputs, each with its witness.
    pub fn new(scale: Scale, sg: Signing, ni: usize, no: usize, n: usize) -> Sample {
        let p = params(scale, sg);
        let mut r = Rng::new(1);
        let s = Single::new(r.dg(), 0, Fw { g: p.sig, set: 0, twice: false });
        let pol = s.pol();
        let mut fresh = |v| { let nk = r.dg(); Coin { note: Note { a: 0, v, rcm: r.dg(), pk: pk(&nk, &pol), sp: Z }, nk, pol, ..Default::default() } };
        let mut coins: Vec<Coin> = (0..n * ni).map(|_| fresh(1_000_000)).collect();
        let mut ch = Chain::new(&p, &coins.iter().map(|c| (c.note, [0; 16])).collect::<Vec<_>>());
        let at: std::collections::HashMap<Dg, Pos> = ch.ar.outs[0].iter().map(|o| (o.x, o.pos)).collect();
        for c in &mut coins { c.pos = at[&c.note.cm()]; }
        while ch.lane_c.len() < 7 || ch.anchor().f < ch.lane_c[6].b {
            ch.apply(&Ideal, &Block { txs: vec![coinbase(&ch, &p)], ..Default::default() }).unwrap();
        }
        let mut log = Log::default();
        let jobs = coins.chunks(ni).map(|c| {
            let ins: Vec<InW> = c.iter().flat_map(|c| slots(&ch, c, true, 0, &mut log).unwrap()).collect();
            assert_eq!(ins.len(), ni);
            let outs = (0..no).map(|_| (OutW { note: fresh((1_000_000 * ni / no) as u64).note, ..Default::default() }, [0; 16])).collect();
            let pl = Plan { ins, outs, memo: vec![0; 82], base: 7, k: 2, theta: c[0].nk, pol, ctx: ch.anchor(), ..Default::default() };
            let tx = Tx { expiry: p.expiry(ch.tip() / 2 + 1), parts: vec![pl.part(&p)], ..Default::default() };
            let w = pl.wit(&p, &tx, 0, s.sign(&pl.msg(&p, &tx)));
            (tx, w)
        }).collect();
        Sample { lookups: log.queries.len() / n, p, chain: ch, jobs }
    }

    /// One wallet proof for each payment, as level-0 stamps of the given registry.
    pub fn prove(&self, rl: &Real) -> Vec<Stamp> {
        self.jobs.par_iter().enumerate().map(|(i, j)| rl.prove(&j.1, &[i as u64; 4]).unwrap()).collect()
    }

    /// The block that carries the payments active under s, with s as its only evidence. leaves: the output of prove.
    pub fn block(&self, leaves: &[Stamp], s: &Stamp) -> Block {
        let at: std::collections::HashMap<Dg, usize> = leaves.iter().enumerate().map(|(i, l)| (l.agg.stmt, i)).collect();
        let keep = s.active();
        let mut b = Block { txs: vec![coinbase(&self.chain, &self.p)], ..Default::default() };
        b.txs.extend(keep.iter().map(|d| self.jobs[at[d]].0.encode(&self.p)));
        b.evidence.push(((0..keep.len() as u32).collect(), s.encode()));
        b
    }
}
