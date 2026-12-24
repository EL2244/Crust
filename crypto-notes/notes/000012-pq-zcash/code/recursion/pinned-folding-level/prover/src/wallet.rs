//! The wallet's circuit: a payment with two inputs and two outputs that checks one or two uncoded ladder hypertree signatures.
//! The chain is the one of the program bench in shared/blake3-proof/payment, sized for 100 payments per second.
use auth::{hypertree, Signer};
use base::Rng;
use payment::schedule::Params;
use payment::{leaf::*, ledger::*, tx::*, wallet::*};
use prover::circuit::Cx;

pub struct Payment {
    signatures: usize,
    params: Params,
    class: Class,
    wit: Wit,
}
impl Payment {
    pub fn new(signatures: usize) -> Payment {
        let q = Params::tps100();
        let p = Params::new(4, 5, 7, [2, 2, 0, 0, 2, 3, 126], [q.dblk, q.depo, q.dglo, q.ddir, q.dtile]);
        let mut r = Rng::new(1);
        hypertree::select(1, signatures);
        let signer = hypertree::Ht::new(r.dg(), 0, hypertree::SETS[0]);
        let pol = signer.pol();
        let mut fresh = |v| {
            let nk = r.dg();
            Coin { note: Note { a: 0, v, rcm: r.dg(), pk: pk(&nk, &pol) }, nk, pol, ..Default::default() }
        };
        let mut coins = [fresh(1_000_000), fresh(1_000_000)];
        let mut chain = Chain::new(&p, &coins.iter().map(|c| (c.note, [0; 16])).collect::<Vec<_>>());
        for c in &mut coins {
            c.pos = chain.ar.outs[0].iter().find(|o| o.x == c.note.cm()).unwrap().pos;
        }
        while chain.lane_c.len() < 7 || chain.anchor().f < chain.lane_c[6].b {
            let coinbase = Tx { expiry: chain.tip() as u32 + 1, ..Default::default() }.encode(&p);
            chain.apply(&Ideal, &Block { txs: vec![coinbase], ..Default::default() }).unwrap();
        }
        let ins = coins.iter().flat_map(|c| slots(&chain, c, true, 0, &mut Log::default()).unwrap()).collect();
        let outs = (0..2).map(|_| (OutW { note: fresh(1_000_000).note, ..Default::default() }, [0; 16])).collect();
        let plan = Plan { ins, outs, memo: vec![0; 82], base: 7, k: 2, theta: coins[0].nk, pol, ctx: chain.anchor(), ..Default::default() };
        let tx = Tx { expiry: p.expiry(chain.tip() / 2 + 1), parts: vec![plan.part(&p)], ..Default::default() };
        let wit = plan.wit(&p, &tx, 0, signer.sign(&plan.msg(&p, &tx)));
        Payment { signatures, params: p, class: Class { ins: 2, outs: 2, bus: false }, wit }
    }
    /// the gadget code, on an empty witness for setup or on the payment's own
    pub fn build(&self, c: &mut Cx, live: bool) {
        hypertree::select(1, self.signatures);
        let empty = Wit::default();
        leaf(c, &self.params, &self.class, if live { &self.wit } else { &empty });
        base::failed();
    }
}
