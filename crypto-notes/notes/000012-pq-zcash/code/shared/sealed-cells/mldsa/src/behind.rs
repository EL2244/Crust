//! The ML-DSA-87 option of the sealed-cell design (A.3): a plain step Ml with one check, and a wrapper in the shape of Au.
use crate::{MlDsa, Ring, Witness};
use authority::chain::{idle, Masked, Subject};
use authority::relation::{Opening, Start, Step};
use authority::signer::{signer, Params, Seat, State};
use authority::{given, registry_params, Wallet, ARR, AU, AU0, J, RELEASE};
use base::{bit, hk_in, not, seld, Dg, A, Z};
use flat::SignatureCheck;
use prover::circuit::*;
use std::{any::Any, sync::Arc};
use step::{Coins, Entry, Object, Registry, System};
use values::gadget::*;
use values::*;

pub const ML: usize = 5;
pub const WRAP: usize = 6;
pub const SHAPE_ML: &str = "12,52,1,0,0,1,352,6,11,64,19,5,12,17,21/62,754,4@75";

#[derive(Clone, Default)]
pub struct Sign {
    pub on_p: u64,
    pub on_o: u64,
    /// the halves of the child's root
    pub p: Dg,
    pub o: Dg,
    pub state: Tally,
    pub msg: Dg,
    pub seat: Seat,
    pub sig: Witness,
}

/// Ml
pub fn ml(c: &mut Cx, p: &Params, s: &MlDsa, child: &Dv, w: &Sign) -> Dv {
    let (on_p, on_o) = (bit(c, "ml.on_p", w.on_p), bit(c, "ml.on_o", w.on_o));
    let (halves, node) = hk_in(c, "st", &[A::N(&w.p), A::N(&w.o)]);
    let either = c.mulk(&on_p, &on_o).xor(&on_p).xor(&on_o);
    equal_if(c, "ml.child", &either, &node, child);
    let msg = c.digest(&w.msg);
    let (need, last) = (c.word(w.state.need), c.word(w.state.last));
    range(c, "ml.need.range", &need, 8);
    range(c, "ml.last.range", &last, 8);
    let st = State { need, last, ak: w.state.ak.map(|d| c.digest(&d)) };
    let o = st.fact(c, &msg);
    equal_if(c, "ml.ok", &on_o, &o, &halves[4..]);
    let off_o = not(c, &on_o);
    let all = [&st.ak.concat()[..], &[st.need.clone(), st.last.clone()]].concat();
    equal_if(c, "ml.state.zero", &off_o, &all, &vec![Kv::default(); 18]);
    let checked = (c.digest(&w.seat.kd), c.digest(&w.seat.msg));
    s.check(c, 0, &w.sig, &checked.0, &checked.1);
    s.end(c);
    let o = signer(c, p, &w.seat, &checked, &msg, &st).fact(c, &msg);
    let left = seld(c, &on_p, &zero_digest(), &dv(&halves));
    sn_in(c, A::W(&left), A::W(&o))
}

/// The wallet's rows, with Ml and its wrapper.
pub fn registry(w: &Wallet, system: System) -> Registry {
    let s = Arc::new(MlDsa::new(Ring::Product, 1, SHAPE_ML));
    let (p, region) = (Params { alg: s.alg(), ..w.auth }, s.region.clone());
    let app = move |c: &mut Cx, r: &[Dv], w: Option<&dyn Any>| ml(c, &p, &s, &r[0], &given(w));
    let mut step = Entry::new(ML, "Ml", SHAPE_ML, (1, 19), &[AU0, AU, ARR, WRAP], 1, 3, app);
    step.region = Some(region);
    let wrap = Entry::new(WRAP, "wrap", &w.shape_au, (2, 20), &[ML], 1, 3, |_: &mut Cx, r: &[Dv], _: Option<&dyn Any>| r[0].clone());
    let mut rows = w.entries();
    rows.iter_mut().find(|e| e.id == AU).unwrap().slots[0].ids.push(WRAP);
    rows.iter_mut().find(|e| e.id == J).unwrap().shared += 28;
    rows.extend([step, wrap]);
    Registry::new(registry_params(system), rows)
}

/// A lone wallet's proof for one mask, whose quorums sign with ML-DSA: 2t + 1 steps above NULL.
/// sigs holds the checks' witnesses, in the order of the quorums' signatures.
pub fn prove(r: &Registry, p: &Params, s: &Subject, mk: &Masked, sigs: &[Witness], coins: &Coins) -> Option<Object> {
    let null = r.step(AU0, 0, &[], &Start::null(p), &Coins::default())?;
    prove_from(r, p, &null, s, mk, sigs, coins)
}
pub fn prove_from(r: &Registry, p: &Params, null: &Object, s: &Subject, mk: &Masked, sigs: &[Witness], coins: &Coins) -> Option<Object> {
    let (msg, mut a, mut tally, mut sigs) = (mk.message(s), null.clone(), Tally::default(), sigs.iter());
    for q in &mk.quorums {
        for (i, x) in q.signed.iter().enumerate() {
            let on_o = (a.rank > 0) as u64;
            let seat = Seat::signed(&q.policy, x.0, i == 0, &msg, &x.1);
            let w = Sign { on_o, o: ok(&tally, &msg), state: tally, msg, seat, sig: sigs.next()?.clone(), ..Default::default() };
            if i == 0 {
                tally = Tally { need: q.policy.t, last: 0, ak: [q.policy.pol, tally.ak[0], tally.ak[1], tally.ak[2]] };
            }
            (tally.need, tally.last) = (tally.need.wrapping_sub(1), x.0 as u64 + 1);
            a = r.step(ML, a.rank + 1, &[&a], &w, coins)?;
            a = r.step(WRAP, a.rank + 1, &[&a], &(), coins)?;
        }
    }
    let mut w = Step { p: Z, on_o: 1, state: tally, msg, ..idle(p, s, 0, &ok(&tally, &msg)) };
    w.close[mk.class] = 1;
    w.mask = (0..MAX_CELLS).map(|i| mk.mask() >> i & 1).collect();
    w.replace = std::array::from_fn(|j| (tally.ak[j + 1] == Z) as u64);
    w.open.resize(MAX_CELLS, Opening::default());
    for o in &mk.cells {
        let at = |q: &Dg| tally.ak.iter().position(|a| a == q).unwrap_or(0) as u64;
        (w.open[o.cell].pick, w.open[o.cell].mask) = (o.pol.map(|q| [at(&q) & 1, at(&q) >> 1]), o.mask);
    }
    r.step(AU, RELEASE, &[&a], &w, coins)
}
