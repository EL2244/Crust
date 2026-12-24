//! bench_variant PAYMENTS RUNS [R..]: the tower of the standard-parts design over flat proofs with R hash-based checks.
use authority::Wallet;
use base::Rng;
use flat::{ap::Ap, sample, Form, Opening};
use std::sync::Arc;
use step::{Coins, System};
use tower::{bench::*, pool::check_seal, sample::*, *};

fn main() {
    let a: Vec<usize> = std::env::args().skip(1).map(|x| x.parse().unwrap()).collect();
    for &r in &a[2..] {
        let set = format!("A{r}{}-unpinned", if r == 16 { 'f' } else { 'm' });
        let (form, vp) = (Form::variant(r), values::value::Params::standard(15));
        let mut shapes = UNPINNED;
        if r == 16 {
            shapes[0] = W16;
        }
        let l = Layout::standard(shapes);
        let w = Wallet { value: vp, shape_p: values::value::SHAPE_UNPINNED.into(), ..Wallet::new(15, values::signature::Scheme::Ap) };
        let reg = l.registry(vec![w.entry_p(), flat::entry(flat::ID, flat::shape(&set), form, Arc::new(Ap))], System::Real);
        let pay = stored(&reg, a[0], 1, |i| {
            let (mut g, coins) = (Rng::new(i as u64), Coins::default());
            let owner = sample::Account::new(vp.suite, &Ap, &mut g, 1, 1);
            let cell = values::sample::cells(&vp, &mut g, &[[owner.policy.pol; 2]], 7).remove(0);
            let open = Opening { pol: [owner.policy.pol; 2], mask: cell.rk_mask };
            let p = sample::Payment { m: [g.dg(), g.dg(), g.dg()], rk: vec![cell.fact.rk], cells: vec![Some(open)] };
            let w = p.assemble(&form, &Ap, &[owner.sign(&Ap, 0, &p.m, 0, 1)]).unwrap();
            let values = vec![reg.step(authority::P, 0, &[], &cell, &coins).unwrap()];
            Payment { txid: g.dg(), values, authority: reg.step(flat::ID, 0, &[], &w, &coins).unwrap() }
        });
        arrival(&reg, &l, &pay[..64.min(pay.len())], &mut vec![]);
        let runs: Vec<_> = (0..a[1]).map(|_| arrival(&reg, &l, &pay, &mut vec![])).collect();
        assert!(check_seal(&reg, &l, &runs[0].2, &target(&pay)));
        let (wx, time) = (l.id(Kind::Wx), median(runs.iter().map(|x| x.0 + x.1).collect()));
        println!("{set}: first level {} calls of {}; {} payments, {time:.1} ms per payment; seal {} B",
            reg.n[wx].0.hash, reg.entry(wx).shape.cap(), pay.len(), runs[0].2.len());
    }
}
