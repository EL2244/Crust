//! The one-lane tower over the single-proof variant (G.8). Arguments: payments, runs. The variables are those of bench_tower.
use authority::{sample::Account, single, Seat, Wallet, P};
use base::{bytes, Rng};
use step::{Coins, System::Real};
use tower::{bench::*, plan::Goal, pool::Pool, sample::*, trees::Target, Kind, Layout};
fn main() {
    let arg = |i, d| std::env::args().nth(i).map_or(d, |x: String| x.parse().unwrap());
    let (l, w) = (Layout::single(), Wallet::new(15, values::signature::Scheme::Ap));
    let r = l.registry(vec![w.entry_single(false)], Real);
    let pay = stored(&r, arg(1, 64), 0, |i| {
        let mut g = Rng::new(i as u64);
        let a = Account::new(&w.auth, &mut g, 1, 1);
        let cells = values::sample::cells(&w.value, &mut g, &[[a.pol(); 2]], 7);
        let x = single::chain(&w.value, &w.auth, false, &cells, &[g.dg(), g.dg(), g.dg()], &|_, msg| {
            let m = msg(0, 1);
            (0, 1, 16, [Seat::signed(&a.policy, 0, true, &m, &a.sign(&w.auth, 0, &m)), Seat::idle(&w.auth)])
        });
        Payment { txid: g.dg(), values: vec![], authority: r.step(P, 0, &[], &x[0], &Coins::default()).unwrap() }
    });
    if arg(2, 3) == 0 { return; }
    let mut sorted: Vec<_> = pay.iter().map(|p| (bytes(&p.txid), p.authority.root)).collect();
    sorted.sort();
    let t = Target::new(sorted.iter().map(|x| x.1).collect(), vec![]);
    println!("first level: {} calls for 64 cells; seal {} B", r.n[l.id(Kind::Wp)].0.hash, r.size(l.id(Kind::Seal)));
    let runs: Vec<(f64, f64)> = (0..=arg(2, 3)).map(|_| {
        let mut pool = Pool::new(&r, &l);
        let before = timed(|| for batch in pay.chunks(64) {
            for p in batch { assert!(pool.receive(p.authority.clone())); }
            assert!(pool.arrive(&batch.iter().map(|p| p.authority.root).collect::<Vec<_>>(), &[]));
        }).1;
        let (seal, after) = timed(|| pool.make(&t, Goal::Seal, &Coins::default()).unwrap());
        assert!(r.check_bytes(&seal.encode(), &t.root()));
        (1e3 * before / pay.len() as f64, 1e3 * after / pay.len() as f64)
    }).skip(1).collect();
    let (a, b) = (median(runs.iter().map(|x| x.0).collect()), median(runs.iter().map(|x| x.1).collect()));
    println!("in order of arrival, {} payments: checks and first level {a:.1} ms, then {b:.1} ms, in all {:.1} ms per payment", pay.len(), a + b);
}
