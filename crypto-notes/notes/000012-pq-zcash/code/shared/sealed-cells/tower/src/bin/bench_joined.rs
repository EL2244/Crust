//! The tower over the joined variant's proofs, merged in order of arrival. Arguments: payments, runs. The variables are those of bench_tower.
use authority::{chain::*, sample::*, *};
use base::{bytes, Rng};
use step::{Coins, System::Real};
use tower::{bench::*, plan::Goal, pool::*, trees::*, *};
fn main() {
    let arg = |i, d| std::env::args().nth(i).map_or(d, |x: String| x.parse().unwrap());
    let (l, w) = (Layout::joined(), Wallet { shape_au: SHAPE_JOINED.into(), ..Wallet::new(15, values::signature::Scheme::Ap) });
    let r = l.registry([w.entries(), vec![w.entry_joined()]].concat(), Real);
    let witness = |i: usize| {
        let mut g = Rng::new(i as u64);
        let a = Account::new(&w.auth, &mut g, 1, 1);
        let cells = values::sample::cells(&w.value, &mut g, &[[a.pol(); 2]], 7);
        let s = subject(&mut g, &cells);
        (g.dg(), a, cells, s)
    };
    let prover = std::sync::OnceLock::new();
    let pay = tower::sample::stored(&r, arg(1, 64), 0, |i| {
        let (txid, a, cells, s) = witness(i);
        let step = plan(&w.auth, &s, &[masked(&w.auth, &s, &cells, &[0], 0, &[(&a, &[0])])]).steps.remove(0);
        let null = &prover.get_or_init(|| Prover::new(&r, w.auth)).null;
        tower::sample::Payment { txid, values: vec![], authority: r.step(JOINED, RELEASE, &[null], &(cells[0].clone(), step), &Coins::default()).unwrap() }
    });
    if arg(2, 3) == 0 { return; }
    let facts: Vec<_> = (0..pay.len()).map(|i| { let x = witness(i); (bytes(&x.0), vec![x.2[0].fact.digest()], x.3.root(1)) }).collect();
    let t = Target::sorted(facts.clone());
    println!("first level: {} calls for 64 payments; seal {} B", r.n[l.id(Kind::Wx)].0.hash, r.size(l.id(Kind::Seal)));
    let runs: Vec<(f64, f64)> = (0..=arg(2, 3)).map(|_| {
        let mut pool = Pool::new(&r, &l);
        let before = timed(|| for (p, f) in pay.chunks(64).zip(facts.chunks(64)) {
            for (p, f) in p.iter().zip(f) { pool.known.join(&f.1[0], &au(&f.2)); assert!(pool.receive(p.authority.clone())); }
            assert!(pool.arrive_joined(p.len()));
        }).1;
        let (seal, after) = timed(|| pool.make(&t, Goal::Seal, &Coins::default()).unwrap());
        assert!(check_seal(&r, &l, &seal.encode(), &t));
        (1e3 * before / pay.len() as f64, 1e3 * after / pay.len() as f64)
    }).skip(1).collect();
    let (a, b) = (median(runs.iter().map(|x| x.0).collect()), median(runs.iter().map(|x| x.1).collect()));
    println!("in order of arrival, {} payments: checks and first level {a:.1} ms, then {b:.1} ms, in all {:.1} ms per payment", pay.len(), a + b);
}
