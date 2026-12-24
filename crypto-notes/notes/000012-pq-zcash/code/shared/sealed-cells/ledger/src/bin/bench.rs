//! bench DESIGN KEM N...: times of the wallet, the device, a relay, a block prover and a validator, for blocks of N payments.
use kem::Kem;
use sc_ledger::{backend::*, chain::*, host::*, mempool::Mempool, proofs::*, rules::*, setups, tx::*, with_kem, world::*};
use std::time::Instant;
use tower::plan::Goal;

fn ms<T>(f: impl FnOnce() -> T) -> (T, f64) { let t = Instant::now(); let x = f(); (x, t.elapsed().as_secs_f64() * 1e3) }
fn median(mut v: Vec<f64>) -> String { v.sort_by(f64::total_cmp); format!("{:.3} ms (least {:.3})", v[v.len() / 2], v[0]) }

fn run<K: Kem>(name: &str, sizes: &[usize]) {
    let (s, t) = ms(|| setups::real(name, 1));
    println!("{name} {}: set-up {:.1} s", K::NAME, t / 1e3);
    let (mut w, n) = (World::<K>::new(&s, 1), sizes.iter().copied().max().unwrap_or(0).max(16));
    let (a, p) = (w.person(), w.prover());
    w.fund(a, 0, &vec![500_000; 2 * n]);
    w.empty(30);
    w.sync(a);
    let (mut t, mut bundles, mut sessions) = (vec![vec![]; 5], vec![], vec![]);
    for _ in 0..n {
        let r = Request { accounts: vec![0], pays: vec![w.payment(MINER, 0, 600_000)], ..Default::default() };
        let (x, t0) = ms(|| w.people[a].host.build(&w.chain, &r, None));
        let mut x = x.unwrap();
        let (id, t1) = ms(|| w.people[a].host.before_signing(&w.chain, &x.plan, None, false, &mut |_| true));
        x.id = id.unwrap();
        let t2 = ms(|| w.press(a, &mut x).unwrap()).1;
        let (mut objects, t3) = ms(|| Host::<K>::values(&w.chain, &*p, &x).unwrap());
        let (au, t4) = ms(|| w.people[a].host.authorize(&w.chain, &*p, &x, Kind::Authority).unwrap());
        objects.push(au);
        for (v, x) in t.iter_mut().zip([t0, t1, t2, t3, t4]) { v.push(x); }
        bundles.push(Bundle { tx: x.transaction(), objects });
        sessions.push(x);
    }
    println!("request {} B, reply {} B", sessions[0].plan.approve.encode(s.design).len(),
        if s.design == Design::Standard { sc_ledger::scheme::REPLY } else { 8 * sessions[0].signed[0][0].1.len() });
    for (l, v) in ["Build", "W2", "device", "value proof", "authority proof"].iter().zip(t) { println!("{l}: {}", median(v[..16].to_vec())); }

    let (mut pool, named) = (Mempool::new(1 << 40, 1), w.chain.hash(bundles[0].tx.height() as u64).unwrap());
    println!("relay's check: {}", median(bundles[..16].iter().map(|b| {
        let (bytes, objects) = (b.tx.encode(), b.objects.clone());
        ms(|| pool.offer(&w.chain, &named, Bundle { tx: Tx::decode(&bytes, K::CT).unwrap(), objects }).unwrap()).1
    }).collect()));
    println!("fee bump, made and checked: {}", median(sessions[..16].iter().zip(&bundles).map(|(x, b)| {
        let id = b.tx.txid();
        ms(|| pool.token(&w.chain, &id, x.token(s.design.suite(), 1)).unwrap()).1
    }).collect()));
    let validate = |w: &mut World<K>, b: &sc_ledger::block::Block| median((0..9).map(|_| { let t = ms(|| w.chain.apply(b).unwrap()).1; w.chain.undo().unwrap(); t }).collect());
    for k in [1, (BARE_ALLOWANCE / (2 + s.wa)) as usize] {
        let b = w.template(&bundles[..k].iter().map(|b| (b, 0)).collect::<Vec<_>>()).unwrap();
        println!("block of {k} bare: evidence {} B, check {}", b.evidence_len(), validate(&mut w, &b));
    }
    if s.form != Form::Bare { w.seal(&[&bundles[0]]).unwrap(); }
    for &k in sizes {
        let mut list: Vec<_> = bundles[..k].iter().map(|b| (w.facts(&b.tx), b.objects.clone())).collect();
        list.sort_by_key(|x| base::bytes(&x.0.txid));
        let (seal, how) = if let Sealer::Tower = p.sealer {
            let ((mut pool, target), check) = { let (x, t) = ms(|| p.pool(&list).unwrap()); (x, t) };
            let first = ms(|| for c in list.chunks_exact(32) { let (v, a) = lanes(&c.iter().map(|x| x.0.clone()).collect::<Vec<_>>()); assert!(pool.arrive(&v, &a)); }).1;
            let (seal, rest) = ms(|| pool.make(&target, Goal::Seal, &Default::default()).unwrap().encode());
            let per = |x: f64| x / k as f64;
            (seal, format!("{:.2} s: per payment {:.1} ms, of which checks {:.1}, first level {:.1}, the rest {:.1}", (check + first + rest) / 1e3, per(check + first + rest), per(check), per(first), per(rest)))
        } else {
            let (seal, t) = ms(|| p.seal(&list).unwrap());
            let (v, a) = lanes(&list.iter().map(|x| x.0.clone()).collect::<Vec<_>>());
            let check = median((0..9).map(|_| ms(|| assert!(p.check_lists(&v, &a, &seal))).1).collect());
            (seal, format!("{:.2} s: per payment {:.1} ms; checking the seal {check}", t / 1e3, t / k as f64))
        };
        let cb = w.coinbase(&bundles[..k].iter().map(|b| b.tx.clone()).collect::<Vec<_>>(), &[], &[]);
        let len = seal.len();
        let b = w.block(cb, &bundles[..k].iter().map(|b| (b, 1)).collect::<Vec<_>>(), vec![seal]);
        println!("block of {k} sealed: seal {len} B, evidence {} B, sealing {how}; check {}", b.evidence_len(), validate(&mut w, &b));
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let sizes: Vec<usize> = a[3..].iter().map(|x| x.parse().unwrap()).collect();
    with_kem!(a[2].as_str(), K => run::<K>(&a[1], &sizes));
}
