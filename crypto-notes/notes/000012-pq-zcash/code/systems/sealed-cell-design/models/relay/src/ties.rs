//! Why R7 breaks ties at random: one miner, the real allowance of 80, B_w = 400, no seal and no
//! eviction. An attacker keeps a stock of decoys of weight 5 at the victims' bid, and replaces
//! each one that is mined or expires. One victim arrives per block, with 47 to 54 blocks left.
use crate::rng::Rng;

#[derive(Clone, Copy, PartialEq)]
pub enum Order {
    Oldest,
    /// One order, drawn afresh at each tip.
    Fresh,
    /// Rule R7: the list by ties that last until a tip that is 0 modulo 8, walked first.
    Listed,
}

struct Waiting {
    w: u32,
    last: u32,
    victim: bool,
    tie: f64,
}

/// The share of victims that expire.
pub fn run(order: Order, decoys: usize, weight: u32, blocks: u32, seed: u64) -> f64 {
    let mut g = Rng(seed);
    let (mut pool, mut lost, mut all, mut clock) = (Vec::<Waiting>::new(), 0, 0, 0.);
    for t in 0..blocks {
        let stock = pool.iter().filter(|p| !p.victim).count();
        let victim_at = g.below(decoys - stock + 1);
        for i in 0..=decoys - stock {
            let victim = i == victim_at;
            let (w, last) = if victim { (weight, t + 46 + g.below(8) as u32) } else { (5, t + 53) };
            clock += 1.;
            pool.push(Waiting { w, last, victim, tie: if order == Order::Oldest { clock } else { w as f64 * g.exp() } });
        }
        if order == Order::Fresh || order == Order::Listed && t % 8 == 0 {
            pool.iter_mut().for_each(|p| p.tie = p.w as f64 * g.exp());
        }
        pool.sort_by(|a, b| a.tie.total_cmp(&b.tie));
        let mut walk: Vec<usize> = (0..pool.len()).collect();
        if order == Order::Listed {
            let mut room = 400;
            let mut keyed: Vec<(bool, f64, usize)> = vec![];
            for (i, p) in pool.iter().enumerate() {
                let fits = p.w <= room;
                room -= fits as u32 * p.w;
                keyed.push((!fits, p.w as f64 * g.exp(), i));
            }
            keyed.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.total_cmp(&b.1)));
            walk = keyed.iter().map(|k| k.2).collect();
        }
        let (mut room, mut mined) = (80, vec![false; pool.len()]);
        for i in walk {
            if pool[i].w <= room {
                room -= pool[i].w;
                mined[i] = true;
            }
        }
        let mut i = 0;
        pool.retain(|p| {
            let (done, expired) = (mined[i], !mined[i] && p.last == t);
            i += 1;
            if p.victim && (done || expired) && t >= 200 {
                all += 1;
                lost += expired as u32;
            }
            !done && !expired
        });
    }
    lost as f64 / all as f64
}
