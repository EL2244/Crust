//! A scaled model of the relay rules (A.9) under floods, paid filling, reorganizations and lost
//! logs. Usage: relay-model [SEEDS].
//!
//! Eleven relays and four miners each choose three peers. B_w = 50, the bare allowance is 20,
//! a mempool holds 800 and each fetch budget is 100 per 75 s. Windows of heights are the real
//! ones. Blocks are a Poisson process, every node sees a tip at once, a fetch ends within its
//! second and an announcement waits 1 s plus an exponential time of mean 4 s.
//!
//! Honest payments have one cell and arrive at 1.5 per block. Each wallet is an inbound peer of
//! a relay drawn at random. It signs at height h_0, takes 2 to 30 s and releases. The attacker
//! has four inbound connections to every node and sees every node's state. A run has 60 blocks
//! of warm-up, 60 in which payments are counted and 140 in which they and their retries end.
mod net;
mod rng;
mod ties;
use net::*;

#[derive(Clone, Copy, PartialEq)]
enum Attack {
    None,
    /// K1: this many wide transactions parked at the miners, and decoys on their keys.
    Parked(usize, Decoy),
    /// Valid transactions on fresh keys: this multiple of the capacity per block, at this exponent.
    Paid(f64, u32),
    Reorganize,
    Swallow,
}

#[derive(Clone, Copy, PartialEq)]
enum Decoy {
    /// At e = 2.
    Top,
    /// At e = 0, with the least token that passes the bar.
    Tokens,
    /// With the least e that passes the bar.
    Rising,
}

#[derive(Clone, Copy, PartialEq)]
enum Counted {
    Fresh,
    /// A retry on the same notes, 1 to 30 blocks after a try at e = 0, by a host with no log.
    Retry,
    /// A redo on the same notes one block after a try at e = 0 has expired.
    Redo,
}

#[derive(Clone, Copy, PartialEq)]
enum Again {
    Never,
    /// Rule R6.
    IfTaken,
    /// Rule R6 without the condition that the node took all the objects.
    Always,
}

#[derive(Clone, Copy)]
struct Case {
    name: &'static str,
    attack: Attack,
    counted: Counted,
    e: u32,
    late: u32,
    again: Again,
    rules: Rules,
}

struct Wallet {
    tx: Id,
    node: usize,
    conn: usize,
    release: (u64, u32),
    last: Option<u32>,
    offers: u32,
    taken: bool,
    counted: bool,
    /// The tip from which a second try follows, if this one is unmined.
    then: Option<u32>,
    gone: bool,
    named: bool,
    alone: bool,
}

#[derive(Default, Clone, Copy)]
struct Tally {
    all: u32,
    expired: u32,
    unanchored: u32,
    named: u32,
    alone: u32,
    lag20: u32,
    lag30: u32,
    fees: f64,
}

struct Wide {
    tx: Id,
    decoys: Vec<[Id; 3]>,
}

fn wallet(net: &mut Net, keys: Vec<Key>, e: u32, late: u32, counted: bool, then: Option<u32>) -> Wallet {
    let (h, node) = (net.h0(), net.rng.below(RELAYS));
    let release = (net.now + 2 + net.rng.below(29) as u64, net.tip() + late);
    let (tx, conn) = (net.make(keys, e, h), net.connect(node));
    Wallet { tx, node, conn, release, last: None, offers: 0, taken: false, counted, then, gone: false, named: false, alone: false }
}

fn parked(net: &mut Net, conns: &[Vec<usize>], wides: &mut Vec<Wide>, small: &mut Option<Id>, kind: Decoy) {
    let miners = RELAYS..RELAYS + MINERS;
    if small.is_none_or(|s| net.mined.contains_key(&s) || net.txs[s].x() < net.tip() + 4) {
        let (keys, h) = (net.fresh_keys(2), net.h0());
        *small = Some(net.make(keys, 1, h));
    }
    for m in miners.clone() {
        for (c, id) in wides.iter().map(|w| (0, w.tx)).chain(small.map(|s| (1, s))) {
            if net.would_enter(m, id, 0) && !net.is_waiting(m, conns[m][c], id) {
                net.offer(m, conns[m][c], id, 0);
            }
        }
    }
    // A few offers on each connection keep the relay's inbound budget spent.
    let ready: Vec<usize> = (0..wides.len()).filter(|w| miners.clone().all(|m| net.holds(m, wides[*w].tx))).collect();
    let news = miners.clone().any(|m| std::mem::take(&mut net.nodes[m].changed));
    for n in 0..RELAYS {
        if !std::mem::take(&mut net.nodes[n].changed) && !news {
            continue;
        }
        let mut room: usize = conns[n].iter().map(|c| 4usize.saturating_sub(net.waiting(n, *c))).sum();
        for i in 0..15 {
            for w in ready.iter().rev() {
                if room == 0 {
                    break;
                }
                let mut d = wides[*w].decoys[i];
                if !net.rules.key_bar && !net.key_held(n, net.txs[d[2]].keys[0]) && !net.would_enter(n, d[2], 0) {
                    // With no bar on keys, a new txid on the same keys passes at once.
                    let (keys, h) = (net.txs[d[2]].keys.clone(), net.txs[d[2]].h);
                    d[2] = net.make(keys, 2, h);
                    wides[*w].decoys[i] = d;
                }
                let tries = match kind {
                    Decoy::Top => [(d[2], 0); 3],
                    Decoy::Tokens => [(d[0], 0), (d[0], 1), (d[0], 2)],
                    Decoy::Rising => [(d[0], 0), (d[1], 0), (d[2], 0)],
                };
                if net.key_held(n, net.txs[d[0]].keys[0]) {
                    continue;
                }
                let waiting = |net: &Net| d.iter().any(|id| conns[n].iter().any(|c| net.is_waiting(n, *c, *id)));
                if let Some((id, j)) = tries.into_iter().find(|t| net.would_enter(n, t.0, t.1)).filter(|_| !waiting(net)) {
                    let c = *conns[n].iter().min_by_key(|c| net.waiting(n, **c)).unwrap();
                    net.offer(n, c, id, j);
                    room -= 1;
                }
            }
        }
    }
}

/// Offers every node whatever part of the stock it would admit, again after each eviction.
fn flood(net: &mut Net, conns: &[Vec<usize>], stock: &mut Vec<Id>) {
    stock.retain(|id| !net.mined.contains_key(id) && net.txs[*id].x() >= net.tip() + 4);
    for n in 0..RELAYS + MINERS {
        let mut room: usize = conns[n].iter().map(|c| 4usize.saturating_sub(net.waiting(n, *c))).sum();
        for id in stock.iter().rev() {
            if room == 0 {
                break;
            }
            if net.would_enter(n, *id, 0) && !conns[n].iter().any(|c| net.is_waiting(n, *c, *id)) {
                let c = *conns[n].iter().min_by_key(|c| net.waiting(n, **c)).unwrap();
                net.offer(n, c, *id, 0);
                room -= 1;
            }
        }
    }
}

fn run(case: &Case, seed: u64) -> Tally {
    let mut net = Net::new(seed, case.rules);
    let conns: Vec<Vec<usize>> = (0..RELAYS + MINERS).map(|n| (0..4).map(|_| net.connect(n)).collect()).collect();
    if case.attack == Attack::Swallow {
        (0..3).for_each(|n| net.nodes[n].swallows = true);
    }
    let capacity = case.rules.sealed * 50. + (1. - case.rules.sealed) * BARE as f64;
    let (start, mut wallets, mut wides, mut small, mut owed) = (net.tip(), Vec::<Wallet>::new(), vec![], None, 0.);
    let mut stock = vec![];
    while net.tip() < start + 260 {
        let tip = net.tip();
        if net.rng.chance(1.5 / BLOCK) {
            let (keys, window) = (net.fresh_keys(2), (start + 60..start + 120).contains(&tip));
            let w = match case.counted {
                Counted::Fresh => wallet(&mut net, keys, case.e, case.late, window, None),
                Counted::Retry => {
                    let then = tip + 1 + net.rng.below(30) as u32;
                    wallet(&mut net, keys, 0, 0, false, window.then_some(then))
                }
                Counted::Redo => {
                    let then = net.h0() + 65;
                    wallet(&mut net, keys, 0, 0, false, window.then_some(then))
                }
            };
            wallets.push(w);
        }
        for i in 0..wallets.len() {
            let w = &mut wallets[i];
            if w.then.is_none() && (w.gone || tip > net.txs[w.tx].x()) {
                continue;
            }
            let open = net.anchored(w.tx) && net.unspent(w.tx) && net.txs[w.tx].x() >= tip + 4;
            let due = match w.last {
                None => net.now >= w.release.0 && tip >= w.release.1,
                Some(l) => tip >= l + 9 && tip <= net.txs[w.tx].h + 34 && (case.again == Again::Always || case.again == Again::IfTaken && w.taken),
            };
            if due && open && !w.gone {
                (w.last, w.offers) = (Some(tip), w.offers + 1);
                net.offer(w.node, w.conn, w.tx, 0);
            }
            if w.then.is_some_and(|t| tip >= t) {
                (w.then, w.gone) = (None, true);
                if net.unspent(w.tx) {
                    let keys = net.txs[w.tx].keys.clone();
                    let second = wallet(&mut net, keys, case.e, 0, true, None);
                    wallets.push(second);
                }
            }
        }
        match case.attack {
            Attack::Parked(stock, kind) => {
                wides.retain(|w: &Wide| net.txs[w.tx].x() >= tip + 4 && net.unspent(w.tx));
                owed += stock as f64 / 46. / BLOCK;
                if owed >= 1. && wides.len() < stock {
                    owed = 0.;
                    let (keys, h) = (net.fresh_keys(16), net.h0());
                    let decoys = keys[1..].iter().map(|k| [0, 1, 2].map(|e| {
                        let own = net.fresh_keys(1)[0];
                        net.make(vec![*k, own], e, h)
                    })).collect();
                    wides.push(Wide { tx: net.make(keys, 0, h), decoys });
                }
                parked(&mut net, &conns, &mut wides, &mut small, kind);
            }
            Attack::Paid(times, e) => {
                owed += times * capacity / 5. / BLOCK;
                while owed >= 1. {
                    owed -= 1.;
                    let (keys, h) = (net.fresh_keys(2), net.h0());
                    stock.push(net.make(keys, e, h));
                }
                flood(&mut net, &conns, &mut stock);
            }
            _ => {}
        }
        net.second();
        for (n, c, id, fate) in std::mem::take(&mut net.fates) {
            let Fate::Entered { elsewhere } = fate else { continue };
            if let Some(w) = wallets.iter_mut().rev().find(|w| (w.node, w.conn, w.tx) == (n, c, id)) {
                w.taken = true;
                w.named |= w.offers > 1;
                w.alone |= w.offers > 1 && !elsewhere;
            }
        }
        if net.rng.chance(1. / BLOCK) {
            if case.attack == Attack::Reorganize && net.rng.chance(1. / 30.) {
                net.reorganize(14);
            } else {
                net.mine();
            }
        }
    }
    let mut t = Tally::default();
    for w in wallets.iter().filter(|w| w.counted) {
        // A second try whose first try was mined after all is not counted.
        let lag = net.mined.get(&w.tx).map(|m| m - net.txs[w.tx].h);
        if lag.is_none() && !net.unspent(w.tx) {
            continue;
        }
        t.all += 1;
        t.expired += lag.is_none() as u32;
        t.unanchored += (lag.is_none() && !net.anchored(w.tx)) as u32;
        t.named += w.named as u32;
        t.alone += w.alone as u32;
        t.lag20 += lag.is_some_and(|l| l >= 20) as u32;
        t.lag30 += lag.is_some_and(|l| l >= 30) as u32;
    }
    let honest: std::collections::HashSet<Id> = wallets.iter().map(|w| w.tx).collect();
    let paid = net.mined.iter().filter(|m| !honest.contains(m.0) && *m.1 > start + 60).map(|m| net.txs[*m.0].w() << net.txs[*m.0].e);
    t.fees = paid.sum::<u32>() as f64 / 200.;
    t
}

fn main() {
    let seeds: u64 = std::env::args().nth(1).map_or(24, |s| s.parse().unwrap());
    let base = Case { name: "", attack: Attack::None, counted: Counted::Fresh, e: 0, late: 0, again: Again::IfTaken, rules: Rules { key_bar: true, sealed: 0. } };
    let k1 = |name, stock, kind| Case { name, attack: Attack::Parked(stock, kind), ..base };
    let paid = |name, times, at, e| Case { name, attack: Attack::Paid(times, at), e, ..base };
    let half = |c: Case| Case { rules: Rules { sealed: 0.5, ..c.rules }, ..c };
    let never = |c: Case| Case { again: Again::Never, ..c };
    let always = |c: Case| Case { again: Again::Always, ..c };
    let cheap = [
        k1("K1, 20 parked, decoys at e = 2", 20, Decoy::Top),
        k1("K1, 20 parked, decoys with rising tokens", 20, Decoy::Tokens),
        k1("K1, 20 parked, decoys with rising e", 20, Decoy::Rising),
        k1("K1, 28 parked, decoys at e = 2", 28, Decoy::Top),
        k1("K1, 28 parked, decoys with rising e", 28, Decoy::Rising),
        k1("K1, 36 parked, decoys at e = 2", 36, Decoy::Top),
    ];
    let filled = [
        paid("K3, 4 Cap at e = 2, against e = 3", 4., 2, 3),
        paid("1.25 Cap at e = 1, against e = 0", 1.25, 1, 0),
        paid("1.25 Cap at e = 1, against e = 3", 1.25, 1, 3),
        Case { counted: Counted::Redo, ..paid("1.25 Cap at e = 1, against redos at x + 1, e = 3", 1.25, 1, 3) },
    ];
    let retries = [
        Case { counted: Counted::Retry, ..paid("1.25 Cap at e = 1, against retries at e = 3", 1.25, 1, 3) },
        Case { counted: Counted::Retry, ..paid("1.25 Cap at e = 1, against retries at e = 0", 1.25, 1, 0) },
    ];
    let reorg = Case { name: "reorganizations of depth 14, one block in 30, all blocks sealed", attack: Attack::Reorganize, rules: Rules { sealed: 1., ..base.rules }, ..base };
    let other = [Case { name: "no attack", ..base }, reorg, Case { name: "3 of 11 relays swallow", attack: Attack::Swallow, ..base }];
    let unbarred = Case { rules: Rules { key_bar: false, sealed: 0. }, ..cheap[0] };
    let groups: Vec<(&str, Vec<Case>)> = vec![
        ("rule R6, no seals", [&other[..], &cheap, &filled, &retries].concat()),
        ("rule R6, no seals, payments sent 8 blocks late", [&cheap[..], &[reorg]].concat().into_iter().map(|c| Case { late: 8, ..c }).collect()),
        ("rule R6, half the blocks sealed", filled.iter().chain(&retries).map(|c| half(*c)).collect()),
        ("rule R6, all blocks sealed", filled[..3].iter().map(|c| Case { rules: Rules { sealed: 1., ..c.rules }, ..*c }).collect()),
        ("re-offers even if the node refused the first offer, no seals", retries.iter().map(|c| always(*c)).collect()),
        ("no re-offers, no seals", [&cheap[..], &[reorg, filled[0]]].concat().into_iter().map(never).collect()),
        ("no bar on keys, no seals, with rule R6 and with no re-offers", vec![unbarred, never(unbarred)]),
    ];
    println!("{seeds} seeds a case. named: a re-offer entered; alone: and no node held the payment then");
    println!("lags: mined at t - h of 20 or more, 30 or more; fees: the attacker's, per block");
    for (title, cases) in groups {
        println!("\n{title}");
        for c in cases {
            let all: Vec<Tally> = std::thread::scope(|s| {
                let jobs: Vec<_> = (0..8).map(|k| s.spawn(move || (k..seeds).step_by(8).map(|i| run(&c, 1000 + i)).collect::<Vec<_>>())).collect();
                jobs.into_iter().flat_map(|j| j.join().unwrap()).collect()
            });
            let sum = |f: fn(&Tally) -> u32| all.iter().map(f).sum::<u32>();
            let n = sum(|t| t.all);
            let pct = |k: u32| 100. * k as f64 / n as f64;
            let (x, u) = (sum(|t| t.expired), sum(|t| t.unanchored));
            let lost = if u > 0 { format!(" ({u} with the anchor block gone)") } else { String::new() };
            let fees = all.iter().map(|t| t.fees).sum::<f64>() / seeds as f64;
            println!("  {}: {x} of {n} expire, {:.1}%{lost}; named {:.1}%, alone {:.1}%; lags {:.1}%, {:.1}%; fees {fees:.0}",
                c.name, pct(x), pct(sum(|t| t.named)), pct(sum(|t| t.alone)), pct(sum(|t| t.lag20)), pct(sum(|t| t.lag30)));
        }
    }
    println!("\nshare of victims that expire, with 300, 900 and 1,260 decoys waiting");
    for (name, order) in [("oldest first", ties::Order::Oldest), ("one order drawn at each tip", ties::Order::Fresh), ("rule R7", ties::Order::Listed)] {
        for w in [5, 19] {
            let row = [300, 900, 1260].map(|d| format!("{:.0}%", 100. * ties::run(order, d, w, 4000, 7)));
            println!("  {name}, weight {w}: {}", row.join(", "));
        }
    }
}
