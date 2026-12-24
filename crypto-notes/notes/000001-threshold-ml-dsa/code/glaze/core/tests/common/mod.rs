//! The coordinator, the dealer of coins and the run of one signature, shared by tests, the demo and the benchmark.
use glaze::centred;
use glaze::centred::Passed;
use glaze::comb;
use glaze::dealer;
use glaze::draw::Draw;
use glaze::link;
use glaze::list;
use glaze::list::List;
use glaze::params::Format;
use glaze::params::P;
use glaze::params::Row;
use glaze::session;
use glaze::session::Coin;
use glaze::session::Coins;
use glaze::session::Group;
use glaze::session::Key;
use glaze::session::Signer;
use glaze::steer;
use glaze_proof::Fp;
use harness::Setting;
use harness::meter::Meter;
use harness::meter::Phase;
use harness::meter::Tally;
use harness::meter::To;
use harness::meter::all;
use harness::seed::Seeds;
use rime_wider::big;
use std::collections::VecDeque;
use std::sync::Arc;

/// Why a run ended with no signature.
#[derive(Debug)]
pub enum Fail {
    /// A party aborted or gave no reply: its number and what it said.
    Party(usize, String),
    /// The coordinator could not read the replies.
    Coordinator(&'static str),
    /// No block of the pool gave a signature.
    Exhausted,
}

fn replies<E: core::fmt::Debug>(set: &[usize], r: harness::meter::Replies<E>) -> Result<Vec<Vec<u8>>, Fail> {
    all(r).map_err(|(place, why)| Fail::Party(set[place], format!("{why:?}")))
}

/// The replies in one string, once each has its length, since a long reply beside a short one moves the others' places.
fn joined(set: &[usize], list: &[Vec<u8>], len: usize) -> Result<Vec<u8>, Fail> {
    match list.iter().position(|r| r.len() != len) {
        Some(place) => Err(Fail::Party(set[place], "a reply of another length".into())),
        None => Ok(list.concat()),
    }
}

/// The coins of a pool as a dealer makes them in place of the engine: E of each attempt, each signer's shares by place,
/// and the key, chain and far that they name.
pub struct Dealt {
    pub values: Vec<Fp>,
    pub shares: Vec<Vec<Coin>>,
    pub group: [u8; 64],
    pub chain: usize,
    pub far: u64,
    pub name: Option<glaze::centred::Name>,
}

impl Drop for Dealt {
    fn drop(&mut self) {
        zeroize::Zeroize::zeroize(&mut self.values);
    }
}

/// Deals the coins of count attempts among the signers of a group. Each attempt has a MAC key of its own in F_(P^3), as
/// a row of the engine has, and MACs on E and on each mu.
pub fn deal_coins(seed: &[u8; 32], g: &Group, count: usize) -> Dealt {
    let (t, chain) = (g.row().signers, g.row().chain);
    let far = comb::far(g.derived().level, g.derived().window);
    let mut d = Draw::new("glaze/coins", &[seed]);
    let mut values = Vec::with_capacity(count);
    let mut shares: Vec<Vec<Coin>> = (0..t).map(|_| Vec::with_capacity(count)).collect();
    for k in 0..count {
        let e = Fp::new(comb::exponential(&mut d, chain, far));
        let mu: [Fp; 4] = core::array::from_fn(|_| Fp::new(d.below(P)));
        let key: link::F3 = core::array::from_fn(|_| Fp::new(d.below(P)));
        for own in shares.iter_mut() {
            own.push(Coin { e: Fp::ZERO, mu: [Fp::ZERO; 4], key: [Fp::ZERO; 3], macs: [[Fp::ZERO; 3]; 5] });
        }
        let mut share = |x: Fp, place: &dyn Fn(&mut Coin) -> &mut Fp| {
            let parts = zeroize::Zeroizing::new(comb::share(&mut d, x.to_u64(), t));
            for i in 0..t {
                *place(&mut shares[i][k]) = Fp::new(parts[i]);
            }
        };
        share(e, &|c| &mut c.e);
        for j in 0..4 {
            share(mu[j], &|c| &mut c.mu[j]);
        }
        for y in 0..3 {
            share(key[y], &|c| &mut c.key[y]);
        }
        for v in 0..5 {
            let x = if v == 0 { e } else { mu[v - 1] };
            for y in 0..3 {
                share(key[y] * x, &|c| &mut c.macs[v][y]);
            }
        }
        values.push(e);
    }
    Dealt { values, shares, group: session::group_digest(g), chain, far, name: g.name() }
}

/// A copy of coins, which only their maker can take.
pub fn copy_coins(coins: &[Coin]) -> Vec<Coin> {
    coins.iter().map(|c| Coin { e: c.e, mu: c.mu, key: c.key, macs: c.macs }).collect()
}

impl Dealt {
    /// The coins of the signer at this place, for a pool and a set.
    pub fn coins(&self, pool: [u8; 32], set: &[usize], place: usize) -> Coins {
        let own = copy_coins(&self.shares[place]);
        Coins::new(pool, set.to_vec(), set[place], self.group, self.chain, self.far, self.name, own)
    }
}

/// A pool for the online part: its id and number of blocks.
pub struct Prepared {
    pub id: [u8; 32],
    pub blocks: usize,
}

/// The offline part: a pool of the given number of blocks for the signer set, with dealt coins. The calls that sign
/// commit its blocks.
pub fn prepare(
    meter: &mut Meter,
    g: &Arc<Group>,
    signers: &mut [Signer],
    set: &[usize],
    blocks: usize,
    seeds: Seeds,
    pool: u64,
) -> Result<Prepared, Fail> {
    prepare_changed(meter, g, signers, set, blocks, seeds, pool, &|_| {})
}

/// The same, with a change of the dealt coins before the signers take them, for tests of the MAC check.
#[allow(clippy::too_many_arguments)]
pub fn prepare_changed(
    meter: &mut Meter,
    g: &Arc<Group>,
    signers: &mut [Signer],
    set: &[usize],
    blocks: usize,
    seeds: Seeds,
    pool: u64,
    change: &dyn Fn(&mut Dealt),
) -> Result<Prepared, Fail> {
    meter.begin(Phase::Offline);
    let id: [u8; 32] = ct::open(seeds.get("pool-id", 0, pool));
    let mut coins = deal_coins(&seeds.get("coins", 0, pool), g, blocks * g.per_block());
    change(&mut coins);
    for (place, &party) in set.iter().enumerate() {
        signers[party].take_coins(coins.coins(id, set, place));
    }
    pool_rounds(meter, signers, set, id, blocks, seeds, pool)
}

/// A change of the dealt coins that moves each E to the middle of the window, with its MAC, so that each attempt passes.
pub fn into_window(coins: &mut Dealt) {
    let middle = Fp::new(coins.far) - Fp::new(P / 2);
    for k in 0..coins.values.len() {
        let delta = middle - coins.values[k];
        let key = coins.shares.iter().fold([Fp::ZERO; 3], |sum, s| link::add(sum, s[k].key));
        let first = &mut coins.shares[0][k];
        first.e += delta;
        first.macs[0] = link::add(first.macs[0], link::scale(key, delta));
        coins.values[k] = middle;
    }
}

/// The pool's rounds on coins that each signer holds already: roots and commitments, their echo, the toss and each
/// signer's shares of the links, the opened links and the check's toss, the commitments to the MAC check shares, and
/// their openings.
pub fn pool_rounds(
    meter: &mut Meter,
    signers: &mut [Signer],
    set: &[usize],
    id: [u8; 32],
    blocks: usize,
    seeds: Seeds,
    pool: u64,
) -> Result<Prepared, Fail> {
    let t = set.len();
    let mut req = id.to_vec();
    req.extend_from_slice(&(t as u16).to_le_bytes());
    for &p in set {
        req.extend_from_slice(&(p as u16).to_le_bytes());
    }
    req.extend_from_slice(&(blocks as u16).to_le_bytes());
    let first = replies(
        set,
        meter.round(set, signers, To::All(&req), |i, s, m| s.pool_start(m, &seeds.get("pool", i, pool))),
    )?;
    let secrets = replies(
        set,
        meter.round(set, signers, To::All(&joined(set, &first, 192)?), |_, s, m| s.pool_echo(m)),
    )?;
    let shares = replies(
        set,
        meter.round(set, signers, To::All(&joined(set, &secrets, 32)?), |_, s, m| s.pool_toss(m)),
    )?;
    let refs: Vec<&[u8]> = shares.iter().map(|r| &r[..]).collect();
    let count = shares.first().map(|r| r.len() / (4 * session::FP_BYTES)).unwrap_or(0);
    let links = meter.coordinator(|| session::sum_links(count, &refs)).ok_or(Fail::Coordinator("links"))?;
    let checks = replies(set, meter.round(set, signers, To::All(&links), |_, s, m| s.pool_link(m)))?;
    let commits = replies(
        set,
        meter.round(set, signers, To::All(&joined(set, &checks, 32)?), |i, s, m| {
            s.pool_check(m, &seeds.get("check", i, pool))
        }),
    )?;
    let openings = replies(
        set,
        meter.round(set, signers, To::All(&joined(set, &commits, 64)?), |_, s, m| s.pool_settle(m)),
    )?;
    let done = meter.deliver(set, signers, To::All(&joined(set, &openings, 50)?), |_, s, m| s.pool_ready(m));
    all(done).map_err(|(place, why)| Fail::Party(set[place], format!("{why:?}")))?;
    Ok(Prepared { id, blocks })
}

/// The online part: blocks in order until one gives a signature that the stock verifiers accept.
#[allow(clippy::too_many_arguments)]
pub fn sign(
    meter: &mut Meter,
    g: &Arc<Group>,
    signers: &mut [Signer],
    set: &[usize],
    pre: &Prepared,
    next: &mut usize,
    message: &[u8],
    seeds: Seeds,
    pool: u64,
) -> Result<Vec<u8>, Fail> {
    sign_counting(meter, g, signers, set, pre, next, message, seeds, pool, &mut Counts::default())
}

/// Blocks used, attempts made and attempts that passed the joint test, over the calls of sign_counting.
#[derive(Clone, Default)]
pub struct Counts {
    pub blocks: u64,
    pub attempts: u64,
    pub passes: u64,
    /// Signatures, as sign_all counts them.
    pub signed: u64,
    /// The last message of sign_all that was signed, and its signature.
    pub last: (Vec<u8>, Vec<u8>),
    /// Rounds, bytes sent and bytes received of the first pool of sign_all, at the busiest party.
    pub pool: [u64; 3],
    /// Commits that count as offline.
    pub ahead: u64,
    /// All work up to the first ready pool with its count of blocks, and the blocks taken from spare pools.
    pub made: (Tally, usize),
    pub spare: u64,
    /// Set by benchmarks: so many blocks are committed before each message, and a Commit for which a message waits
    /// counts as online. With none, each Commit counts as offline.
    pub stock: usize,
    /// The replies to Commit of the blocks in stock, from the next block on.
    ready: VecDeque<Vec<Vec<u8>>>,
    /// Whether a message waits for its signature.
    waiting: bool,
}

/// The same, adding the attempts and passes to counts.
#[allow(clippy::too_many_arguments)]
pub fn sign_counting(
    meter: &mut Meter,
    g: &Arc<Group>,
    signers: &mut [Signer],
    set: &[usize],
    pre: &Prepared,
    next: &mut usize,
    message: &[u8],
    seeds: Seeds,
    pool: u64,
    counts: &mut Counts,
) -> Result<Vec<u8>, Fail> {
    let t = set.len();
    let k_b = g.per_block();
    let commit = |meter: &mut Meter, signers: &mut [Signer], b: usize, phase| {
        meter.begin(phase);
        let req = [&pre.id[..], &(b as u16).to_le_bytes()].concat();
        let step =
            |i, s: &mut Signer, m: &[u8]| s.commit(m, &seeds.get("commit", i, pool * 65536 + b as u64));
        replies(set, meter.round(set, signers, To::All(&req), step))
    };
    while !counts.waiting && counts.ready.len() < counts.stock.min(pre.blocks - *next) {
        let made = commit(meter, signers, *next + counts.ready.len(), Phase::Offline)?;
        counts.ready.push_back(made);
        counts.ahead += 1;
    }
    counts.waiting = counts.stock > 0;
    while *next < pre.blocks {
        let b = *next;
        *next += 1;
        counts.blocks += 1;
        counts.ahead += (counts.stock == 0) as u64;
        let committed = match counts.ready.pop_front() {
            Some(made) => made,
            None => commit(meter, signers, b, if counts.waiting { Phase::Online } else { Phase::Offline })?,
        };
        meter.begin(Phase::Online);
        // The coordinator refuses replies of another length, which a network may have altered.
        if let Some(place) = committed.iter().position(|r| r.len() != 64 + g.cells_bytes() * k_b) {
            return Err(Fail::Party(set[place], "a commitment of another length".into()));
        }
        let cms: Vec<&[u8]> = committed.iter().map(|r| &r[..64]).collect();
        let padded: Vec<&[u8]> = committed.iter().map(|r| &r[64..]).collect();
        let sums = meter.coordinator(|| session::sum_cells(g, &padded)).ok_or(Fail::Coordinator("cells"))?;
        let mut req = pre.id.to_vec();
        req.extend_from_slice(&(b as u16).to_le_bytes());
        req.extend_from_slice(&(message.len() as u32).to_le_bytes());
        req.extend_from_slice(message);
        for c in &cms {
            req.extend_from_slice(c);
        }
        req.extend_from_slice(&sums);
        let pads = replies(set, meter.round(set, signers, To::All(&req), |_, s, m| s.reveal(m, message)))?;
        let mut req = pre.id.to_vec();
        req.extend_from_slice(&(b as u16).to_le_bytes());
        req.extend_from_slice(&joined(set, &pads, 32)?);
        let scores = replies(
            set,
            meter.round(set, signers, To::All(&req), |i, s, m| {
                s.score(m, &seeds.get("score", i, pool * 65536 + b as u64))
            }),
        )?;
        if let Some(place) = scores.iter().position(|r| r.len() != session::FP_BYTES * k_b) {
            return Err(Fail::Party(set[place], "scores of another length".into()));
        }
        // The coordinator steers each attempt as the parties did, and names the first whose sum lies in the window.
        let named = meter.coordinator(|| -> Result<Option<(usize, steer::Pick, Vec<Fp>)>, Fail> {
            let seeds: Vec<[u8; 32]> = pads
                .iter()
                .map(|p| p[..].try_into().map_err(|_| Fail::Coordinator("pad")))
                .collect::<Result<_, _>>()?;
            let opened =
                session::open_sums(g, &pre.id, set, b, &sums, &seeds).ok_or(Fail::Coordinator("sums"))?;
            let mu = glaze::fips::mu(g.public(), message);
            for k in 0..k_b {
                let mut sent = Vec::with_capacity(t);
                for s in &scores {
                    let mut a = [0u8; 8];
                    a[..6].copy_from_slice(&s[6 * k..6 * k + 6]);
                    sent.push(Fp::from_canonical(u64::from_le_bytes(a)).ok_or(Fail::Coordinator("score"))?);
                }
                if !session::in_window(g, &sent) {
                    continue;
                }
                if let Some(pick) = steer::steer(g.steering(), &mu, &opened[k], t) {
                    return Ok(Some((k, *pick, sent)));
                }
            }
            Ok(None)
        })?;
        let Some((k, pick, sent)) = named else {
            meter.attempts(k_b as u64, 0);
            counts.attempts += k_b as u64;
            // The callers retire a block with no pass, so that its nonces do not stay.
            for &i in set {
                signers[i].retire(b).map_err(|why| Fail::Party(i, format!("{why:?}")))?;
            }
            continue;
        };
        meter.attempts(k as u64 + 1, 1);
        counts.attempts += k as u64 + 1;
        counts.passes += 1;
        let mut req = pre.id.to_vec();
        req.extend_from_slice(&(b as u16).to_le_bytes());
        req.extend_from_slice(&(k as u16).to_le_bytes());
        for x in &sent {
            req.extend_from_slice(&x.to_u64().to_le_bytes()[..6]);
        }
        let proofs = replies(set, meter.round(set, signers, To::All(&req), |_, s, m| s.prove(m)))?;
        // Each signer gets the others' proofs.
        let mut each = Vec::with_capacity(t);
        for place in 0..t {
            let mut req = pre.id.to_vec();
            req.extend_from_slice(&(b as u16).to_le_bytes());
            for (l, p) in proofs.iter().enumerate() {
                if l != place {
                    req.extend_from_slice(&(p.len() as u32).to_le_bytes());
                    req.extend_from_slice(p);
                }
            }
            each.push(req);
        }
        let responses = replies(set, meter.round(set, signers, To::Each(&each), |_, s, m| s.answer(m)))?;
        let refs: Vec<&[u8]> = responses.iter().map(|r| &r[..]).collect();
        if let Some(sig) = meter.coordinator(|| session::combine(g, &pick, &refs)) {
            counts.waiting = false;
            return Ok(sig);
        }
    }
    Err(Fail::Exhausted)
}

/// A whole signature at T of T: deal, pool, sign. Returns the signature or why it failed.
pub fn whole(meter: &mut Meter, t: usize, blocks: usize, seeds: Seeds) -> Result<(Vec<u8>, Vec<u8>), Fail> {
    let row = glaze::params::row(t, t).ok_or(Fail::Coordinator("no row"))?;
    whole_row(meter, row, blocks, seeds, &|_| {}, &|_| {})
}

/// A short run for tests of refusals: three blocks of two attempts, each of which passes the window, with a change of
/// the signers and one of the coins.
pub fn short(
    meter: &mut Meter,
    row: Row,
    seeds: Seeds,
    cheat: &dyn Fn(&mut [Signer]),
    change: &dyn Fn(&mut Dealt),
) -> Result<(Vec<u8>, Vec<u8>), Fail> {
    whole_row(meter, Row { per_block: 2, ..row }, 3, seeds, cheat, &|coins| {
        into_window(coins);
        change(coins);
    })
}

/// A whole signature on a dealt key for a row with T = T' = N, in the row's format: deal, pool, sign, and check with
/// the stock verifiers.
pub fn whole_row(
    meter: &mut Meter,
    row: Row,
    blocks: usize,
    seeds: Seeds,
    cheat: &dyn Fn(&mut [Signer]),
    change: &dyn Fn(&mut Dealt),
) -> Result<(Vec<u8>, Vec<u8>), Fail> {
    let t = row.t;
    let (group, keys) = (0..8)
        .find_map(|s| {
            dealer::any::deal_for(row, glaze_proof::Params::level192(), &seeds.get("deal", 0, s)).ok()
        })
        .ok_or(Fail::Coordinator("no key passed its check"))?;
    let mut signers: Vec<Signer> = keys.into_iter().map(|k| Signer::new(group.clone(), k)).collect();
    cheat(&mut signers);
    let set: Vec<usize> = (0..t).collect();
    let pre = prepare_changed(meter, &group, &mut signers, &set, blocks, seeds, 0, change)?;
    let mut next = 0;
    let msg = b"a message".to_vec();
    let sig = sign(meter, &group, &mut signers, &set, &pre, &mut next, &msg, seeds, 0)?;
    harness::stock::assert_verifies(&group.public().pk, &[], &msg, &sig);
    Ok((group.public().pk.clone(), sig))
}

/// A maker of ready pools, with the arguments of prepare.
pub type Maker =
    fn(&mut Meter, &Arc<Group>, &mut [Signer], &[usize], usize, Seeds, u64) -> Result<Prepared, Fail>;

/// What a run of sign_all makes.
#[derive(Clone, Copy)]
pub enum Plan {
    /// One signature, on pools of so many blocks, with one block committed ahead.
    First(usize),
    /// The signatures of one pool of so many blocks, with this stock of committed blocks. A block gives one signature
    /// at most, and the pool is used up. A message that outlasts it goes on with a spare pool.
    Whole(usize, usize),
}

/// The most blocks of a spare pool. It is made beside the meter, and priced charges its used blocks.
pub const SPARE: usize = 6;

impl Counts {
    /// Whether a message waits for its signature.
    pub fn waits(&self) -> bool {
        self.waiting
    }
}

/// Signs by the plan. Pools count as offline, since a second signer can hold a spare one (section 11 of specs/glaze.md).
pub fn sign_all(
    m: &mut Meter,
    group: &Arc<Group>,
    signers: &mut [Signer],
    set: &[usize],
    (make, plan): (Maker, Plan),
    seeds: Seeds,
) -> Counts {
    let (blocks, stock, most) = match plan {
        Plan::First(blocks) => (blocks, 1, 1),
        Plan::Whole(blocks, stock) => (blocks, stock, u64::MAX),
    };
    let (mut counts, mut ended) = (Counts { stock, ..Counts::default() }, 0);
    let mut beside = Meter::new(m.of(Phase::Offline).sent.len());
    for pool in 0.. {
        if counts.signed > 0 && !counts.waiting {
            break;
        }
        let (was, spare) = (m.of(Phase::Offline).clone(), counts.waiting && most > 1);
        let (meter, size) = if spare { (&mut beside, blocks.min(SPARE)) } else { (&mut *m, blocks) };
        // An honest session of the engine ends early by chance. It counts, and enters the price, unless it is a spare one.
        let made = make(meter, group, signers, set, size, seeds, pool);
        ended += made.is_err() as usize;
        assert!(ended < 3, "{:?}", made.err());
        let Ok(pre) = made else { continue };
        ended = 0;
        if counts.pool[0] == 0 {
            let most = |now: &[u64], was: &[u64]| now.iter().zip(was).map(|(a, b)| a - b).max().unwrap_or(0);
            let now = m.of(Phase::Offline);
            counts.pool =
                [now.rounds - was.rounds, most(&now.sent, &was.sent), most(&now.received, &was.received)];
            counts.made = (now.clone(), blocks);
        }
        let mut next = 0;
        while next < pre.blocks && counts.signed < most && (counts.waiting || !spare) {
            let msg = format!("message {}", counts.signed).into_bytes();
            match sign_counting(m, group, signers, set, &pre, &mut next, &msg, seeds, pool, &mut counts) {
                Ok(sig) => {
                    m.signed_stock(&group.public().pk, &[], &msg, &sig);
                    counts.signed += 1;
                    counts.last = (msg, sig);
                }
                Err(Fail::Exhausted) => {}
                Err(why) => panic!("{why:?}"),
            }
        }
        counts.spare += if spare { next as u64 } else { 0 };
    }
    counts
}

/// The offline work of a run, with each block of a spare pool at the price of a block of the first pool.
pub fn priced(m: &Meter, c: &Counts) -> Tally {
    let (mut x, (pool, share)) =
        (m.of(Phase::Offline).clone(), (&c.made.0, c.spare as f64 / c.made.1 as f64));
    let part = |bytes: u64| (share * bytes as f64).round() as u64;
    for i in 0..x.sent.len() {
        x.sent[i] += part(pool.sent[i]);
        x.received[i] += part(pool.received[i]);
        x.cpu[i] += share * pool.cpu[i];
    }
    x.coordinator_sent += part(pool.coordinator_sent);
    x.coordinator_cpu += share * pool.coordinator_cpu;
    x.wall += share * pool.wall;
    x
}

/// The rows of runs on whole pools. Those that hold offline work take it from priced, and those on rounds ahead and on
/// a first signature are left out.
pub fn long_rows(
    design: &str,
    setting: &Setting,
    meters: &[Meter],
    counts: &[(&Counts, u64)],
) -> Vec<harness::Row> {
    let mut rows = harness::bench::rows(design, setting, meters);
    rows.retain(|r| r.what != "rounds-offline" && !r.what.ends_with("-first"));
    let none = Tally { sent: vec![0; 256], received: vec![0; 256], cpu: vec![0.0; 256], ..Tally::default() };
    for (bytes, time, later) in [("-later", "", true), ("-offline", "-offline", false)] {
        let over = |total: &dyn Fn(&Tally, &Tally) -> f64| -> Vec<(f64, u64)> {
            let online = |m: &'_ Meter| if later { m.of(Phase::Online).clone() } else { none.clone() };
            meters.iter().zip(counts).map(|(m, c)| (total(&priced(m, c.0), &online(m)), c.1)).collect()
        };
        let top = |a: &[u64], b: &[u64]| a.iter().zip(b).map(|(a, b)| a + b).max().unwrap_or(0) as f64;
        let busy = |a: &Tally, b: &Tally| -> Vec<f64> {
            (0..a.cpu.len()).filter(|&i| a.busy[i] > 0).map(|i| a.cpu[i] + b.cpu[i]).collect()
        };
        let mean =
            |what: &str, f| harness::Row::mean(design, setting, &format!("{what}{bytes}"), "B", &over(f));
        let median =
            |what: &str, f| harness::Row::median(design, setting, &format!("{what}{time}"), &over(f));
        for row in [
            mean("bytes", &|a, b| top(&a.sent, &b.sent)),
            mean("in-bytes", &|a, b| top(&a.received, &b.received)),
            mean("coordinator-bytes", &|a, b| (a.coordinator_sent + b.coordinator_sent) as f64),
            median("cpu-party", &|a, b| busy(a, b).into_iter().fold(0.0, f64::max)),
            median("cpu-party-mean", &|a, b| busy(a, b).iter().sum::<f64>() / busy(a, b).len() as f64),
            median("cpu-coordinator", &|a, b| a.coordinator_cpu + b.coordinator_cpu),
            median("wall", &|a, b| a.wall + b.wall),
        ] {
            let at = rows.iter().position(|r| r.what == row.what).expect("a row of the harness");
            rows[at] = row;
        }
    }
    rows
}

/// The bytes of a ready pool in a signer's memory, with a stock of committed blocks. Heads of vectors are left out.
/// A host with a spare pool holds up to twice as much.
pub fn pool_bytes(g: &Group, blocks: usize, stock: usize) -> usize {
    let (attempts, l, k) = (blocks * g.per_block(), g.row().format.l(), g.row().format.k());
    // Direction, its rounding, two indices, the coin, the salt and the link.
    let fixed = 257 * (16 + 8) + 16 + size_of::<Coin>() + g.proof().salt_bytes + 4 * 8;
    // The latent, the nonce and its cells.
    let drawn = 257 * 16 + 24 + (l + k) * 256 * 8 + k * 256 * 2;
    let tree = 64 * (2 * (blocks + attempts).next_power_of_two() - 1);
    let committed = stock.min(blocks) * (g.per_block() * drawn + 32 + 64);
    attempts * fixed + blocks * (32 + 64) + tree + 3 * 64 * g.row().signers + committed
}

/// Which message a test alters: its phase, the number of the round within the run's rounds of that phase and step,
/// the party, and the direction.
#[derive(Clone, Copy, Debug)]
pub struct Target {
    pub phase: Phase,
    pub step: usize,
    pub occurrence: usize,
    pub party: usize,
    pub from_party: bool,
}

/// Installs a change of one message.
pub fn alter(meter: &mut Meter, target: Target, change: impl Fn(Vec<u8>) -> Vec<u8> + 'static) {
    let mut seen = std::collections::HashMap::new();
    meter.tamper(move |hop, bytes| {
        let key = (hop.phase as u8, hop.step, hop.party, hop.from_party);
        let n = seen.entry(key).or_insert(0usize);
        let here = *n;
        *n += 1;
        if hop.phase == target.phase
            && hop.step == target.step
            && hop.party == target.party
            && hop.from_party == target.from_party
            && here == target.occurrence
        {
            Some(change(bytes))
        } else {
            Some(bytes)
        }
    });
}

/// A key budget for rime-wider's big keys, in thousandths of rho^2: the piece's variance alpha and the noise of each
/// group size from 1 to N - T. These are the rows of Table 3a of proofs/glaze.md (code/calc/variants/glaze_key.out), the
/// same on both formats in units of each format's rho^2. From 13 of 19 on they leave 1/100 for the noise of u_0.
pub fn budget(t: usize, n: usize) -> Option<(u64, &'static [u64])> {
    match (t, n) {
        (5, 7) => Some((3703, &[11_530, 6393])),
        (6, 9) => Some((4836, &[38_700, 11_950, 21_370])),
        (7, 10) => Some((5026, &[20_090, 15_130, 19_520])),
        (8, 12) => Some((6701, &[48_300, 23_830, 69_040, 27_440])),
        (9, 13) => Some((6746, &[30_420, 28_650, 60_750, 28_860])),
        (11, 15) => Some((6828, &[22_730, 34_700, 56_030, 30_060])),
        (13, 19) => Some((10_170, &[56_250, 73_440, 300_400, 244_000, 184_300, 65_510])),
        (14, 20) => Some((10_210, &[47_940, 80_720, 276_500, 253_500, 183_300, 65_950])),
        (17, 25) => {
            Some((13_630, &[87_200, 144_800, 927_600, 986_800, 1_347_000, 917_800, 433_200, 115_500]))
        }
        _ => None,
    }
}

/// The numbers of rime-wider's big deal for a row.
pub fn spec(row: &Row) -> Result<big::Spec, String> {
    let (alpha, noise) = budget(row.t, row.n).ok_or("no budget")?;
    let square = |w: i64| ((w * w) as u64, 1_000_000u64);
    Ok(big::Spec {
        set: if row.format == glaze::params::Format::MlDsa87 { 87 } else { 65 },
        t: row.t as u16,
        n: row.n as u16,
        rho2: [square(row.widths[0]), square(row.widths[1])],
        alpha: (alpha, 1000),
        noise: noise.iter().map(|&v| (v, 1000)).collect(),
        recentre: row.recentred().then_some((100, 1)),
    })
}

/// The key check on the rest of every party in every signer set of each row's size, as the dealer of the specification
/// runs it before it hands out a key. threads share the sets.
pub fn check_every_set(rows: &[Row], seed: u8, threads: usize) -> Result<(), String> {
    for row in rows {
        let (spec, derived) = (spec(row)?, glaze::params::derive(row));
        let sets = (0u64..1 << row.n).filter(|s| s.count_ones() as usize == row.signers);
        let members = |s: u64| (0..row.n as u16).filter(move |i| (s >> i) & 1 == 1).map(move |i| (i + 1, s));
        let asked: Vec<(u16, u64)> = sets.flat_map(members).collect();
        let part = |asked: &[(u16, u64)]| -> Result<(), String> {
            let dealt = big::deal(&spec, &[seed; 64], asked).map_err(|e| format!("deal {e:?}"))?;
            for (party, s, _, x, scale) in dealt.rests {
                glaze::key::passes(row, &derived, &glaze::key::Rest { x, scale })
                    .map_err(|e| format!("set {s:b}, party {party}: {e:?}"))?;
            }
            Ok(())
        };
        let size = asked.len().div_ceil(threads).min(512);
        for wave in asked.chunks(size * threads) {
            std::thread::scope(|scope| {
                let handles: Vec<_> = wave.chunks(size).map(|c| scope.spawn(|| part(c))).collect();
                handles.into_iter().try_for_each(|h| h.join().expect("a thread of the check"))
            })?;
        }
    }
    Ok(())
}

/// A key of T of N from rime-wider's big deal, and the keys of the row's first T' parties, whose rests pass the key
/// check. threads share the dealing.
pub fn big_key(row: Row, seed: u8, threads: usize) -> Result<(Arc<Group>, Vec<Key>), String> {
    big_keys(&[row], seed, threads)?.pop().ok_or_else(|| "no key".to_string())
}

/// The same for several rows of one key (one T of N and format, several numbers of signers): one dealing, and for each
/// row the group and the keys of its first T' parties. The pair keys come from a stream of their own, apart from every
/// group's noise.
#[allow(clippy::type_complexity)]
pub fn big_keys(rows: &[Row], seed: u8, threads: usize) -> Result<Vec<(Arc<Group>, Vec<Key>)>, String> {
    let (dealt, members) = big_members(rows, &[seed; 64], &[seed], threads)?;
    let centre = if dealt.u0.is_empty() { None } else { Some(dealt.u0.clone()) };
    let mut out = Vec::with_capacity(rows.len());
    for (row, members) in rows.iter().zip(members) {
        let public = glaze::fips::Public::from_parts(row.format, dealt.rho, &dealt.t1, &dealt.t0);
        out.push(
            dealer::any::assemble(*row, glaze_proof::Params::level192(), public, centre.clone(), members)
                .map_err(|e| format!("{e:?}"))?,
        );
    }
    Ok(out)
}

/// The big deal, and for each row the members among its first T' parties.
fn big_members(
    rows: &[Row],
    key_seed: &[u8; 64],
    pair_seed: &[u8],
    threads: usize,
) -> Result<(big::Dealt, Vec<Vec<dealer::Member>>), String> {
    let first = rows.first().ok_or("no row")?;
    let (spec, n) = (spec(first)?, first.n);
    let mask = |r: &Row| (1u64 << r.signers) - 1;
    let mut asked: Vec<(u16, u64)> =
        rows.iter().flat_map(|r| (0..r.signers as u16).map(move |i| (i + 1, mask(r)))).collect();
    let mut seen = std::collections::HashSet::new();
    asked.retain(|x| seen.insert(*x));
    let parts: Vec<_> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..threads)
            .map(|from| {
                let (spec, asked) = (&spec, &asked);
                scope.spawn(move || big::partial(spec, key_seed, asked, from, threads))
            })
            .collect();
        handles.into_iter().map(|h| h.join().expect("a thread of the dealing")).collect()
    });
    let parts: Vec<_> = parts.into_iter().collect::<Result<_, _>>().map_err(|e| format!("partial {e:?}"))?;
    let dealt = big::finish(&spec, key_seed, &asked, parts).map_err(|e| format!("finish {e:?}"))?;
    let pair = |i: usize, j: usize| {
        let (a, b) = (i.min(j) as u64, i.max(j) as u64);
        Draw::new("glaze/test-pairs", &[pair_seed, &a.to_le_bytes(), &b.to_le_bytes()]).key()
    };
    let mut out = Vec::with_capacity(rows.len());
    for row in rows {
        let mut members = Vec::with_capacity(row.signers);
        for id in 0..row.signers {
            let (_, _, share, rest, scale) = dealt
                .rests
                .iter()
                .find(|r| r.0 == id as u16 + 1 && r.1 == mask(row))
                .ok_or("a member's rest is missing")?;
            let pairs = (0..n).map(|j| pair(id, j)).collect();
            members.push(dealer::Member {
                id,
                share: share.clone(),
                rest: rest.clone(),
                scale: *scale,
                pairs,
            });
        }
        out.push(members);
    }
    Ok((dealt, out))
}

/// A true file for the seed of A that has 32 bytes of value 1.
pub const REDUCED: &[u8] = include_bytes!("../../../../../specs/reference/glaze-centred-reduced.bin");

/// A dealt key with a list of rows, whose listed sets are the first T' parties for each size.
pub struct Listed {
    pub list: List,
    format: Format,
    rho: [u8; 32],
    key: Vec<[i64; 256]>,
    centre: Option<Vec<[i64; 256]>>,
    members: Vec<Vec<dealer::Member>>,
}

impl Listed {
    /// Deals the key, and checks each listed set at each row of its size.
    pub fn deal(numbers: &[u8], seed: u8, threads: usize) -> Result<Listed, String> {
        Listed::deal_from(numbers, &[seed; 32], &[seed, 1], threads)
    }

    /// The same from a seed of 32 bytes, and for N > T another one for the pair keys.
    pub fn deal_from(
        numbers: &[u8],
        seed: &[u8; 32],
        pairs: &[u8],
        threads: usize,
    ) -> Result<Listed, String> {
        let rows: Vec<Row> =
            numbers.iter().map(|&x| list::row(x).ok_or("no row")).collect::<Result<_, _>>()?;
        let mut sets: Vec<u32> = rows.iter().map(|r| (1 << r.signers) - 1).collect();
        sets.sort();
        sets.dedup();
        let list = List::new(&rows[0], numbers, &sets).ok_or("no list")?;
        let (rho, centre, members) = if rows[0].t == rows[0].n {
            let proof = glaze_proof::Params::level192();
            let (public, all) = dealer::deal_listed(&list, proof, seed).map_err(|e| format!("{e:?}"))?;
            let member = |e: &list::Entry| dealer::Member {
                id: e.id,
                share: e.share.clone(),
                rest: e.rest.clone(),
                scale: e.scale,
                pairs: e.pairs.clone(),
            };
            (public.rho, None, all.iter().map(|row| row.iter().map(member).collect()).collect())
        } else {
            let mut wide = [0; 64];
            list.seed(seed, &mut wide);
            let (dealt, members) = big_members(&rows, &wide, pairs, threads)?;
            (dealt.rho, Some(dealt.u0.clone()).filter(|u| !u.is_empty()), members)
        };
        let first: &Vec<dealer::Member> = &members[0];
        let key = (0..first[0].share.len())
            .map(|j| {
                core::array::from_fn(|i| {
                    let sum: i64 = first.iter().map(|m| m.share[j][i]).sum();
                    sum / first[0].scale - centre.as_ref().map_or(0, |u| u[j][i])
                })
            })
            .collect();
        let listed = Listed { list, format: rows[0].format, rho, key, centre, members };
        numbers.iter().try_for_each(|&x| listed.entries(x).map(drop))?;
        Ok(listed)
    }

    /// The same key under the matrix of the file REDUCED, so that a test needs no maker. No real key chooses its seed.
    pub fn under_reduced(self) -> Listed {
        Listed { rho: [1; 32], ..self }
    }

    pub fn public(&self) -> glaze::fips::Public {
        glaze::fips::Public::of_key(self.format, self.rho, &self.key)
    }

    pub fn entries(&self, number: u8) -> Result<Vec<list::Entry>, String> {
        let at = self.list.rows().iter().position(|&x| x == number).ok_or("not listed")?;
        dealer::entries(&self.list, number, &self.public(), self.centre.as_deref(), &self.members[at])
            .map_err(|e| format!("{e:?}"))
    }

    /// The keys that the parties load for a row.
    pub fn keys(&self, number: u8) -> Vec<Key> {
        let g = session::key_name(&self.public());
        let load = |e| list::load(&g, &self.list, e).expect("an entry loads");
        self.entries(number).expect("entries").into_iter().map(load).collect()
    }

    /// The group of a row, with this file on a centred row.
    pub fn group(&self, number: u8, file: Option<(&[u8], Option<Passed>)>) -> Result<Group, String> {
        let install = |(bytes, kept)| centred::install(&self.public(), &self.list, number, bytes, kept);
        let installed = file.map(install).transpose().map_err(|e| format!("{e:?}"))?;
        let proof = glaze_proof::Params::level192();
        let g = dealer::group_listed(number, proof, self.public(), self.centre.clone(), installed);
        Ok(Arc::into_inner(g.map_err(|e| format!("{e:?}"))?).expect("one owner"))
    }

    /// A pass that was not run, for tests that do not wait for the 4,096 trials.
    pub fn assumed(&self, number: u8, file: &[u8]) -> Option<Passed> {
        Some(Passed { row: number, bd: centred::digest(&self.rho, file), pd: [0; 64] })
    }
}
