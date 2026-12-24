//! Keys for tests and benchmarks: plans, key generation through the meter, and a dealer that draws all seeds.
use glaze_helped::key::{Group, Key, Store};
use glaze_helped::keygen::{KeyGen, Next, Relay};
use glaze_helped::pieces::{Held, Laws};
use glaze_helped::rows::{Kind, Plan, Row};
use glaze_helped::{Abort, keygen};
use harness::meter::all;
use harness::seed::Seeds;
use harness::{Meter, Phase, To};
use mldsa::ring;
use pingo::ramp::{GRID, SIZE};
use pingo::{hash, key};
use rayon::prelude::*;
use std::sync::Arc;

/// The lists of a row on consecutive numbers: teams of equal size with the rest in the last one, or pairs and then
/// the triangle.
pub fn lists(row: &Row) -> Vec<u64> {
    let (n, count) = (row.base.n, row.lists());
    let each = if row.kind == Kind::Teams { n / count } else { 2 };
    let upto = |m: usize| (1u64 << if m == count { n } else { each * m }) - 1;
    (0..count).map(|m| upto(m + 1) ^ upto(m)).collect()
}

/// The plan of a row on these lists, for f + 1 approvers.
pub fn plan(row: &Row) -> Plan {
    Plan::new(row, row.base.f + 1, &lists(row)).expect("a plan")
}

/// Nine teams among 19 with one team of eight, so that the level 8 lies above T - f, with a signer set and its named set.
pub fn uneven() -> (Plan, Vec<usize>, Vec<usize>) {
    let row = glaze_helped::rows::find(Kind::Teams, false, 19, 9).expect("a row");
    let lists = [0xff, 3 << 8, 3 << 10, 3 << 12, 1 << 14, 1 << 15, 1 << 16, 1 << 17, 1 << 18];
    let named = vec![0, 8, 10, 12, 14, 15, 16, 17, 18];
    (Plan::new(&row, 7, &lists).expect("a plan"), [&[0, 1, 2, 3, 4], &named[1..]].concat(), named)
}

/// The members of a set, rising.
pub fn members(set: u64) -> Vec<usize> {
    (0..64).filter(|i| (set >> i) & 1 == 1).collect()
}

/// The signer set and the named active signers of pool number turn. Members of a team or a pair take turns, the
/// triangle leaves out one corner after the other, and the idle signers are the next other holders in cyclic order.
pub fn sets(plan: &Plan, turn: usize) -> (Vec<usize>, Vec<usize>) {
    let (row, mut active) = (plan.row(), 0u64);
    for (m, &list) in lists(row).iter().enumerate() {
        let all = members(list);
        let picked = 1 << all[turn % all.len()];
        active |= if row.kind == Kind::Triangle && m + 1 == row.lists() { list ^ picked } else { picked };
    }
    let others = members(plan.all() ^ active);
    let idle = row.base.t - active.count_ones() as usize;
    let set = (0..idle).fold(active, |s, a| s | 1 << others[(turn * idle + a) % others.len()]);
    (members(set), members(active))
}

/// The same for all pools of a run. On teams each idle seat goes to a holder with the fewest turns in the run.
pub fn turns(plan: &Plan, pools: usize) -> Vec<(Vec<usize>, Vec<usize>)> {
    let (row, mut all): (_, Vec<_>) = (plan.row(), (0..pools).map(|p| sets(plan, p)).collect());
    if row.kind != Kind::Teams {
        return all;
    }
    let mut count = vec![0; row.base.n];
    all.iter().flat_map(|x| &x.1).for_each(|&i| count[i] += 1);
    for (set, active) in &mut all {
        let mut others: Vec<_> = (0..row.base.n).filter(|i| !active.contains(i)).collect();
        others.sort_by_key(|&i| count[i]);
        others.truncate(row.base.t - row.base.active);
        others.iter().for_each(|&i| count[i] += 1);
        *set = members(others.iter().chain(&*active).map(|i| 1 << i).sum());
    }
    all
}

/// The keys of a pool, by place.
pub fn keys(stores: &[Store], set: &[usize], active: &[usize]) -> Vec<Arc<Key>> {
    let order = stores[0].group().places(set, active).expect("places");
    order.par_iter().map(|&i| Arc::new(stores[i].key(set, active).expect("a key for the set"))).collect()
}

/// What a run of key generation leaves: the group as a verifier reads it, the stores, and the public strings.
pub struct Made {
    pub group: Group,
    pub stores: Vec<Store>,
    pub description: Vec<u8>,
    pub record: Vec<u8>,
    pub certificate: Vec<u8>,
    /// What keygen::named reads from each party's string.
    pub named: Vec<(usize, [u8; 64], Vec<u8>)>,
    /// The string that each party wrote to disk.
    pub disks: Vec<Vec<u8>>,
}

/// One run of key generation. It notes what a party keeps on disk: description, certificate and its string.
pub fn make(meter: &mut Meter, plan: &Plan, seeds: Seeds, run: u64) -> Result<Made, String> {
    let row = &plan.row().base;
    let (text, everyone) = (|e| format!("{e:?}"), (0..row.n).collect::<Vec<_>>());
    let own: Vec<[u8; 64]> = (0..row.n).map(|i| seeds.get("party", i, 0)).collect();
    let keys: Vec<_> = own.iter().map(keygen::enrol).collect();
    let description = keygen::describe(plan, &keys).map_err(text)?;
    // Runs that fail on one meter count toward the key that passes.
    if meter.of(Phase::Keygen).begun == 0 {
        meter.begin(Phase::Keygen);
    }
    let mut relay = meter.coordinator(|| Relay::new(&description)).map_err(text)?;
    let moves = meter.round_by_value(&everyone, vec![(); row.n], To::All(&[]), |i, (), _| {
        KeyGen::start(&own[i], &keygen::digest(&description), i, &description, &seeds.get("run", i, run))
    });
    let silent = |e: (usize, harness::Silence<Abort>)| format!("{:?}", e.1);
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
    for _ in 0..3 {
        let replies = meter.coordinator(|| relay.round(&sent)).map_err(text)?;
        let moves =
            meter.round_by_value(&everyone, runs, To::Each(&replies), |_, k, m| match k.reply(m)? {
                Next::Send(k, out) => Ok((*k, out)),
                Next::Certify(..) => Err(Abort::Refused),
            });
        (runs, sent) = all(moves).map_err(silent)?.into_iter().unzip();
    }
    let replies = meter.coordinator(|| relay.round(&sent)).map_err(text)?;
    let moves = meter.round_by_value(&everyone, runs, To::Each(&replies), |_, k, m| match k.reply(m)? {
        Next::Certify(record, stored, out) => Ok(((record, stored), out)),
        Next::Send(..) => Err(Abort::Refused),
    });
    let (disks, sent): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
    let (record, replies) = (disks[0].0.clone(), meter.coordinator(|| relay.round(&sent)).map_err(text)?);
    let kept = disks[0].1.len();
    let named =
        disks.iter().map(|d| keygen::named(&description, &d.1).map_err(text)).collect::<Result<_, _>>()?;
    let strings = disks.iter().map(|d| d.1.to_vec()).collect();
    let done = meter.deliver_by_value(&everyone, disks, To::Each(&replies), |i, (record, stored), m| {
        keygen::load(&description, (&pingo::key::kid(&record), i), &stored, m)
    });
    let done = all(done).map_err(silent)?;
    let group = keygen::verify(&description, &done[0].group().kid, &record, &replies[0]).map_err(text)?;
    assert!(done.iter().all(|d| d.group().kid == group.kid), "all certified one key");
    let certificate = replies[0].clone();
    meter.store(description.len() + certificate.len() + kept);
    Ok(Made { group, stores: done, description, record, certificate, named, disks: strings })
}

/// A load of a string that is filed under its own head.
pub fn load(description: &[u8], stored: &[u8], certificate: &[u8]) -> Result<Store, Abort> {
    let (i, kid, _) = keygen::named(description, stored)?;
    keygen::load(description, (&kid, i), stored, certificate)
}

/// The stores of a dealt key, with the sum of all pieces. No key check has run: Store::key runs it on the sets in use.
pub fn deal(plan: &Plan, seed: &[u8; 64]) -> Result<(Vec<Store>, Vec<i64>), String> {
    let (row, groups) = (plan.row(), plan.seeded().unwrap());
    let draw = |what: &[u8]| hash::digest("pingo/helped-deal", &[seed, &plan.bytes(), what]);
    let (sid, salt, root) = (ct::open(draw(b"sid")), ct::open(draw(b"salt")), draw(b"seeds"));
    let one = |m: u32| hash::bytes::<32>("pingo/helped-deal-seed", &[&root, &m.to_le_bytes()]);
    let seeds: Vec<[u8; 32]> = (0..groups.len() as u32).into_par_iter().map(one).collect();
    let held = Held { sid: &sid, salt: &salt, groups: &groups, seeds: seeds.as_flattened() };
    let (laws, mut total, mut x) = (Laws::new(row), vec![0i64; SIZE], vec![[0; 256]; 11]);
    for (holders, _) in plan.pieces().unwrap() {
        if !laws.piece(plan, held, holders, &mut x) {
            return Err("a draw failed".into());
        }
        total.iter_mut().zip(x.as_flattened()).for_each(|(t, &y)| *t = t.wrapping_add(y as i64));
    }
    let grid = if row.stock { 0 } else { GRID };
    let rho: [u8; 32] = ct::open(draw(b"rho")[..32].try_into().unwrap());
    let low = |&x: &i64| ct::open((x & ((1 << GRID) - 1)) as u32);
    let steps: Vec<u32> = if row.stock { Vec::new() } else { total.iter().map(low).collect() };
    let whole = |p: &[i64]| core::array::from_fn(|i| ring::reduce_signed(p[i] >> grid));
    let t = pingo::keygen::image_of(&rho, &total.chunks(256).map(whole).collect::<Vec<_>>());
    ct::open_slice(&t);
    let did = keygen::digest(&plan.bytes());
    let record = key::record([&did, &sid, &[0; 64], &salt], &rho, &steps, &t);
    let group = Arc::new(Group::dealt(plan, &did, &record).map_err(|e| format!("record {e:?}"))?);
    let store = |i: usize| {
        let mine = groups.iter().zip(&seeds).filter(|(u, _)| (*u >> i) & 1 == 1);
        Store::dealt(group.clone(), i, mine.flat_map(|(_, s)| *s).collect()).expect("a store")
    };
    Ok(((0..row.base.n).into_par_iter().map(store).collect(), total))
}

/// The stores of the first generated key that passes its check.
pub fn generated(meter: &mut Meter, plan: &Plan, seeds: Seeds) -> Made {
    counted(meter, plan, seeds).0
}

/// The same, with the count of runs.
pub fn counted(meter: &mut Meter, plan: &Plan, seeds: Seeds) -> (Made, u64) {
    let one = |run| Some((make(meter, plan, seeds, run).ok()?, run + 1));
    (0..8).find_map(one).expect("a key passes its check")
}
