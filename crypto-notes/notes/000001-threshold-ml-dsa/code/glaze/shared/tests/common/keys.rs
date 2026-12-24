//! Keys for tests and benchmarks: key generation through the meter, and a dealer. The dealer draws all seeds, and
//! gives the keys of one signer set, whose rests are checked on that set's turns alone.
use harness::meter::all;
use harness::seed::Seeds;
use harness::{Meter, Phase, To};
use mldsa::ring;
use pingo::key::{Group, Key, Store, Turn};
use pingo::keygen::{KeyGen, Next, Relay};
use pingo::params::Row;
use pingo::ramp::{GRID, Noises, Ramp, SIZE};
use pingo::{Abort, bound, hash, key, keygen, ramp};
use rayon::prelude::*;
use std::sync::Arc;

/// What a run of key generation leaves: the group as a verifier reads it, the stores, and the public strings.
pub struct Made {
    pub group: Group,
    pub stores: Vec<Store>,
    pub description: Vec<u8>,
    pub record: Vec<u8>,
    pub certificate: Vec<u8>,
    /// What keygen::named reads from each party's string.
    pub named: Vec<(usize, [u8; 64], Vec<u8>)>,
}

/// One run of key generation. It gives the stores of all parties, and the group as a verifier reads it.
pub fn generate(meter: &mut Meter, row: &Row, seeds: Seeds, run: u64) -> Result<(Group, Vec<Store>), String> {
    make(meter, row, seeds, run).map(|m| (m.group, m.stores))
}

/// The same, with the public strings. It notes what a party keeps on disk: description, certificate and its string.
pub fn make(meter: &mut Meter, row: &Row, seeds: Seeds, run: u64) -> Result<Made, String> {
    let (text, everyone) = (|e| format!("{e:?}"), (0..row.n).collect::<Vec<_>>());
    let own: Vec<[u8; 64]> = (0..row.n).map(|i| seeds.get("party", i, 0)).collect();
    let keys: Vec<_> = own.iter().map(keygen::enrol).collect();
    let description = keygen::describe(row, &keys).map_err(text)?;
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
        Next::Certify(record, stored, out) => Ok(((record, keygen::named(&stored)?, stored), out)),
        Next::Send(..) => Err(Abort::Refused),
    });
    let (disks, sent): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
    let (record, replies) = (disks[0].0.clone(), meter.coordinator(|| relay.round(&sent)).map_err(text)?);
    let (kept, named) = (disks[0].2.len(), Vec::from_iter(disks.iter().map(|d| d.1.clone())));
    let done = meter.deliver_by_value(&everyone, disks, To::Each(&replies), |i, (_, _, stored), m| {
        keygen::load(&description, (&named[i].1, i), &stored, m)
    });
    let done = all(done).map_err(silent)?;
    // The group names the kid under which its parties have filed and loaded their strings.
    let group = keygen::verify(&description, &named[0].1, &record, &replies[0]).map_err(text)?;
    assert!(done.iter().all(|d| d.group().kid == group.kid), "all certified one key");
    let certificate = replies[0].clone();
    meter.store(description.len() + certificate.len() + kept);
    Ok(Made { group, stores: done, description, record, certificate, named })
}

/// The digest of build and platform that tests give to party i.
pub fn build(i: usize) -> bound::Build {
    [i as u8; 32]
}

/// One run of key generation in a bound form. It gives the group as a verifier reads it, and the stores of all parties.
pub fn make_bound(
    meter: &mut Meter,
    row: &Row,
    form: bound::Form,
    seeds: Seeds,
    run: u64,
) -> Result<(bound::Group, Vec<bound::Store>), String> {
    describe_bound(meter, row, form, seeds, run).map(|made| (made.1, made.2))
}

/// The same, after the description.
pub fn describe_bound(
    meter: &mut Meter,
    row: &Row,
    form: bound::Form,
    seeds: Seeds,
    run: u64,
) -> Result<(Vec<u8>, bound::Group, Vec<bound::Store>), String> {
    use bound::{KeyGen, Next, Relay};
    let (text, everyone) = (|e| format!("{e:?}"), (0..row.n).collect::<Vec<_>>());
    let own: Vec<[u8; 64]> = (0..row.n).map(|i| seeds.get("party", i, 0)).collect();
    let keys: Vec<_> = own.iter().map(bound::enrol).collect();
    let description = bound::describe(form, row, &keys).map_err(text)?;
    if meter.of(Phase::Keygen).begun == 0 {
        meter.begin(Phase::Keygen);
    }
    let mut relay = meter.coordinator(|| Relay::new(&description)).map_err(text)?;
    let moves = meter.round_by_value(&everyone, vec![(); row.n], To::All(&[]), |i, (), _| {
        KeyGen::start(
            &own[i],
            &keygen::digest(&description),
            i,
            &description,
            &build(i),
            &seeds.get("run", i, run),
        )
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
        Next::Certify(record, stored, out) => Ok(((record, bound::named(&stored)?, stored), out)),
        Next::Send(..) => Err(Abort::Refused),
    });
    let (disks, sent): (Vec<_>, Vec<_>) = all(moves).map_err(silent)?.into_iter().unzip();
    let (record, replies) = (disks[0].0.clone(), meter.coordinator(|| relay.round(&sent)).map_err(text)?);
    let (kept, named) = (disks[0].2.len(), Vec::from_iter(disks.iter().map(|d| d.1.clone())));
    let done = meter.deliver_by_value(&everyone, disks, To::Each(&replies), |i, (_, _, stored), m| {
        bound::load(&description, (&named[i].1, i), &stored, m, &build(i))
    });
    let done = all(done).map_err(silent)?;
    let group = bound::verify(&description, &named[0].1, &record, &replies[0]).map_err(text)?;
    assert!(done.iter().all(|d| d.group().kid() == group.kid()), "all certified one key");
    meter.store(description.len() + replies[0].len() + kept);
    Ok((description, group, done))
}

/// A dealt key: the group, all seeds, the sum of all pieces, and the sums that Ramp::finish reads for
/// each party and active set asked for.
pub struct Dealt {
    pub group: Arc<Group>,
    pub holders: Vec<u64>,
    pub seeds: Vec<[u8; 32]>,
    pub total: Vec<i64>,
    pub sums: Vec<i64>,
}

/// Draws all pieces in one pass.
pub fn pieces(row: &Row, asked: &[(usize, u64)], seed: &[u8; 64]) -> Result<Dealt, String> {
    let wider = Ramp::new(row).ok_or("no ramp for this row")?;
    let holders = wider.holders().map_err(|e| format!("{e:?}"))?;
    let draw = |what: &[u8]| hash::digest("pingo/deal", &[seed, &row.bytes(), what]);
    let (sid, salt, root) = (ct::open(draw(b"sid")), ct::open(draw(b"salt")), draw(b"seeds"));
    let seeds: Vec<[u8; 32]> = (0..holders.len() as u32)
        .into_par_iter()
        .map(|m| hash::bytes("pingo/deal-seed", &[&root, &m.to_le_bytes()]))
        .collect();
    let width = wider.width();
    let chunk = holders.len().div_ceil(4 * rayon::current_num_threads());
    let add = |mut a: Vec<i64>, b: Vec<i64>| {
        a.iter_mut().zip(&b).for_each(|(x, y)| *x += y);
        a
    };
    // The last SIZE values hold the sum of all pieces.
    let zero = || vec![0i64; asked.len() * width + SIZE];
    let work = |(c, part): (usize, &[u64])| {
        let (mut sums, mut lanes, mut four) = (zero(), wider.lanes().ok()?, vec![[0; 256]; 44]);
        for (a, some) in part.chunks(4).enumerate() {
            let m = c * chunk + 4 * a;
            if !wider.pieces(
                &sid,
                &salt,
                some,
                seeds[m..m + some.len()].as_flattened(),
                &mut lanes,
                &mut four,
            ) {
                return None;
            }
            for (&u, piece) in some.iter().zip(four.chunks(11)) {
                let total = &mut sums[asked.len() * width..];
                total.iter_mut().zip(piece.as_flattened()).for_each(|(x, &y)| *x = x.wrapping_add(y as i64));
                for (x, &(_, active)) in asked.iter().enumerate().filter(|(_, a)| (u >> a.0) & 1 == 1) {
                    wider.add_pieces(&[active], &[u], piece, &mut sums[x * width..(x + 1) * width]);
                }
            }
        }
        Some(sums)
    };
    let sums = holders.par_chunks(chunk).enumerate().map(work).try_reduce(zero, |a, b| Some(add(a, b)));
    let mut sums = sums.ok_or("a draw failed")?;
    let total = sums.split_off(asked.len() * width);
    let rho: [u8; 32] = ct::open(draw(b"rho")[..32].try_into().unwrap());
    let steps: Vec<u32> = total.iter().map(|&x| ct::open((x & ((1 << GRID) - 1)) as u32)).collect();
    let whole = |p: &[i64]| core::array::from_fn(|i| ring::reduce_signed(p[i] >> GRID));
    let t = keygen::image_of(&rho, &total.chunks(256).map(whole).collect::<Vec<_>>());
    ct::open_slice(&t);
    let did = keygen::digest(&keygen::describe(row, &[]).map_err(|e| format!("{e:?}"))?);
    let record = key::record([&did, &sid, &[0; 64], &salt], &rho, &steps, &t);
    let group = Arc::new(Group::dealt(row, &did, &record).map_err(|e| format!("record {e:?}"))?);
    Ok(Dealt { group, holders, seeds, total, sums })
}

impl Dealt {
    /// The store of a party.
    pub fn store(&self, party: usize) -> Store {
        let mine = self.holders.iter().zip(&self.seeds).filter(|(u, _)| (*u >> party) & 1 == 1);
        Store::dealt(self.group.clone(), party, mine.flat_map(|(_, s)| *s).collect()).expect("a store")
    }

    /// The noises of all groups that meet these parties.
    pub fn noises(&self, parties: u64) -> Result<Noises, String> {
        let g = &self.group;
        let one = |&group: &u64| {
            let mut root = ramp::root(&g.sid, group);
            let common = self.holders.iter().zip(&self.seeds).filter(|(u, _)| *u & group == group);
            common.for_each(|(_, s)| root.absorb(s));
            let mut out = vec![[0; 256]; 11];
            let good = g.ramp.noise(&g.salt, group, &root.digest64(), &mut out);
            good.then_some((group, out)).ok_or("a draw failed".to_string())
        };
        g.ramp
            .groups()
            .map_err(|e| format!("{e:?}"))?
            .par_iter()
            .filter(|group| *group & parties != 0)
            .map(one)
            .collect()
    }
}

/// Each member of each turn of a signer set, with the active parties of that turn.
pub fn members(row: &Row, set: &[usize]) -> Vec<(usize, u64)> {
    let of = |turn| row.actives(turn).into_iter().map(|p| set[p]).collect::<Vec<_>>();
    let pairs = |a: Vec<usize>| a.iter().map(|&i| (i, a.iter().map(|&j| 1 << j).sum())).collect::<Vec<_>>();
    (0..row.turns()).map(of).flat_map(pairs).collect()
}

/// The group and the keys of the signer set by place. It fails for about one seed in fifty or fewer, at the key check.
pub fn deal(row: &Row, set: &[usize], seed: &[u8; 64]) -> Result<(Arc<Group>, Vec<Arc<Key>>), String> {
    let asked = members(row, set);
    let dealt = pieces(row, &asked, seed)?;
    let (g, width) = (&dealt.group, dealt.sums.len() / asked.len());
    let noises = dealt.noises(set.iter().map(|&i| 1 << i).sum())?;
    let one = |place: usize| {
        let mut turns: Vec<Option<Turn>> = (0..row.turns()).map(|_| None).collect();
        for (x, &(party, active)) in asked.iter().enumerate().filter(|(_, a)| a.0 == set[place]) {
            let sums = &dealt.sums[x * width..(x + 1) * width];
            let both = g.ramp.finish(party, active, sums, &noises);
            turns[x / row.active] =
                Some(Turn::dealt(g, &both.0, &both.1).map_err(|_| "key check".to_string())?);
        }
        let seeds = dealt.store(set[place]).group_seeds(set).map_err(|e| format!("seeds {e:?}"))?;
        Ok(Arc::new(Key::dealt(g.clone(), set, place, seeds, turns)))
    };
    let keys: Result<Vec<_>, String> = (0..set.len()).into_par_iter().map(one).collect();
    Ok((g.clone(), keys?))
}
