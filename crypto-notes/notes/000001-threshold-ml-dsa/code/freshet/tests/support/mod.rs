//! The driver of the preparation, with all strings relayed by the coordinator.
#![allow(dead_code)]
pub mod rows;

use crate::common::{Committee, DOMAIN, FIRST, Session, fresh};
use freshet::prepare::coordinator::{Checking, Examined, Fault, Judging, Tabling, card, lives, relay};
use freshet::prepare::deal::Dealing;
use freshet::prepare::party::{Deal, hello};
use freshet::prepare::shape::{KEM_LEN, LEAF_LEN, SEAL_LEN};
use freshet::prepare::{Group, Shape};
use freshet::prepare::{deal, label};
use freshet::{Abort, Carded, Holding, Members, Table, stored};
use harness::meter::Silence;
use harness::{Meter, Phase, To};
use nilas::certificate::Identity;
use range_keys::wire::{get_values, put_values};
use std::cell::RefCell;

/// The steps of a session, as a test that alters messages sees them.
pub const DEAL: usize = 2;
pub const CHECK: usize = 3;
pub const ECHO: usize = 4;
pub const SPARES: usize = 5;
pub const SHOW: usize = 6;
pub const PLAN: usize = 7;
pub const OPEN: usize = 8;
pub const VOUCH: usize = 9;

thread_local! {
    /// Each refusal on this thread, with the number of the party.
    pub static REFUSALS: RefCell<Vec<(usize, Abort)>> = const { RefCell::new(Vec::new()) };
    /// The parties that the coordinator has named up to its last judgement.
    pub static NAMED: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
    /// The list that stood beside the fault of round 8.
    pub static BESIDE: RefCell<Option<Vec<u8>>> = const { RefCell::new(None) };
    /// A result of examine that a later run takes.
    static KEPT: RefCell<Option<Examined>> = const { RefCell::new(None) };
}

pub fn join(parts: &[&[u8]]) -> Vec<u8> {
    parts.iter().flat_map(|p| [&(p.len() as u32).to_be_bytes()[..], p].concat()).collect()
}

/// Exactly count parts, with empty ones in place of what does not parse.
pub fn split(mut bytes: &[u8], count: usize) -> Vec<Vec<u8>> {
    let mut next = || {
        let (head, rest) = bytes.split_first_chunk::<4>()?;
        let (part, rest) = rest.split_at_checked(u32::from_be_bytes(*head) as usize)?;
        bytes = rest;
        Some(part.to_vec())
    };
    (0..count).map(|_| next().unwrap_or_default()).collect()
}

fn step<P: Send, Q: Send>(
    meter: &mut Meter,
    states: Vec<Option<P>>,
    requests: &[Vec<u8>],
    call: impl Fn(usize, P, &[u8]) -> Result<(Q, Vec<u8>), Abort> + Sync,
) -> (Vec<Option<Q>>, Vec<Vec<u8>>) {
    let n = states.len();
    let ids: Vec<usize> = (0..n).filter(|&i| states[i].is_some()).collect();
    let each: Vec<Vec<u8>> = ids.iter().map(|&i| requests[i].clone()).collect();
    let call = |i, state, request: &[u8]| call(i + 1, state, request);
    let moves = meter.round_by_value(&ids, states.into_iter().flatten().collect(), To::Each(&each), call);
    let mut next: Vec<Option<Q>> = (0..n).map(|_| None).collect();
    let mut replies = vec![Vec::new(); n];
    for (i, moved) in ids.into_iter().zip(moves) {
        match moved {
            Ok((state, reply)) => (next[i], replies[i]) = (Some(state), reply),
            Err(Silence::Aborted(why)) => REFUSALS.with_borrow_mut(|log| log.push((i + 1, why))),
            Err(Silence::Dropped) => (),
        }
    }
    (next, replies)
}

/// Runs calls of the coordinator side by side, or in turn where their time is counted.
fn spread<T: Send>(wide: bool, count: usize, call: impl Fn(usize) -> T + Sync) -> Vec<T> {
    if !wide {
        return (0..count).map(call).collect();
    }
    let places: Vec<usize> = (0..count).collect();
    std::thread::scope(|scope| {
        let part = |places: &[usize]| places.iter().map(|&v| call(v)).collect::<Vec<_>>();
        let jobs: Vec<_> =
            places.chunks(count.div_ceil(8).max(1)).map(|p| scope.spawn(move || part(p))).collect();
        jobs.into_iter().flat_map(|job| job.join().unwrap()).collect()
    })
}

pub fn group(c: &Committee) -> Group {
    let keys: Vec<u8> = c.identities.iter().flat_map(|i| i.public_key().to_vec()).collect();
    Group::new(&c.setting, Members::new(&c.setting, &crate::common::FRAME, &keys).unwrap(), &DOMAIN)
}

pub fn shape(views: usize, span: usize, spare_nonces: usize, spare_keys: usize) -> Shape {
    Shape { spare_nonces, spare_keys, ..Shape::new(b"note", FIRST, views, span) }
}

pub struct Made {
    pub table: Table,
    pub holdings: Vec<Option<Holding>>,
    pub card: Vec<u8>,
    pub named: Vec<u8>,
    pub counted: Vec<u8>,
}

pub struct Run<'a> {
    pub shape: Shape,
    /// The parties that take part.
    pub present: Vec<usize>,
    /// Changes the polynomials of a dealer before it seals them.
    pub cheat: &'a (dyn Fn(&Group, usize, &mut Dealing) + Sync),
    /// Changes what a dealer sends.
    pub forge: &'a (dyn Fn(&Forge, &mut Deal) + Sync),
    pub shifts: u16,
    pub wide: bool,
    /// A slip of a host: the call that gets this other group, "order", "keep" and "stale" for misplaced results, or
    /// "ask" for showings on all counted dealers.
    pub slip: Option<(&'static str, &'a Group)>,
    /// Further calls of a host on the states of the coordinator, which the meter does not count.
    pub look: &'a (dyn Fn(&Group, Stage) + Sync),
}

/// A state of the coordinator between two of its steps.
pub enum Stage<'a> {
    Taken(&'a mut Checking),
    Examined(&'a mut Judging, &'a mut Vec<Examined>),
    Opened(&'a Tabling),
}

/// What a cheating dealer knows, with the keys of its receivers for short.
pub struct Forge<'a> {
    pub c: &'a Committee,
    pub g: &'a Group,
    pub shape: &'a Shape,
    pub sid: [u8; 64],
    pub i: usize,
    pub dealing: Dealing,
}

pub fn kem_seed(c: &Committee, sid: &[u8; 64], l: usize, i: usize) -> [u8; 64] {
    label::kem_seed(&c.seeds.get("prepare", l, 2), &c.seeds.get("lasting", l, 0), sid, l as u8, i as u8)
}

impl Forge<'_> {
    /// Adds delta to one point of l, who reads no stream, and makes digest and root fit.
    pub fn shift(&self, deal: &mut Deal, l: usize, place: usize, delta: u32) {
        let (g, low) = (self.g, self.shape.low(self.g));
        let parcel = &mut deal.parcels[l - 1];
        let mut item = get_values(&parcel[KEM_LEN..], low + self.shape.high(g)).unwrap();
        item[place] = mldsa::ring::add(item[place], delta);
        parcel.truncate(KEM_LEN);
        put_values(parcel, &item);
        let seed = kem_seed(self.c, &self.sid, l, self.i);
        let key = label::key(&kem::public_key(kem::Set::MlKem1024, &seed));
        deal.front[64 + 64 * l..128 + 64 * l].copy_from_slice(&label::parcel(&key, parcel));
        let secret = kem::decapsulate(kem::Set::MlKem1024, &seed, &parcel[..KEM_LEN]).unwrap();
        let link = label::sieve(&self.sid, self.i as u8, l as u8, &secret);
        let mut high = self.dealing.points(g, self.i, l).high;
        if place >= low {
            high[place - low] = mldsa::ring::add(high[place - low], delta);
        }
        let at = g.roots_at() + LEAF_LEN * (l - 1);
        deal.front[at..at + LEAF_LEN]
            .copy_from_slice(&label::root(&deal::leaves(g, self.shape, &link, &high)));
    }

    /// Forms scores and seal again.
    pub fn reseal(&self, deal: &mut Deal) {
        let (c, g, i) = (self.c, self.g, self.i);
        let mut header = deal.front[..g.scores_at()].to_vec();
        self.dealing.close(g, self.shape, &self.sid, i as u8, &mut header);
        let (seed, lasting) = (c.seeds.get("prepare", i, 1), c.seeds.get("lasting", i, 0));
        let once = label::once_seed(&seed, &lasting, g.name()[32..].try_into().unwrap(), i as u8);
        let once = Identity::from_seed(mldsa::Set::MlDsa87, &once).unwrap();
        let seal = once.sign(&deal::DEAL, &label::header(&self.sid, i as u8, &header), &[0; 32]).unwrap();
        deal.front = [&header, once.public_key(), &seal, &deal.front[g.header_len() + SEAL_LEN..]].concat();
    }
}

impl Run<'_> {
    pub fn new(c: &Committee, shape: Shape) -> Run<'static> {
        let present = c.all();
        Run {
            shape,
            present,
            cheat: &|_, _, _| (),
            forge: &|_, _| (),
            shifts: 16,
            wide: true,
            slip: None,
            look: &|_, _| (),
        }
    }
}

pub fn prepare(meter: &mut Meter, c: &Committee, run: &Run) -> Result<Made, Fault> {
    let (g, n, shape) = (&group(c), c.setting.n, &run.shape);
    let seed = |round, i| c.seeds.get::<64>("prepare", i, round);
    let public = |round| ct::open(c.seeds.get::<64>("coordinator", 0, round));
    let lasting = |i| c.seeds.get::<32>("lasting", i, 0);
    let all = |request: Vec<u8>| vec![request; n];
    let at = |call| run.slip.filter(|slip| slip.0 == call).map_or(g, |slip| slip.1);
    REFUSALS.take();
    meter.begin(Phase::Offline);
    let start = (1..=n).map(|i| run.present.contains(&i).then_some(())).collect();
    let (p, hellos) = step(meter, start, &all(Vec::new()), |i, _, _| hello(g, i, &seed(1, i), &lasting(i)));
    let listed = lives(g, &hellos);
    let (p, joins) = step(meter, p, &all(listed.clone()), |i, p, m| {
        let (next, keys, body) = p.join(g, shape, m, &seed(2, i), &lasting(i))?;
        Ok((next, [keys, c.sign(i, &body)].concat()))
    });
    let (mut checking, requests) = meter.coordinator(|| Checking::new(g, shape, &listed, &joins))?;
    let (p, deals) = step(meter, p, &requests, |i, p, m| {
        let mut drawn = p.draw(g, m, &seed(3, i), &lasting(i))?;
        (run.cheat)(g, i, &mut drawn.dealing);
        let d = &drawn.dealing;
        let dealing =
            Dealing { low: d.low.clone(), high: d.high.clone(), digests: Vec::new(), back: Vec::new() };
        let (next, mut deal) = drawn.seal(g)?;
        (run.forge)(
            &Forge { c, g, shape, sid: label::session(&g.name(), &listed, &shape.encode()), i, dealing },
            &mut deal,
        );
        let parts: Vec<&[u8]> =
            [&deal.front, &deal.back].into_iter().chain(&deal.parcels).map(|p| &p[..]).collect();
        Ok((next, join(&parts)))
    });
    let deals: Vec<_> = deals.into_iter().map(|d| split(&d, n + 2)).collect();
    meter.coordinator(|| {
        for (i, d) in (1..).zip(&deals) {
            let taken = checking.take(at("take"), i, &d[0], &d[1]);
            let fits = |l: usize| checking.fits(at("fits"), i, l, &d[l + 1]);
            if taken && !(1..=n).all(|l| l == i || !checking.joined(l) || fits(l)) {
                checking.leave_out(i);
            }
        }
    });
    (run.look)(g, Stage::Taken(&mut checking));
    let shown = |l: usize| {
        let parts = (1..=n).flat_map(|i| [checking.front(i), &deals[i - 1][l + 1][..]]);
        join(&parts.collect::<Vec<_>>())
    };
    let requests: Vec<_> = (1..=n).map(shown).collect();
    drop(deals);
    let (p, verdicts) = step(meter, p, &requests, |_, mut p, m| {
        for (i, part) in (1..).zip(split(m, 2 * n).chunks(2)) {
            p.take(g, i, &part[0], &part[1])?;
        }
        Ok(p.check())
    });
    drop(requests);
    meter.coordinator(|| (1..=n).for_each(|l| checking.judge(at("judge"), l, &verdicts[l - 1])));
    NAMED.set(checking.named.clone());
    let (counted, request) =
        meter.coordinator(|| checking.count(at("count"), public(4)[..32].try_into().unwrap()))?;
    let dealers = counted.dealers().to_vec();
    let on = at("echo");
    let (p, echoes) = step(meter, p, &all(request), |_, p, m| p.echo(on, m));
    let (p, replies) = step(meter, p, &relay(g, &echoes), |_, p, m| {
        let (next, reply, columns) = p.spares(g, m)?;
        Ok((next, join(&[&reply].into_iter().chain(&columns).map(|p| &p[..]).collect::<Vec<_>>())))
    });
    let replies: Vec<_> = replies.into_iter().map(|r| split(&r, n + 1)).collect();
    let shares: Vec<_> = replies.iter().map(|r| r[0].clone()).collect();
    let mut judging = meter.coordinator(|| counted.spares(at("spares"), &shares, &public(6)))?;
    let on = at("examine");
    let mut examined = meter.coordinator(|| spread(run.wide, judging.dealers(), |j| judging.examine(on, j)));
    match run.slip.map(|slip| slip.0) {
        Some("order") => examined.swap(0, 1),
        Some("keep") => KEPT.set(Some(judging.examine(g, 0))),
        Some("stale") => examined[0] = KEPT.take().unwrap(),
        _ => (),
    }
    (run.look)(g, Stage::Examined(&mut judging, &mut examined));
    let wide = run.slip.is_some_and(|slip| slip.0 == "ask");
    let short = meter.coordinator(|| judging.short(g, &examined));
    let both = |l| {
        let disputed = judging.disputes(&examined, l);
        Vec::from_iter(dealers.iter().copied().filter(|i| wide || disputed.contains(i) || short.contains(i)))
    };
    let asked: Vec<_> = (1..=n).map(both).collect();
    let askable = p.iter().zip(&asked).map(|(p, a)| p.as_ref().filter(|_| !a.is_empty())).collect();
    let (_, showings) = step(meter, askable, &asked, |_, p, m| Ok(((), p.show(g, m)?)));
    for l in 1..=n {
        meter.coordinator(|| judging.settle(at("settle"), &mut examined, l, &asked[l - 1], &showings[l - 1]));
    }
    for j in (0..dealers.len()).filter(|&j| short.contains(&dealers[j])) {
        let part = |l: usize| {
            let (each, x) = (shape.showing_len(g), asked[l].iter().position(|&i| i == dealers[j]).unwrap());
            showings[l].get(each * x..each * (x + 1)).unwrap_or_default().to_vec()
        };
        let parts = Vec::from_iter((0..n).map(part));
        meter.coordinator(|| judging.expose(at("expose"), j, &parts));
    }
    NAMED.set(judging.named(&examined));
    let (planned, request) = meter.coordinator(|| judging.plan(at("plan"), examined, &public(7)))?;
    let (p, echoes) = step(meter, p, &all(request), |_, p, m| p.echo(g, m));
    let (p, shares) = step(meter, p, &relay(g, &echoes), |_, p, m| p.open(g, m));
    let tabling = meter.coordinator(|| planned.open(at("open"), &shares, &public(8)));
    let tabling = tabling.map_err(|(fault, named)| {
        BESIDE.set(Some(named));
        fault
    })?;
    (run.look)(g, Stage::Opened(&tabling));
    let on = at("entry");
    let entries =
        meter.coordinator(|| spread(run.wide, tabling.nonces(g), |v| tabling.entry(on, v, run.shifts)));
    let (table, request) = meter.coordinator(|| tabling.close(at("close"), &entries))?;
    let last = |l: usize| {
        join(&[&request].into_iter().chain(replies.iter().map(|r| &r[l])).map(|p| &p[..]).collect::<Vec<_>>())
    };
    let (mut done, vouches) = step(meter, p, &(1..=n).map(last).collect::<Vec<_>>(), |i, p, m| {
        let parts = split(m, n + 1);
        let done = p.vouch(g, &parts[0], &parts[1..], &seed(9, i), &lasting(i))?;
        let vouch = c.sign(i, &done.body);
        Ok((done, vouch))
    });
    let card = meter.coordinator(|| card(g, &table, &vouches, c.setting.t))?;
    // Sealing and first load are work of the party, so the meter counts them. They stand apart from the vouch,
    // whose signature would overwrite dead frames. The wipe of the load covers those of the seal in turn.
    let holdings = meter.local(&Vec::from_iter(0..n), &mut done, |i, done| {
        stored::load(&table, i + 1, &stored::seal(&done.take()?)).ok()
    });
    Ok(Made { table, holdings, card, named: tabling.named().to_vec(), counted: dealers })
}

impl Made {
    /// The session and the parties that hold it. The others get a copy of a holder's state, which no test uses.
    pub fn session(self, c: &Committee) -> (Session, Vec<usize>) {
        let holders: Vec<usize> = c.all().into_iter().filter(|&i| self.holdings[i - 1].is_some()).collect();
        let spare = self.holdings[holders[0] - 1].as_ref().unwrap().bytes().to_vec();
        let fill = || fresh(&self.table, holders[0], &spare).unwrap();
        let holdings = self.holdings.into_iter().map(|h| h.unwrap_or_else(fill)).collect();
        let carded = Carded::check(&c.setting, &c.members, c.setting.t, &self.card).unwrap();
        (Session { table: self.table, holdings, carded }, holders)
    }
}
