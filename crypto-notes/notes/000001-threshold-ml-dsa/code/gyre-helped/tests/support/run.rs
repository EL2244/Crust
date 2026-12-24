//! One whole run on the harness's meter: key generation, batches of the circuit with their check, hand-offs, and
//! signing until each message is signed. The demo, the tests and the benchmark share it. Each party works on the
//! public data that its own key generation gave it, and the coordinator on the copy that party 0 publishes.
#![allow(dead_code)]
use gyre_helped::engine::{self, Helper, Relay, Step as BatchStep};
use gyre_helped::ext::{KEY_BYTES, kem_key};
use gyre_helped::finish::Session;
use gyre_helped::hand_off::{Handed, Request, SHOWN_LANE, Sender, collect, width};
use gyre_helped::key::{HelperKey, HolderKey, N2, Public};
use gyre_helped::keygen::{self, Committee, Party, Step as KeyStep};
use gyre_helped::pack::Geometry;
use gyre_helped::prepare::Preparer;
use gyre_helped::shows::Program;
use gyre_helped::sign::{Signer, formatted};
use gyre_helped::wire::Abort;
use harness::meter::all;
use harness::seed::Seeds;
use harness::{Meter, Phase, To};
use zeroize::{Zeroize, Zeroizing};

/// The shape of a run: T of N holders, m helpers with h corrupt, k lanes, the helpers are the holders (setting A)
/// or other parties (setting B), and the groups of k attempts in one batch.
#[derive(Clone, Copy, Debug)]
pub struct Cell {
    pub t: usize,
    pub n: usize,
    pub m: usize,
    pub h: usize,
    pub k: usize,
    pub shared: bool,
    pub groups: usize,
}

impl Cell {
    /// Setting A at T of N: the N holders help, h = T - 1.
    pub fn a(t: usize, n: usize, k: usize, groups: usize) -> Cell {
        Cell { t, n, m: n, h: t - 1, k, shared: true, groups }
    }

    /// Setting B: T of N holders, and m helpers with h corrupt that hold no key.
    pub fn b(t: usize, n: usize, m: usize, h: usize, k: usize, groups: usize) -> Cell {
        Cell { t, n, m, h, k, shared: false, groups }
    }

    /// The committee of key generation, with one level k' = k.
    pub fn committee(&self) -> Option<Committee> {
        if self.shared {
            Committee::setting_a(self.n, self.t, self.k, self.k)
        } else {
            Committee::setting_b(self.n, self.t, self.m, self.h, self.k, self.k)
        }
    }

    /// All parties: the N holders, and in setting B the m helpers before them.
    pub fn parties(&self) -> usize {
        if self.shared { self.n } else { self.m + self.n }
    }

    /// The parties that sign: the first T holders.
    pub fn signers(&self) -> Vec<usize> {
        (0..self.t).map(|j| self.parties() - self.n + j).collect()
    }
}

/// What a run leaves: the public key, each message with its signature, the attempts that met a message, the void
/// lanes, which met none, the batches, and the most bytes that a signer held for its attempts.
pub struct Outcome {
    pub pk: Vec<u8>,
    pub signed: Vec<(Vec<u8>, Vec<u8>)>,
    pub attempts: u64,
    pub void: u64,
    pub batches: u64,
    pub pool: usize,
}

fn text<E: core::fmt::Debug>(e: E) -> String {
    format!("{e:?}")
}

/// One seed for each of some parties, in a list that is wiped at its drop.
fn drawn<const N: usize>(seeds: Seeds, purpose: &str, parties: usize, number: u64) -> Zeroizing<Vec<[u8; N]>>
where
    [u8; N]: Zeroize,
{
    Zeroizing::new((0..parties).map(|p| seeds.get(purpose, p, number)).collect())
}

/// Work that each party does alone, on the meter.
fn alone<P: Send, T: Send>(
    meter: &mut Meter,
    parties: &mut [P],
    work: impl Fn(usize, &mut P) -> Result<T, String> + Sync,
) -> Result<Vec<T>, String> {
    meter.local(&Vec::from_iter(0..parties.len()), parties, work).into_iter().collect()
}

/// Key generation on the meter. Gives the parties, which hold their keys.
pub fn keygen(meter: &mut Meter, c: &Committee, seeds: Seeds) -> Result<Vec<Party>, String> {
    meter.begin(Phase::Keygen);
    let n = c.parties();
    // A task names the run in the clear, so its seed is public.
    let task: [u8; 32] = ct::open(seeds.get("keygen", 0, 0));
    let own = drawn::<64>(seeds, "kem", n, 0);
    let keys: Vec<Vec<u8>> = own.iter().map(kem_key).collect();
    let mut fresh = drawn::<32>(seeds, "keygen-seed", n, 0);
    let mut parties = alone(meter, &mut fresh, |p, seed| {
        Party::new(c, p, &task, keys.clone(), &own[p], seed).map_err(text)
    })?;
    let mut to = meter.coordinator(|| keygen::first_message(c, &task));
    loop {
        let ids: Vec<usize> = (0..n).filter(|&p| to[p].is_some()).collect();
        if ids.is_empty() {
            break;
        }
        let msgs: Vec<Vec<u8>> = ids.iter().map(|&p| to[p].take().unwrap()).collect();
        if ids.iter().all(|&p| parties[p].step() == KeyStep::Final) {
            let done = meter.deliver(&ids, &mut parties, To::Each(&msgs), |_, p, m| p.round(m));
            all(done).map_err(text)?;
            break;
        }
        let replies =
            all(meter.round(&ids, &mut parties, To::Each(&msgs), |_, p, m| p.round(m))).map_err(text)?;
        let mut full = vec![Vec::new(); n];
        for (q, &p) in ids.iter().enumerate() {
            full[p] = replies[q].clone();
        }
        to = meter.coordinator(|| keygen::relay(c, &full)).map_err(text)?;
    }
    if parties.iter().any(|p| p.step() != KeyStep::Done) {
        return Err("key generation did not finish".into());
    }
    Ok(parties)
}

/// The helpers' keys, and a signer at each party that holds, from parties that are done. Each key is stored and
/// loaded again, on the meter, which counts the guard, the list of parties by authentic key, the stored strings and a
/// holder's count of nonces.
pub fn keys(
    meter: &mut Meter,
    cell: &Cell,
    parties: &mut [Party],
    seeds: Seeds,
) -> Result<(Vec<HelperKey>, Vec<Option<Signer>>), String> {
    let (guards, beside) = (drawn::<32>(seeds, "guard", parties.len(), 0), 32 + KEY_BYTES * parties.len());
    let loaded = alone(meter, parties, |p, party| {
        let (holder, helper) = (party.holder_key(), party.helper_key());
        let (public, guard) = (party.public().ok_or("public data")?, &guards[p]);
        let holder = holder.map(|key| (key.me(), key.store(public, guard).expect("its own data")));
        let helper = helper.map(|key| (key.me(), key.store(public, guard).expect("its own data")));
        let (kid, stored) = (
            public.kid(),
            beside + holder.as_ref().map_or(0, |s| s.1.len() + 8) + helper.as_ref().map_or(0, |s| s.1.len()),
        );
        let helper = helper.map(|(a, s)| HelperKey::load(guard, &kid, a, &s).expect("a stored key").1);
        let holder = holder.map(|(j, s)| HolderKey::load(guard, &kid, j, &s).expect("a stored key").1);
        Ok((stored, helper, holder.map(Signer::new)))
    })?;
    let (mut helper_keys, mut signers) = (Vec::with_capacity(cell.m), Vec::with_capacity(parties.len()));
    for (stored, helper, signer) in loaded {
        meter.store(stored);
        helper_keys.extend(helper);
        signers.push(signer);
    }
    if helper_keys.len() != cell.m || signers.iter().flatten().count() != cell.n {
        return Err("a key is missing".into());
    }
    Ok((helper_keys, signers))
}

/// The public data of each party, as its own key generation gave it.
pub fn publics(parties: &[Party]) -> Result<Vec<&Public>, String> {
    parties.iter().map(|p| p.public().ok_or_else(|| "public data".to_string())).collect()
}

/// A party to a batch: the bare engine, or a helper on its own key.
pub trait Rounds: Send {
    fn step(&self) -> BatchStep;
    fn round(&mut self, geo: &Geometry, incoming: &[u8]) -> Result<Vec<u8>, Abort>;
}

impl<P: Program + Send> Rounds for Helper<P> {
    fn step(&self) -> BatchStep {
        Helper::step(self)
    }

    fn round(&mut self, geo: &Geometry, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        Helper::round(self, geo, incoming)
    }
}

impl Rounds for Preparer {
    fn step(&self) -> BatchStep {
        Preparer::step(self)
    }

    fn round(&mut self, _: &Geometry, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        Preparer::round(self, incoming)
    }
}

/// One batch at all helpers, from the task to the last echo.
pub fn batch<H: Rounds>(
    meter: &mut Meter,
    geo: &Geometry,
    helpers: &mut [H],
    task: &[u8; 32],
) -> Result<(), String> {
    let ids: Vec<usize> = (0..geo.m).collect();
    let mut to = Relay::All(task.to_vec());
    loop {
        let last = helpers.iter().all(|x| x.step() == BatchStep::Last);
        let step = |_: usize, h: &mut H, msg: &[u8]| h.round(geo, msg);
        let replies = match &to {
            Relay::All(b) if last => all(meter.deliver(&ids, helpers, To::All(b), step)).map_err(text)?,
            Relay::Each(v) if last => all(meter.deliver(&ids, helpers, To::Each(v), step)).map_err(text)?,
            Relay::All(b) => all(meter.round(&ids, helpers, To::All(b), step)).map_err(text)?,
            Relay::Each(v) => all(meter.round(&ids, helpers, To::Each(v), step)).map_err(text)?,
        };
        if last {
            return Ok(());
        }
        to = meter.coordinator(|| engine::relay(geo, &replies)).map_err(text)?;
    }
}

/// A sender, with its piece of what the coordinator needs beside the senders' messages: rid and the public part.
pub struct Sending {
    sender: Sender,
    piece: Vec<u8>,
}

/// The bytes of rid and the public part that sender a of m adds to its message: the a-th of m pieces.
fn piece(cell: &Cell, a: usize) -> std::ops::Range<usize> {
    let len = 64 + cell.groups * cell.k * SHOWN_LANE;
    a * len / cell.m..(a + 1) * len / cell.m
}

impl Sending {
    /// Helper a's sender, with rid and the public part of its batch.
    pub fn new(cell: &Cell, a: usize, sender: Sender, rid: &[u8], open: &[u8]) -> Result<Sending, String> {
        let piece = [rid, open].concat().get(piece(cell, a)).ok_or("the public part")?.to_vec();
        Ok(Sending { sender, piece })
    }
}

/// The hand-off of all groups by all senders to the cell's signers. Gives the hand-off as the coordinator holds it.
pub fn hand_off(
    meter: &mut Meter,
    cell: &Cell,
    publics: &[&Public],
    senders: &mut [Sending],
    signers: &mut [Option<Signer>],
    number: u64,
    seeds: Seeds,
) -> Result<Handed, String> {
    let (s, ids) = (cell.signers(), (0..cell.m).collect::<Vec<usize>>());
    // The signers give fresh nonces, and the coordinator names the hand-off.
    let fresh = drawn::<32>(seeds, "nonce", signers.len(), number);
    let nonces = all(meter.round(&s, signers, To::All(&[]), |i, p, _| {
        Ok::<_, Abort>(p.as_mut().unwrap().nonce(&fresh[i])?.to_vec())
    }))
    .map_err(text)?;
    let request = Request {
        groups: (0..cell.groups as u32).collect(),
        signers: (0..cell.t as u32).collect(),
        nonces: nonces.iter().map(|b| b.as_slice().try_into().map_err(text)).collect::<Result<_, _>>()?,
        level: publics[0].level() as u32,
        senders: (0..cell.m as u32).collect(),
    };
    let bytes = meter.coordinator(|| request.encode());
    let mut replies = all(meter.round(&ids, senders, To::All(&bytes), |a, x, msg| {
        let mut reply = x.sender.hand_off(publics[a], msg)?;
        reply.extend_from_slice(&x.piece);
        Ok::<_, Abort>(reply)
    }))
    .map_err(text)?;
    let handed = meter
        .coordinator(|| {
            let mut told = Vec::new();
            for a in 0..cell.m {
                let at = replies[a].len().checked_sub(piece(cell, a).len()).ok_or(Abort::Malformed)?;
                told.extend(replies[a].split_off(at));
            }
            let (rid, shown) = told.split_first_chunk::<64>().ok_or(Abort::Malformed)?;
            collect(publics[0], rid, shown, &bytes, &replies)
        })
        .map_err(text)?;
    let take = |i: usize, p: &mut Option<Signer>, msg: &[u8]| p.as_mut().unwrap().take(publics[i], msg);
    all(meter.deliver(&s, signers, To::Each(&handed.takes), take)).map_err(text)?;
    Ok(handed)
}

/// One batch of the circuit at all helpers, and the hand-off of its groups.
pub fn prepare(
    meter: &mut Meter,
    cell: &Cell,
    geo: &Geometry,
    publics: &[&Public],
    helper_keys: &[HelperKey],
    signers: &mut [Option<Signer>],
    number: u64,
    seeds: Seeds,
) -> Result<Handed, String> {
    meter.begin(Phase::Offline);
    let task: [u8; 32] = ct::open(seeds.get("task", 0, number));
    let mut fresh = drawn::<32>(seeds, "batch", cell.m, number);
    let mut helpers = alone(meter, &mut fresh, |a, seed| {
        Ok(Preparer::for_key(publics[a], helper_keys[a].copy(), task, seed, cell.groups).ok_or("a helper")?)
    })?;
    batch(meter, geo, &mut helpers, &task)?;
    let mut senders = alone(meter, &mut Vec::from_iter(helpers.into_iter().map(Some)), |a, helper| {
        let helper = helper.take().unwrap();
        let rid = helper.rid();
        let (sender, open) = helper.sender(publics[a]).ok_or("a helper did not pass")?;
        Sending::new(cell, a, sender, &rid, &open)
    })?;
    hand_off(meter, cell, publics, &mut senders, signers, number, seeds)
}

/// The places and lanes of a hand-off that are not void, the first one last.
pub fn live(handed: &Handed) -> Vec<(usize, usize)> {
    let void = &handed.void;
    let all = (0..void.len()).flat_map(|g| (0..void[g].len()).map(move |l| (g, l)));
    all.filter(|&(g, l)| !void[g][l]).rev().collect()
}

/// The bytes that a signer holds in memory for the attempts of a hand-off, at four bytes a value: for each its name,
/// the signers, D mod 1024 and the share, and room for mu, the chain and the challenge. The heads of lists and their
/// spare room are not counted.
pub fn pool(handed: &Handed) -> usize {
    let t = handed.request.signers.len();
    live(handed).len() * (72 + 4 * (t + N2 + width(t)) + 3 * 64 + 4 * 256)
}

/// One attempt on a lane of a hand-off. Gives the signature, or None if the attempt failed its test.
pub fn attempt(
    meter: &mut Meter,
    publics: &[&Public],
    handed: &Handed,
    signers: &mut [Option<Signer>],
    s: &[usize],
    (place, lane): (usize, usize),
    message: &[u8],
) -> Result<Option<Vec<u8>>, String> {
    let public = publics[0];
    let formatted = formatted(b"", message).ok_or("message")?;
    let f = formatted.as_slice();
    let set: Vec<u32> = s.iter().map(|&i| signers[i].as_ref().unwrap().me() as u32).collect();
    let (mut session, one) =
        meter.coordinator(|| Session::open(public, handed, place, lane, f)).map_err(text)?;
    let r1 = all(meter.round(s, signers, To::All(&one), |i, p, msg| {
        p.as_mut().unwrap().round1_among(publics[i], &set, f, msg)
    }))
    .map_err(text)?;
    let two = meter.coordinator(|| session.round_two(&r1)).map_err(text)?;
    let r2 =
        all(meter.round(s, signers, To::All(&two), |i, p, msg| p.as_mut().unwrap().round2(publics[i], msg)))
            .map_err(text)?;
    let (three, passes) = meter
        .coordinator(|| {
            let (psi, psi2) = session.sum_two(public, &r2)?;
            session.claim_two(public, &psi, &psi2)
        })
        .map_err(text)?;
    if !passes {
        // Each signer tests the claims itself, ends the attempt and sends nothing: a delivery, not a round.
        let ends = meter.deliver(s, signers, To::All(&three), |i, p, msg| {
            match p.as_mut().unwrap().round3(publics[i], msg) {
                Err(Abort::Failed) => Ok(()),
                Err(e) => Err(e),
                Ok(_) => Err(Abort::Rule),
            }
        });
        all(ends).map_err(text)?;
        return Ok(None);
    }
    let r3 = all(
        meter.round(s, signers, To::All(&three), |i, p, msg| p.as_mut().unwrap().round3(publics[i], msg))
    )
    .map_err(text)?;
    let sig = meter.coordinator(|| session.finish(public, &r3)).map_err(text)?;
    Ok(Some(sig))
}

/// A whole run: key generation, then messages "message 0", "message 1", ... signed in turn, each by the first T
/// holders, on attempts from batches of the cell's groups. Each signature is checked by the stock verifiers.
pub fn run(meter: &mut Meter, cell: &Cell, signatures: u64, seeds: Seeds) -> Result<Outcome, String> {
    run_with(meter, cell, signatures, false, seeds)
}

/// The same, and with whole set it goes on after the given number of signatures until the last batch is spent, with
/// no new batch, so that costs per signature are over whole batches.
pub fn run_with(
    meter: &mut Meter,
    cell: &Cell,
    signatures: u64,
    whole: bool,
    seeds: Seeds,
) -> Result<Outcome, String> {
    let c = cell.committee().ok_or("the cell's shape is out of range")?;
    let mut parties = keygen(meter, &c, seeds)?;
    let (helper_keys, mut signers) = keys(meter, cell, &mut parties, seeds)?;
    // The coordinator makes its geometry once, before the first batch.
    meter.book(Phase::Offline);
    let geo = meter.coordinator(|| Geometry::new(cell.m, cell.h, cell.k)).ok_or("geometry")?;
    let (publics, s) = (publics(&parties)?, cell.signers());
    let pk = publics[0].pk().clone();
    let mut out = Outcome { pk, signed: Vec::new(), attempts: 0, void: 0, batches: 0, pool: 0 };
    let (mut handed, mut ready) = (None, Vec::new());
    let mut begun = false;
    loop {
        let made = out.signed.len() as u64;
        if made >= signatures && (!whole || ready.is_empty()) {
            return Ok(out);
        }
        // A batch whose lanes are all void leaves nothing to try, and the next turn prepares another.
        let (Some(h), Some(place)) = (&handed, ready.pop()) else {
            let number = out.batches;
            let h = prepare(meter, cell, &geo, &publics, &helper_keys, &mut signers, number, seeds)?;
            out.batches += 1;
            ready = live(&h);
            // A void lane is an attempt that was made and lost.
            let void = (cell.groups * cell.k - ready.len()) as u64;
            meter.attempts(void, 0);
            out.void += void;
            out.pool = out.pool.max(pool(&h));
            handed = Some(h);
            begun = false;
            continue;
        };
        if !begun {
            meter.begin(Phase::Online);
            begun = true;
        }
        let message = format!("message {made}").into_bytes();
        out.attempts += 1;
        let got = attempt(meter, &publics, h, &mut signers, &s, place, &message)?;
        meter.attempts(1, got.is_some() as u64);
        if let Some(sig) = got {
            meter.signed_stock(&out.pk, b"", &message, &sig);
            out.signed.push((message, sig));
            begun = false;
        }
    }
}
