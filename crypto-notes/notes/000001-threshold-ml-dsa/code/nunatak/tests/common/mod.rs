//! What tests, the demo and the benchmark share: three parties from a stock key, and the rounds of a batch and of
//! signing through the meter, with E1's calls as the coordinator's work (Meter::hosted_by counts it to E1).
#![allow(dead_code)]
pub mod links;

use harness::seed::Seeds;
use harness::{Meter, Phase, Silence, To};
use links::{Caller, Links};
use mldsa::Set;
use nunatak::keygen::{self, Job, Listed, Share};
use nunatak::party::{Party, Signed};
use nunatak::{Abort, Roles};

/// The three parties and the seeds of a run.
pub struct World {
    /// Parties 0, 1 and 2.
    pub parties: Vec<Party>,
    /// The source of seeds.
    pub seeds: Seeds,
    /// A counter for seeds.
    pub counter: u64,
    /// Bytes of the dealer's parts for E2 that E1 has relayed, each with its four-byte length: before a message, and
    /// in batches that a signature waited for.
    pub relayed: [u64; 2],
    /// The public key.
    pub pk: Vec<u8>,
}

/// A call outside the meter's steps of parties, such as a call of E1, which hosts the coordinator. ct.sh lists what
/// it leaves in dead frames as step 100 and up of the phase.
fn watched<T>(phase: Phase, step: usize, call: impl FnOnce() -> T) -> T {
    ct::watch_stack((phase as usize, 100 + step), call)
}

/// The position among the session's starts of the attempt that a reply of E2 releases, in a reply that E1 has taken.
fn released(reply: &[u8]) -> u64 {
    const RELEASE: u8 = 4;
    let number = |at: usize| u32::from_le_bytes(reply[at..at + 4].try_into().unwrap());
    let mut at = 5;
    while reply[at] != RELEASE {
        at += 9 + number(at + 5) as usize;
    }
    number(at + 1) as u64
}

/// The first failure of a round, as an abort.
pub fn silence<T>(replies: Vec<Result<T, Silence<Abort>>>) -> Result<Vec<T>, Abort> {
    harness::meter::all(replies).map_err(|e| match e.1 {
        Silence::Aborted(a) => a,
        Silence::Dropped => Abort::Order,
    })
}

/// The rounds of key generation or import, then the last delivery, all parties at once.
fn drive(meter: &mut Meter, job: Job, states: Vec<Listed>, links: &Links) -> Result<Vec<Share>, Abort> {
    let steps = match job {
        Job::Generate(_) => 9,
        Job::Import => 4,
    };
    let mut states = Caller::all(links, job, states);
    let mut inputs = vec![Vec::new(); 3];
    for step in 0..steps {
        let moves = meter.round_by_value(&[0, 1, 2], states, To::Each(&inputs), |_, s: Caller, m| s.round(m));
        let (mut next, mut replies) = (Vec::new(), Vec::new());
        for one in silence(moves)? {
            next.push(one.0);
            replies.push(one.1);
        }
        inputs = meter.coordinator(|| links::relay(job, step, &replies))?;
        states = next;
    }
    silence(meter.deliver_by_value(&[0, 1, 2], states, To::Each(&inputs), |_, s: Caller, m| s.finish(m)))
}

/// The shares of a key generation in roles (dealer 2, signers 0 and 1) through the meter, each party with its seed
/// and the secret of its identity from the seeds.
pub fn generated(meter: &mut Meter, seeds: Seeds, links: &Links) -> Result<Vec<Share>, Abort> {
    meter.begin(Phase::Keygen);
    let roles = Roles::new(2, 0, 1).expect("roles");
    let mut states = Vec::new();
    for i in 0..3 {
        let identity: [u8; 32] = seeds.get("identity", i, 0);
        let fresh = seeds.get("keygen", i, 0);
        let state = watched(Phase::Keygen, 0, || Listed::new(i, roles, &links.keys, &fresh, &identity, 0));
        states.push(state.ok_or(Abort::Order)?);
    }
    drive(meter, Job::Generate(roles), states, links)
}

/// The public key of a stock key made from a seed, and the shares of its import through the meter: a dealer splits
/// the key into three uniform pieces, and the parties then agree on pair keys by ML-KEM, on unsigned links.
pub fn imported(meter: &mut Meter, seeds: Seeds) -> (Vec<u8>, Result<Vec<Share>, Abort>) {
    let (mut pk, mut sk) = (vec![0u8; 1952], vec![0u8; 4032]);
    let seed: [u8; 32] = seeds.get("key", 0, 0);
    assert!(mldsa::sign::keygen(Set::MlDsa65, &seed, &mut pk, &mut sk));
    meter.begin(Phase::Keygen);
    let (split, links) = (seeds.get("split", 0, 0), Links::unsigned(seeds));
    let dealt = watched(Phase::Keygen, 1, || keygen::split(&sk, &split, &links.keys)).expect("a stock key");
    let mut states = Vec::new();
    for i in 0..3 {
        let identity: [u8; 32] = seeds.get("identity", i, 0);
        let fresh = seeds.get("import", i, 0);
        let state =
            watched(Phase::Keygen, 2, || Listed::import(i, &dealt[i], &links.keys, &fresh, &identity, 0));
        states.push(state.expect("the dealer's pieces"));
    }
    (pk, drive(meter, Job::Import, states, &links))
}

impl World {
    fn from_shares(shares: Vec<Share>, seeds: Seeds) -> World {
        let pk = shares[0].pk().to_vec();
        ct::open_slice(&pk);
        let mut parties = Vec::new();
        for i in 0..3 {
            let party = watched(Phase::Keygen, 3, || Party::from_share(&shares[i]));
            parties.push(party.expect("a whole key"));
        }
        World { parties, seeds, counter: 0, relayed: [0; 2], pk }
    }

    /// Three parties that make a key with no trusted party (section 7), in the roles (dealer 2, signers 0 and 1), on
    /// unsigned links.
    pub fn generate(meter: &mut Meter, seeds: Seeds) -> Result<World, Abort> {
        Ok(World::from_shares(generated(meter, seeds, &Links::unsigned(seeds))?, seeds))
    }

    /// The same, with a signature on each reply of round 1, as a caller must give one.
    pub fn generate_signed(meter: &mut Meter, seeds: Seeds) -> Result<World, Abort> {
        Ok(World::from_shares(generated(meter, seeds, &Links::signed(seeds))?, seeds))
    }

    /// Three parties that take a stock key made from a seed, which a dealer splits into three uniform pieces; the
    /// parties then agree on pair keys by ML-KEM.
    pub fn import(seeds: Seeds) -> World {
        let (pk, shares) = imported(&mut Meter::new(3), seeds);
        let world = World::from_shares(shares.expect("an honest import"), seeds);
        // The public key is public; the seeds that made it are marked secret.
        ct::open_slice(&pk);
        assert_eq!(world.pk, pk);
        world
    }

    /// One batch of count attempts under roles, through the meter, before any message.
    pub fn batch(&mut self, meter: &mut Meter, roles: Roles, count: usize) -> Result<(), Abort> {
        self.batch_in(Phase::Offline, meter, roles, count)
    }

    /// One batch, with its costs counted in this phase.
    fn batch_in(&mut self, phase: Phase, meter: &mut Meter, roles: Roles, count: usize) -> Result<(), Abort> {
        let (e1, e2, d) = (roles.first, roles.second, roles.dealer);
        self.counter += 1;
        let (seeds, counter) = (self.seeds, self.counter);
        let fresh: [[u8; 32]; 2] = [seeds.get("n1", e1, counter), seeds.get("n2", e2, counter)];
        if phase == Phase::Offline {
            meter.begin(phase);
        } else {
            meter.restart(Phase::Offline);
            meter.book(phase);
        }
        let plan = self.parties[e1].plan(roles, count);
        let first = &mut self.parties[e1];
        let m0 =
            meter.coordinator(|| watched(Phase::Offline, 0, || first.begin(plan, &fresh[0], counter)))?;
        let join = |_: usize, p: &mut Party, m: &[u8]| p.join(roles, m, &fresh[1], counter);
        let n2 = silence(meter.round(&[e2], &mut self.parties, To::All(&m0), join))?.remove(0);
        let first = &mut self.parties[e1];
        let rq = meter.coordinator(|| watched(Phase::Offline, 1, || first.ask(&n2)))?;
        let deal = |_: usize, p: &mut Party, m: &[u8]| p.deal(roles, m);
        let reply = silence(meter.round(&[d], &mut self.parties, To::All(&rq), deal))?.remove(0);
        let first = &mut self.parties[e1];
        let mut message = meter.coordinator(|| watched(Phase::Offline, 2, || first.dealt(&reply)))?;
        // E1's first message opens with the length of the dealer's part for E2 and that part, which E1 relays.
        if message.len() >= 4 {
            self.relayed[(phase == Phase::Online) as usize] +=
                4 + u32::from_le_bytes([message[0], message[1], message[2], message[3]]) as u64;
        }
        let answer = |_: usize, p: &mut Party, m: &[u8]| p.exchange(m)?.ok_or(Abort::Order);
        loop {
            if !self.parties[e1].awaits_reply() {
                let last = |_: usize, p: &mut Party, m: &[u8]| p.exchange(m).map(|_| ());
                silence(meter.deliver(&[e2], &mut self.parties, To::All(&message), last))?;
                break;
            }
            let reply = silence(meter.round(&[e2], &mut self.parties, To::All(&message), answer))?.remove(0);
            let first = &mut self.parties[e1];
            match meter.coordinator(|| watched(Phase::Offline, 3, || first.exchange(&reply)))? {
                Some(m) => message = m,
                None => break,
            }
        }
        meter.store(self.parties[e1].store().max(self.parties[e2].store()));
        Ok(())
    }

    /// Signs a message under roles in sets of width parallel attempts, preparing batches of batch attempts whenever
    /// the signers run out, and checks the signature with the stock verifiers. E2 signs under one approval. A batch
    /// before the first set counts as offline, and one that the signature waits for as online. The meter counts the
    /// attempts up to the one that is released, since later ones cannot give the signature.
    pub fn sign(
        &mut self,
        meter: &mut Meter,
        roles: Roles,
        ctx: &[u8],
        message: &[u8],
        width: usize,
        batch: usize,
    ) -> Result<Vec<u8>, Abort> {
        let (e1, e2) = (roles.first, roles.second);
        let approval = std::sync::Mutex::new(self.parties[e2].approve(roles, ctx, message)?);
        let mut phase = Phase::Offline;
        loop {
            if self.parties[e1].ready(roles) < width {
                self.batch_in(phase, meter, roles, batch)?;
            }
            phase = Phase::Online;
            let before = self.parties[e1].attempts_made();
            meter.begin(Phase::Online);
            let first = &mut self.parties[e1];
            let mut out =
                meter.coordinator(|| watched(Phase::Online, 0, || first.sign(roles, ctx, message, width)));
            let signed = loop {
                let m = match out {
                    Ok(m) => m,
                    Err(Abort::Used) => break None,
                    Err(e) => return Err(e),
                };
                let cosign = |_: usize, p: &mut Party, m: &[u8]| p.cosign(&mut approval.lock().unwrap(), m);
                let reply = silence(meter.round(&[e2], &mut self.parties, To::All(&m), cosign))?.remove(0);
                let first = &mut self.parties[e1];
                match meter.coordinator(|| watched(Phase::Online, 1, || first.signing(&reply))) {
                    Ok(Signed::Send(next)) => out = Ok(next),
                    Ok(Signed::Signature(sig)) => break Some((sig, released(&reply))),
                    Err(e) => out = Err(e),
                }
            };
            let made = self.parties[e1].attempts_made() - before;
            if let Some((sig, position)) = signed {
                meter.attempts(position + 1, 1);
                meter.signed_stock(&self.pk, ctx, message, &sig);
                return Ok(sig);
            }
            meter.attempts(made, 0);
            self.batch_in(phase, meter, roles, batch)?;
        }
    }
}
