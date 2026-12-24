//! Honest parties with their callers: key generation and import on signed links, batches and signing.
use crate::links::{self, Caller, Links};
use crate::ring::SET;
use harness::seed::Seeds;
use nunatak::engine::Plan;
use nunatak::hash::{self, Key};
use nunatak::keygen::{self, Job, Listed, Share};
use nunatak::party::{Approval, Party, Signed};
use nunatak::{Abort, Roles};

/// The roles of the plays, unless a play names others: dealer 2, first signer 0 and second signer 1.
pub const ROLES: Roles = Roles { dealer: 2, first: 0, second: 1 };

/// All rounds of a key generation or an import. The network sees the inputs of each round (the last delivery has
/// the number of rounds), and may change them.
pub fn run(
    job: Job,
    mut callers: Vec<Caller>,
    mut network: impl FnMut(usize, &mut Vec<Vec<u8>>),
) -> Result<Vec<Share>, Abort> {
    let rounds = if matches!(job, Job::Import) { 4 } else { 9 };
    let mut inputs = vec![Vec::new(); 3];
    for step in 0..rounds {
        let (mut next, mut replies) = (Vec::new(), Vec::new());
        for (caller, input) in callers.into_iter().zip(&inputs) {
            let (caller, reply) = caller.round(input)?;
            next.push(caller);
            replies.push(reply);
        }
        inputs = links::relay(job, step, &replies)?;
        network(step + 1, &mut inputs);
        callers = next;
    }
    callers.into_iter().zip(&inputs).map(|(caller, input)| caller.finish(input)).collect()
}

/// A party on the own seed that plays outside key generation give it, a digest of its fresh seed alone.
pub fn drawn(state: Listed, (fresh, identity): (Key, Key), clock: u64) -> Listed {
    let long = hash::digest(&identity, &[b"nunatak/keygen-identity", &fresh[..]].concat());
    state.reseeded(long[..32].try_into().unwrap(), clock)
}

/// The shares of an honest key generation.
pub fn generated(seeds: Seeds) -> Vec<Share> {
    let (links, job) = (Links::signed(seeds), Job::Generate(ROLES));
    let fresh = |i| (seeds.get("keygen", i, 0), seeds.get("identity", i, 0));
    let state =
        |i| drawn(Listed::new(i, ROLES, &links.keys, &fresh(i).0, &fresh(i).1, 0).unwrap(), fresh(i), 0);
    run(job, Caller::all(&links, job, (0..3).map(state).collect()), |_, _| ()).unwrap()
}

/// A stock key pair.
pub fn stock_key(seeds: Seeds) -> (Vec<u8>, Vec<u8>) {
    let (mut pk, mut sk) = (vec![0; SET.pk_len()], vec![0; SET.sk_len()]);
    assert!(mldsa::keygen(SET, &seeds.get("key", 0, 0), &mut pk, &mut sk));
    (pk, sk)
}

/// The bytes that the owner of a stock key hands to each party.
pub fn split(sk: &[u8], seeds: Seeds) -> Vec<Vec<u8>> {
    let bytes = keygen::split(sk, &seeds.get("split", 0, 0), &Links::signed(seeds).keys).unwrap();
    bytes.iter().map(|b| b.to_vec()).collect()
}

/// The three parties of an import with their callers, each on the bytes that reached it.
pub fn importers(bytes: &[Vec<u8>], seeds: Seeds) -> Result<Vec<Caller>, Abort> {
    let links = Links::signed(seeds);
    let fresh = |i| (seeds.get("import", i, 0), seeds.get("identity", i, 0));
    let state = |i: usize| {
        Listed::import(i, &bytes[i], &links.keys, &fresh(i).0, &fresh(i).1, 0).map(|s| drawn(s, fresh(i), 0))
    };
    let states = (0..3).map(state).collect::<Result<Vec<Listed>, Abort>>()?;
    Ok(Caller::all(&links, Job::Import, states))
}

/// An honest party with its caller's source and clock. Each batch takes the next draw and a later time.
pub struct Host {
    /// The party.
    pub party: Party,
    /// The number of the next draw from the source.
    pub draw: u64,
    /// The clock.
    pub clock: u64,
    number: usize,
    seeds: Seeds,
}

impl Host {
    /// A new process on a share.
    pub fn start(share: &Share, seeds: Seeds) -> Host {
        Host { party: Party::from_share(share).unwrap(), draw: 0, clock: 0, number: share.party(), seeds }
    }

    /// The three parties of a group, each in a new process.
    pub fn all(shares: &[Share], seeds: Seeds) -> Vec<Host> {
        shares.iter().map(|s| Host::start(s, seeds)).collect()
    }

    /// A restart: the memory is empty, and source and clock go on.
    pub fn restart(&mut self, share: &Share) {
        self.party = Party::from_share(share).unwrap();
    }

    fn next(&mut self) -> ([u8; 32], u64) {
        (self.draw, self.clock) = (self.draw + 1, self.clock + 1);
        (self.seeds.get("batch", self.number, self.draw - 1), self.clock - 1)
    }

    /// E1's first message of a batch.
    pub fn begin(&mut self, plan: Plan) -> Result<Vec<u8>, Abort> {
        let (seed, clock) = self.next();
        self.party.begin(plan, &seed, clock)
    }

    /// E2's answer to a plan.
    pub fn join(&mut self, roles: Roles, message: &[u8]) -> Result<Vec<u8>, Abort> {
        let (seed, clock) = self.next();
        self.party.join(roles, message, &seed, clock)
    }
}

/// One batch among three honest parties. It gives all messages in the order sent: the plan, the answer, the
/// request, the dealer's message and the messages of the exchange.
pub fn batch(hosts: &mut [Host], plan: Plan) -> Result<Vec<Vec<u8>>, Abort> {
    let Roles { dealer, first, second } = plan.roles;
    let roles = plan.roles;
    let mut sent = vec![hosts[first].begin(plan)?];
    sent.push(hosts[second].join(roles, &sent[0])?);
    sent.push(hosts[first].party.ask(&sent[1])?);
    sent.push(hosts[dealer].party.deal(roles, &sent[2])?);
    let mut next = Some(hosts[first].party.dealt(&sent[3])?);
    let mut to = second;
    while let Some(message) = next {
        next = hosts[to].party.exchange(&message)?;
        sent.push(message);
        to = first + second - to;
    }
    Ok(sent)
}

/// How a session between honest signers ended.
pub struct Session {
    /// The signature, or None if E1 had no attempt left.
    pub signature: Option<Vec<u8>>,
    /// All frames in the order sent.
    pub sent: Vec<Vec<u8>>,
}

/// One session between honest signers on a message with an empty context, width attempts at a time.
pub fn session(
    hosts: &mut [Host],
    roles: Roles,
    approval: &mut Approval,
    message: &[u8],
    width: usize,
) -> Result<Session, Abort> {
    let mut sent = Vec::new();
    let mut out = hosts[roles.first].party.sign(roles, b"", message, width).map(Signed::Send);
    loop {
        match out {
            Ok(Signed::Signature(sig)) => return Ok(Session { signature: Some(sig), sent }),
            Ok(Signed::Send(frame)) => {
                let reply = hosts[roles.second].party.cosign(approval, &frame)?;
                out = hosts[roles.first].party.signing(&reply);
                sent.extend([frame, reply]);
            }
            Err(Abort::Used) => return Ok(Session { signature: None, sent }),
            Err(why) => return Err(why),
        }
    }
}

/// M' of FIPS 204 for an empty context.
pub fn formatted(message: &[u8]) -> Vec<u8> {
    [&[0, 0], message].concat()
}
