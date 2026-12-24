//! Runs of key generation in which the adversary carries, changes and writes messages.
use crate::links::Links;
use crate::ring::{SET, minus, pack, plus, unpack, whole_t};
use crate::wire::{self, Final, Heard, Pairs, Proof, final_bytes, public_piece};
use harness::seed::Seeds;
use mldsa::ring::sub;
use mldsa::sample::expand_a;
use nunatak::hash::{Key, Sid};
use nunatak::keygen::{self, Bound, COEFFS, HEAD, Job, Keygen, Listed, Share};
use nunatak::{Abort, Roles};

/// The messages of one round from 2 on, by sender and receiver.
pub type Sent = [[Vec<u8>; 3]; 3];

/// What a party starts from: the number of its caller's draw and the clock.
pub type Start = (u64, u64);

/// One group: the job, the list with its signing keys, the callers' sources and the bytes of an import.
#[derive(Clone)]
pub struct Setting {
    /// The job.
    pub job: Job,
    /// The list.
    pub links: Links,
    /// The sources and lasting secrets.
    pub seeds: Seeds,
    /// The owner's bytes, in an import.
    pub bytes: Vec<Vec<u8>>,
}

/// A party after round 1, with its whole message of this round, unsigned.
pub type Bind = (Bound, Vec<u8>);

/// The parties that take part from round 2 on.
pub struct Run {
    job: Job,
    step: usize,
    states: [Option<Keygen>; 3],
}

impl Setting {
    /// A generation.
    pub fn generation(roles: Roles, seeds: Seeds) -> Setting {
        Setting { job: Job::Generate(roles), links: Links::signed(seeds), seeds, bytes: Vec::new() }
    }

    /// An import of a stock key.
    pub fn import(seeds: Seeds) -> Setting {
        let bytes = crate::group::split(&crate::group::stock_key(seeds).1, seeds);
        Setting { job: Job::Import, links: Links::signed(seeds), seeds, bytes }
    }

    /// The fresh seed of a draw.
    pub fn fresh(&self, i: usize, draw: u64) -> Key {
        self.seeds.get("fresh", i, draw)
    }

    /// The lasting secret of a party.
    pub fn identity(&self, i: usize) -> Key {
        self.seeds.get("identity", i, 0)
    }

    /// The own seed of a party at a draw.
    pub fn own(&self, i: usize, draw: u64) -> Key {
        wire::own_seed(self.job, i, &self.links.keys, &self.fresh(i, draw), &self.identity(i))
    }

    /// A party after round 0 under a given lasting secret, with its broadcast.
    pub fn start_as(&self, i: usize, identity: &Key, (draw, clock): Start) -> (Listed, Vec<u8>) {
        let (keys, fresh) = (&self.links.keys, self.fresh(i, draw));
        let state = match self.job {
            Job::Generate(roles) => Listed::new(i, roles, keys, &fresh, identity, clock).unwrap(),
            Job::Import => Listed::import(i, &self.bytes[i], keys, &fresh, identity, clock).unwrap(),
        };
        state.round(&[]).unwrap()
    }

    /// The same under its own lasting secret.
    pub fn start(&self, i: usize, start: Start) -> (Listed, Vec<u8>) {
        self.start_as(i, &self.identity(i), start)
    }

    /// Round 1 of a party on three broadcasts, of which it takes the two others.
    pub fn bind(&self, i: usize, state: Listed, hello: &[Vec<u8>; 3]) -> Bind {
        state.bind(&keygen::relay(self.job, 0, hello).unwrap()[i]).unwrap()
    }

    /// A message of round 1 with the signature of the holder of number i on this list.
    pub fn signed(&self, i: usize, message: &[u8]) -> Vec<u8> {
        [message, &self.links.token(i, message)].concat()
    }

    /// Round 2 of a party whose caller checks the signatures on both whole messages.
    pub fn checked(&self, i: usize, state: Bound, signed: &[Vec<u8>; 3]) -> Result<(Keygen, Vec<u8>), Abort> {
        let others: Vec<u8> = (0..3).filter(|&j| j != i).flat_map(|j| signed[j].clone()).collect();
        self.links.checked(self.job, i, state, &others)
    }

    /// The broadcasts and the ciphertexts in messages of round 1, signed or not.
    pub fn heard(&self, hello: &[Vec<u8>; 3], messages: &[Vec<u8>; 3]) -> Heard {
        let ciphertexts = [0, 1, 2].map(|i| messages[i][HEAD..HEAD + 1568 * i].to_vec());
        Heard { job: self.job, hello: hello.clone(), ciphertexts }
    }

    /// Rounds 0 to 2 with all messages carried as sent.
    pub fn opened(&self, starts: [Start; 3]) -> Opened {
        let [(s0, h0), (s1, h1), (s2, h2)] = [0, 1, 2].map(|i| self.start(i, starts[i]));
        let hello = [h0, h1, h2];
        let [(b0, m0), (b1, m1), (b2, m2)] =
            [(0, s0), (1, s1), (2, s2)].map(|(i, s)| self.bind(i, s, &hello));
        let signed = [(0, m0), (1, m1), (2, m2)].map(|(i, m)| self.signed(i, &m));
        let after = [(0, b0), (1, b1), (2, b2)].map(|(i, b)| Some(self.checked(i, b, &signed).unwrap()));
        let (run, sent) = Run::new(self.job, after);
        Opened { heard: self.heard(&hello, &signed), signed, run, sent }
    }
}

/// A run after round 2.
pub struct Opened {
    /// Rounds 0 and 1.
    pub heard: Heard,
    /// The signed messages of round 1.
    pub signed: [Vec<u8>; 3],
    /// The parties.
    pub run: Run,
    /// The messages of round 2.
    pub sent: Sent,
}

/// A message of round 1 with another digest in its head, unsigned.
pub fn with_digest_of(i: usize, message: &[u8], other: &[u8]) -> Vec<u8> {
    [&wire::head(i, &other[HEAD - 64..HEAD]), &message[HEAD..HEAD + 1568 * i]].concat()
}

impl Run {
    /// The parties after round 2, and their messages of this round.
    pub fn new(job: Job, after: [Option<(Keygen, Vec<u8>)>; 3]) -> (Run, Sent) {
        let (mut run, mut sent) = (Run { job, step: 2, states: [None, None, None] }, Sent::default());
        for (i, one) in after.into_iter().enumerate() {
            if let Some((state, reply)) = one {
                sent[i] = run.split(i, &reply);
                run.states[i] = Some(state);
            }
        }
        (run, sent)
    }

    fn split(&self, from: usize, mut reply: &[u8]) -> [Vec<u8>; 3] {
        [0, 1, 2].map(|to| {
            let (message, rest) = reply.split_at(keygen::length(self.job, self.step, from, to));
            reply = rest;
            message.to_vec()
        })
    }

    fn input(&self, to: usize, sent: &Sent) -> Vec<u8> {
        [self.step as u8 + 1].into_iter().chain((0..3).flat_map(|from| sent[from][to].clone())).collect()
    }

    fn last(&self) -> bool {
        self.step == if self.job == Job::Import { 3 } else { 8 }
    }

    /// Takes a party out of the run.
    pub fn remove(&mut self, i: usize) -> Option<Keygen> {
        self.states[i].take()
    }

    /// Changes the state of a party.
    pub fn change(&mut self, i: usize, with: impl FnOnce(Keygen) -> Keygen) {
        self.states[i] = self.states[i].take().map(with);
    }

    /// The next round at each party in the run. It ends at the first refusal.
    pub fn round(&mut self, sent: &Sent) -> Result<Sent, Abort> {
        let inputs = [0, 1, 2].map(|to| self.input(to, sent));
        self.step += 1;
        let mut next = Sent::default();
        for i in 0..3 {
            if let Some(state) = self.states[i].take() {
                let (state, reply) = state.round(&inputs[i])?;
                next[i] = self.split(i, &reply);
                self.states[i] = Some(state);
            }
        }
        Ok(next)
    }

    /// The last delivery at each party in the run.
    pub fn finish(mut self, sent: &Sent) -> [Option<Result<Share, Abort>>; 3] {
        [0, 1, 2].map(|i| self.states[i].take().map(|state| state.finish(&self.input(i, sent))))
    }

    /// All further rounds. The network sees the messages of each round with its number, and may change them.
    pub fn rest(
        mut self,
        mut sent: Sent,
        mut network: impl FnMut(usize, &mut Sent),
    ) -> Result<[Option<Result<Share, Abort>>; 3], Abort> {
        loop {
            network(self.step, &mut sent);
            if self.last() {
                return Ok(self.finish(&sent));
            }
            sent = self.round(&sent)?;
        }
    }

    /// The same for a run in which all three finish, with the messages of each round from 2 on.
    pub fn recorded(self, sent: Sent) -> (Vec<Share>, Vec<Sent>) {
        let mut record = Vec::new();
        let ended = self.rest(sent, |_, sent| record.push(sent.clone())).unwrap();
        (ended.into_iter().map(|s| s.unwrap().unwrap()).collect(), record)
    }

    /// All further rounds with all messages carried as sent, and the shares of the parties in the run.
    pub fn carried(self, sent: Sent) -> Result<Vec<Share>, Abort> {
        self.rest(sent, |_, _| ())?.into_iter().flatten().collect()
    }
}

/// Piece j of a generation, from its pair key and the messages of rounds 2 and 3 between the signers.
pub fn piece(pairs: &Pairs, roles: Roles, j: usize, record: &[Sent]) -> Vec<u32> {
    let Roles { dealer, first, second } = roles;
    if j != dealer {
        return pairs.piece(j);
    }
    let d =
        |step, from, to| unpack(&pairs.opened(step, from, to, &record[step - 2][from][to])[64..], COEFFS, 23);
    let x = pairs.digits(j);
    let digits: Vec<u32> = (0..COEFFS).map(|c| sub(3 * x[2 * c] + x[2 * c + 1], 4)).collect();
    plus(&plus(&d(2, first, second), &d(3, second, first)), &digits)
}

/// All values of a generation, which follow from sid and the three pair keys. Whoever holds these can send a party
/// each message of both its peers.
pub struct Whole {
    pairs: Pairs,
    roles: Roles,
    held: [Vec<u8>; 3],
    statements: [Vec<u8>; 3],
    proofs: Vec<(Vec<u8>, Vec<u8>)>,
    finals: Vec<[Final; 2]>,
    pieces: [Vec<u32>; 3],
    rho: [Key; 3],
    t: [Vec<u32>; 3],
}

fn xor(a: &Key, b: &Key) -> Key {
    std::array::from_fn(|i| a[i] ^ b[i])
}

impl Whole {
    /// The honest run on these pair keys.
    pub fn new(pairs: &Pairs, roles: Roles) -> Whole {
        let (a, b, c) = (roles.a(), roles.b(), roles.c());
        let (xa, xb, xc) = (pairs.digits(a), pairs.digits(b), pairs.digits(c));
        let o1 = pairs.dealt(a);
        let o2 = wire::dealt_second(&xa, &xb, &o1);
        let (sa, sb) = (pairs.piece(a), pairs.piece(b));
        let (u1, u2) = (wire::dealt_factors(&o1), wire::dealt_factors(&o2));
        let d = |u: &[u32], s: &[u32]| -> Vec<u32> {
            (0..s.len()).map(|i| wire::signer_value(u, s, i, xc[2 * i], xc[2 * i + 1])).collect()
        };
        let (d1, d2) = (d(&u1, &sa), d(&u2, &sb));
        let v: Vec<u32> = xc.iter().flat_map(|&x| wire::digit_factors(x)).collect();
        let mut held: [Vec<u8>; 3] = Default::default();
        (held[roles.first], held[roles.second]) = (pairs.held(a, &o1), pairs.held(b, &o2));
        let tables = [
            (wire::bits_first(&xa), &o1, wire::bits_second(&xb), &o2),
            (u1, &sa, v.clone(), &d1),
            (u2, &sb, v, &d2),
        ];
        let (mut proofs, mut finals) = (Vec::new(), Vec::new());
        for (p, (u, l1, v, l2)) in tables.iter().enumerate() {
            let proof = Proof::new(pairs, roles, p);
            let salt = (p > 0).then(|| &held[proof.parties[0]][..]);
            let (chain, levels) = proof.prove(u, v, &pack(l2, 23), salt);
            finals.push([proof.first(u, l1, &chain), proof.second(v, l2, &chain, &levels)]);
            proofs.push((chain, levels));
        }
        let statements = [&o2, &d1, &d2].map(|l| pack(l, 23));
        let mut pieces: [Vec<u32>; 3] = Default::default();
        pieces[c] = minus(&minus(&pairs.key(), &sa), &sb);
        (pieces[a], pieces[b]) = (sa, sb);
        let rho = [0, 1, 2].map(|j| pairs.rho(j));
        let matrix = expand_a(SET, &xor(&xor(&rho[0], &rho[1]), &rho[2]));
        let t = [0, 1, 2].map(|j| public_piece(&matrix, &pieces[j]));
        Whole { pairs: pairs.clone(), roles, held, statements, proofs, finals, pieces, rho, t }
    }

    /// Changes the pieces of rho and t that party v lacks, so that v ends with this rho and this t.
    pub fn aim(&mut self, v: usize, rho: &Key, t: &[u32]) {
        let (j, k, matrix) = ((v + 1) % 3, (v + 2) % 3, expand_a(SET, rho));
        self.rho[v] = xor(&xor(rho, &self.rho[j]), &self.rho[k]);
        (self.t[j], self.t[k]) =
            (public_piece(&matrix, &self.pieces[j]), public_piece(&matrix, &self.pieces[k]));
        self.t[v] = minus(&minus(t, &self.t[j]), &self.t[k]);
    }

    /// The message from one party to another in a round from 2 to 8.
    pub fn message(&self, step: usize, from: usize, to: usize) -> Vec<u8> {
        let Roles { dealer, first, second } = self.roles;
        let role = |i: usize| {
            if i == dealer {
                'd'
            } else if i == first {
                '1'
            } else {
                '2'
            }
        };
        let whole = |p: usize| [&self.statements[p][..], &self.proofs[p].1].concat();
        let end = |p: usize, verifier: usize| final_bytes(&self.finals[p][verifier]);
        let rho = || self.pairs.opening(from, to, 0, &self.rho[to]);
        let t = || self.pairs.opening(from, to, 1, &pack(&self.t[to], 23));
        let (chain, body) = match (step, role(from), role(to)) {
            (2, 'd', '2') => (None, whole(0)),
            (2, 'd', _) => (None, self.proofs[0].0.clone()),
            (2, '1', '2') => (None, [self.held[first].clone(), whole(1)].concat()),
            (2, '1', _) => (None, self.proofs[1].0.clone()),
            (3, '2', 'd') => (Some(1), [self.proofs[2].0.clone(), end(1, 1)].concat()),
            (3, '2', _) => (Some(0), [self.held[second].clone(), whole(2), end(0, 1)].concat()),
            (3, 'd', '2') => (Some(1), end(1, 0)),
            (3, '1', '2') => (Some(0), end(0, 0)),
            (4, 'd', '1') => (Some(2), end(2, 0)),
            (4, '1', 'd') => (Some(2), end(2, 1)),
            (5, '1' | '2', _) => (None, rho()),
            (6, 'd', _) => (None, [rho(), t()].concat()),
            (7, '1' | '2', _) => (None, t()),
            (8, _, _) => {
                let all = xor(&xor(&self.rho[0], &self.rho[1]), &self.rho[2]);
                let sum = plus(&plus(&self.t[0], &self.t[1]), &self.t[2]);
                let echo = self.pairs.echo(from, to, &all, &sum, &self.pieces[3 - from - to]);
                (None, [echo, self.pairs.seal(to, &self.pieces[to])].concat())
            }
            _ => return Vec::new(),
        };
        let heads = [&self.held[from][..], chain.map_or(&[], |p: usize| &self.proofs[p].0[..])].concat();
        self.pairs.sealed(step, from, to, &heads, &body)
    }

    /// Takes party v alone from round 2 to its share, on the messages of both its peers.
    pub fn lead(&self, v: usize, state: Keygen) -> Result<Share, Abort> {
        let mut run = Run { job: Job::Generate(self.roles), step: 2, states: [None, None, None] };
        run.states[v] = Some(state);
        let peers = |step: usize, sent: &mut Sent| {
            (0..3).filter(|&from| from != v).for_each(|from| sent[from][v] = self.message(step, from, v));
        };
        run.rest(Sent::default(), peers)?[v].take().unwrap()
    }
}

/// Two corrupt peers end a generation at the honest party v under a given public key and t0. They run rounds 0 and 1
/// by the steps, and write all later messages from their own seeds. It gives the share of v and sid.
pub fn under_any_key(
    setting: &Setting,
    v: usize,
    starts: [Start; 3],
    pk: &[u8],
    t0: &[u32],
) -> Result<(Share, Sid), Abort> {
    let Job::Generate(roles) = setting.job else { return Err(Abort::Order) };
    let Opened { heard, mut run, .. } = setting.opened(starts);
    let peers = [(v + 1) % 3, (v + 2) % 3].map(|i| (i, setting.own(i, starts[i].0)));
    let mut whole = Whole::new(&heard.pairs_of(&peers), roles);
    whole.aim(v, pk[..32].try_into().unwrap(), &whole_t(pk, t0));
    Ok((whole.lead(v, run.remove(v).unwrap())?, heard.sid()))
}
