//! The caller's part in key generation: it starts its party on the three identity keys, authenticates its party's
//! reply of round 1 whole, and checks the two others' replies before round 2. Signed links are the model of a caller.
#![allow(dead_code)]
use harness::seed::Seeds;
use mldsa::Set;
use nunatak::keygen::{self, Bound, HEAD, Job, Keygen, Listed, Share};
use nunatak::{Abort, Roles};

const SET: Set = Set::MlDsa87;
/// The context of the signatures on replies of round 1.
const CONTEXT: &[u8] = b"nunatak/links";

/// How replies of round 1 are authenticated.
#[derive(Clone, Copy, PartialEq)]
pub enum Form {
    /// By a signature of the sender.
    Signed,
    /// Not at all, which no caller may do.
    Unsigned,
}

/// What one caller knows of the three identities.
#[derive(Clone)]
pub struct Links {
    /// The form of the authentication.
    pub form: Form,
    /// The public identity keys, by party.
    pub keys: [Vec<u8>; 3],
    /// The secret keys of signed links, by party; a [Caller] holds its own party's alone.
    pub secrets: [Vec<u8>; 3],
}

impl Links {
    /// Links on which each reply of round 1 goes with a signature of ML-DSA-87, under keys from the seeds "link".
    pub fn signed(seeds: Seeds) -> Links {
        let (mut keys, mut secrets): ([Vec<u8>; 3], [Vec<u8>; 3]) = Default::default();
        for i in 0..3 {
            (keys[i], secrets[i]) = (vec![0; SET.pk_len()], vec![0; SET.sk_len()]);
            assert!(mldsa::keygen(SET, &seeds.get("link", i, 0), &mut keys[i], &mut secrets[i]));
            ct::open_slice(&keys[i]);
        }
        Links { form: Form::Signed, keys, secrets }
    }

    /// Links with no authentication, for runs that read, count or change the crate's own bytes alone, such as vectors
    /// and tests of later rounds. The seeds "link" stand for the identity keys.
    pub fn unsigned(seeds: Seeds) -> Links {
        let mut keys: [Vec<u8>; 3] = Default::default();
        for i in 0..3 {
            keys[i] = seeds.get::<32>("link", i, 0).to_vec();
            ct::open_slice(&keys[i]);
        }
        Links { form: Form::Unsigned, keys, secrets: Default::default() }
    }

    /// Bytes of the authentication of one reply.
    pub fn token_len(&self) -> usize {
        if self.form == Form::Signed { SET.sig_len() } else { 0 }
    }

    /// The authentication of some bytes under the key of a party.
    pub fn token(&self, party: usize, bytes: &[u8]) -> Vec<u8> {
        let mut token = vec![0; self.token_len()];
        if self.form == Form::Signed {
            assert!(mldsa::sign(SET, &self.secrets[party], CONTEXT, bytes, &[0; 32], &mut token));
        }
        token
    }

    /// True if a token authenticates the bytes under the key of a party.
    pub fn holds(&self, party: usize, bytes: &[u8], token: &[u8]) -> bool {
        self.form == Form::Unsigned || mldsa::verify(SET, &self.keys[party], CONTEXT, bytes, token)
    }

    /// Round 1 of a party: its whole reply, then the token on it.
    pub fn bind(&self, party: usize, state: Listed, input: &[u8]) -> Result<(Bound, Vec<u8>), Abort> {
        let (state, mut reply) = state.bind(input)?;
        let token = self.token(party, &reply);
        reply.extend_from_slice(&token);
        Ok((state, reply))
    }

    /// Round 2 of a party, on the others' messages in increasing order of party: Mac if a token fails. On unsigned
    /// links the input is cut once, so that the crate judges the lengths.
    pub fn checked(
        &self,
        job: Job,
        party: usize,
        state: Bound,
        input: &[u8],
    ) -> Result<(Keygen, Vec<u8>), Abort> {
        if self.form == Form::Unsigned {
            let n = HEAD + keygen::length(job, 1, (party == 0) as usize, party);
            let (first, second) = input.split_at(n.min(input.len()));
            return state.checked(first, second);
        }
        let (mut replies, mut rest) = (Vec::new(), input);
        for from in (0..3).filter(|&from| from != party) {
            let n = HEAD + keygen::length(job, 1, from, party);
            let (reply, after) = rest.split_at_checked(n).ok_or(Abort::Malformed)?;
            let (token, after) = after.split_at_checked(self.token_len()).ok_or(Abort::Malformed)?;
            if !self.holds(from, reply, token) {
                return Err(Abort::Mac);
            }
            replies.push(reply);
            rest = after;
        }
        if !rest.is_empty() {
            return Err(Abort::Malformed);
        }
        state.checked(replies[0], replies[1])
    }
}

/// A party's state, before or after round 1's binding.
pub enum State {
    /// At rounds 0 and 1.
    Listed(Listed),
    /// From round 3 on.
    Open(Keygen),
    /// At round 2.
    Bound(Bound),
}

/// A party with its caller, so that every round goes from bytes to bytes.
pub struct Caller {
    /// What the caller knows of the identities.
    pub links: Links,
    /// The run's roles, or none for an import. A Job would carry the unset room of an import's roles along.
    pub roles: Option<Box<Roles>>,
    /// The party's number.
    pub party: usize,
    /// The rounds that it has run.
    pub step: usize,
    /// The party.
    pub state: State,
}

impl Caller {
    /// The callers of parties 0, 1 and 2 before round 0, each with the secret key of its own party. The parties were
    /// started on the keys of these links.
    pub fn all(links: &Links, job: Job, states: Vec<Listed>) -> Vec<Caller> {
        let one = |(party, s): (usize, Listed)| {
            let mut own = Links { form: links.form, keys: links.keys.clone(), secrets: Default::default() };
            own.secrets[party] = links.secrets[party].clone();
            let roles = if let Job::Generate(roles) = job { Some(Box::new(roles)) } else { None };
            Caller { links: own, roles, party, step: 0, state: State::Listed(s) }
        };
        states.into_iter().enumerate().map(one).collect()
    }

    /// The round that is due.
    pub fn round(self, input: &[u8]) -> Result<(Caller, Vec<u8>), Abort> {
        let Caller { links, roles, party, step, state } = self;
        let job = roles.as_deref().map_or(Job::Import, |&roles| Job::Generate(roles));
        let (state, reply) = match state {
            State::Listed(s) if step == 0 => s.round(input).map(|(s, r)| (State::Listed(s), r)),
            State::Listed(s) => links.bind(party, s, input).map(|(s, r)| (State::Bound(s), r)),
            State::Open(s) => s.round(input).map(|(s, r)| (State::Open(s), r)),
            State::Bound(s) => links.checked(job, party, s, input).map(|(s, r)| (State::Open(s), r)),
        }?;
        Ok((Caller { links, roles, party, step: step + 1, state }, reply))
    }

    /// The run's sid, once round 2 has fixed it.
    pub fn sid(&self) -> Option<[u8; 64]> {
        match &self.state {
            State::Open(s) => s.sid(),
            _ => None,
        }
    }

    /// The last delivery.
    pub fn finish(self, input: &[u8]) -> Result<Share, Abort> {
        match self.state {
            State::Open(s) => s.finish(input),
            _ => Err(Abort::Order),
        }
    }
}

/// The coordinator's work: after round 1 it gives each party the others' messages, and else it is keygen::relay.
pub fn relay(job: Job, step: usize, replies: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
    if step != 1 {
        return keygen::relay(job, step, replies);
    }
    if replies.len() != 3 {
        return Err(Abort::Malformed);
    }
    let others = |to: usize| (0..3).filter(|&j| j != to).flat_map(|j| replies[j].iter().copied()).collect();
    Ok((0..3).map(others).collect())
}
