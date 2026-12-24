//! A party that cheats, for the tests of refusals. The library builds without it unless the feature cheat is on.
use super::{Party, Run};
use crate::adder::Role;
use crate::keys::Keys;
use crate::link::{self, Fact, Kind, Reply, Reported, Request, encrypt_named};
use crate::params::{LIMIT, PARTIES};
use crate::sign::Low;

/// A way for a party to cheat, for tests: it acts in each session of the kind in which it holds the role.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Lie {
    /// Flips a bit of the plain message to another role in the reply of a round, after the party has computed
    /// it: the party goes on from its true values.
    Flip {
        /// The kind of session.
        kind: Kind,
        /// The cheater's role.
        role: Role,
        /// The round of the reply.
        round: usize,
        /// The place of the receiving role: 0 for D, 1 for E1, 2 for E2.
        to: usize,
        /// The byte.
        at: usize,
        /// The bit of that byte.
        bit: u8,
    },
    /// Replaces the plain message to another role in the reply of a round.
    Replace {
        /// The kind of session.
        kind: Kind,
        /// The cheater's role.
        role: Role,
        /// The round of the reply.
        round: usize,
        /// The place of the receiving role.
        to: usize,
        /// The message sent instead.
        with: Vec<u8>,
    },
    /// Appends bytes to the plain message to another role in the reply of a round.
    Append {
        /// The kind of session.
        kind: Kind,
        /// The cheater's role.
        role: Role,
        /// The round of the reply.
        round: usize,
        /// The place of the receiving role.
        to: usize,
        /// The bytes appended.
        with: Vec<u8>,
    },
    /// Writes bytes over the plain message to another role in the reply of a round, from a place on.
    Write {
        /// The kind of session.
        kind: Kind,
        /// The cheater's role.
        role: Role,
        /// The round of the reply.
        round: usize,
        /// The place of the receiving role.
        to: usize,
        /// The place of the first byte.
        at: usize,
        /// The bytes written.
        with: Vec<u8>,
    },
    /// As D, deals the first product of the last exchange false on 64 coordinates, which flips a bit of their
    /// rounding, and goes on from the false value, so that only D's own proof fails.
    FalseDeal,
    /// As E2 in step 8, releases a nonce whose passing attempt fails (T3), with true values and a valid tag.
    FalseRelease,
    /// Refuses each request (Order) from a round on.
    Mute {
        /// The kind of session.
        kind: Kind,
        /// The cheater's role.
        role: Role,
        /// The first round that it refuses.
        round: usize,
    },
    /// Reports a false rounding of each nonce, under its own valid cookie and MACs.
    FalseRounding,
    /// Reports each fact with a false MAC to every other party.
    FalseMacs,
    /// As E1 in step 7, claims that a passing attempt failed (T1) on its first polynomial, with that polynomial's
    /// true values and a valid tag.
    FalseFailure,
    /// As E2 in step 8, claims that a nonce whose attempt passes (T3) fails it on its first polynomial.
    FalseRefusal,
    /// As E1 in step 7, claims that a passing attempt failed (T2), with all of its psi' and a valid tag.
    FalseHints,
    /// As E1 in step 7, claims that the first attempt of each nonce passed, whatever its tests say, with true values
    /// and valid tags.
    FalsePass,
    /// Never says that its part of a session has ended, and answers each further request with an empty reply.
    Linger,
    /// As E2 in step 8, releases every passing nonce, whether or not the lower ones have failed.
    EagerRelease,
    /// Pads each reply with false reports, more than its session can give.
    PadReports,
    /// Names another request than the one that each reply answers.
    NameOther,
}

impl Party {
    /// Makes the party cheat, for tests.
    pub fn cheat(&mut self, lie: Lie) {
        self.lie = Some(lie);
    }

    /// The pair that an evaluator holds on the other's proof, for the tests of wiping.
    pub fn held_pair(&self) -> Option<[u8; 64]> {
        self.cache.as_ref().map(|run| crate::check::pair_bytes(&run.other_pair))
    }

    /// Whether the party refuses this request's round by [Lie::Mute].
    pub(super) fn muted(&self, req: &Request) -> bool {
        let lie = match &self.lie {
            Some(Lie::Mute { kind, role, round }) => (*kind, *role, *round),
            _ => return false,
        };
        let (session, at) = match req {
            Request::Start(s, _) => (s, 0),
            Request::Replay(s, _, d) => (s, d.len()),
            Request::Next(_, _) => match &self.cache {
                Some(run) => (&run.session, run.round + 1),
                None => return false,
            },
        };
        session.kind == lie.0 && session.role_of(self.keys.me) == Some(lie.1) && at >= lie.2
    }

    /// Whether the party lingers: it is asked for the next round of a session whose part it has ended.
    pub(super) fn lingers(&self, req: &Request) -> bool {
        match (req, &self.cache) {
            (Request::Next(_, _), Some(run)) => run.done && self.lie == Some(Lie::Linger),
            _ => false,
        }
    }

    /// A lie of the name: the reply names another request than the one that it answers.
    pub(super) fn name_other(&self, reply: &mut Reply) {
        if self.lie == Some(Lie::NameOther) {
            reply.answers[0] ^= 1;
        }
    }

    /// The reply with the changes of the party's lie.
    pub(super) fn lied(&mut self, reply: Reply) -> Reply {
        match &mut self.cache {
            Some(run) => run.apply(&self.keys, reply, &self.lie),
            None => reply,
        }
    }
}

/// The verdict of (T1) and (T2) that E1 claims in step 7.
pub(super) fn low_verdict(lie: &Option<Lie>, verdict: Low) -> Low {
    match (lie, verdict) {
        (Some(Lie::FalsePass), _) => Low::Pass,
        (Some(Lie::FalseHints), Low::Pass) => Low::Hints,
        (Some(Lie::FalseFailure), Low::Pass) => Low::Window(0),
        _ => verdict,
    }
}

/// The verdict of (T3) that E2 claims in step 8.
pub(super) fn high_verdict(lie: &Option<Lie>, verdict: Option<usize>) -> Option<usize> {
    match (lie, verdict) {
        (Some(Lie::FalseRefusal), None) => Some(0),
        (Some(Lie::FalseRelease), _) => None,
        _ => verdict,
    }
}

/// Whether E2 releases a nonce that passes in step 8.
pub(super) fn releases(lie: &Option<Lie>, free: bool) -> bool {
    free || *lie == Some(Lie::EagerRelease)
}

impl Run {
    /// The run with the party's lie, for the steps that it acts in.
    pub(super) fn lying(mut self, lie: &Option<Lie>) -> Run {
        self.lie = lie.clone();
        self.adder.false_deal = *lie == Some(Lie::FalseDeal);
        self
    }

    /// Keeps the plain message to the role in place l, which a lie may change.
    pub(super) fn keep_plain(&mut self, l: usize, plain: &[u8]) {
        zeroize::Zeroize::zeroize(&mut self.plain_sent[l]);
        self.plain_sent[l] = plain.to_vec();
    }

    /// A test's lie on the reply just made: a changed plain message, encrypted again under the same view (the
    /// cheater holds the pair key), or false reports.
    fn apply(&mut self, keys: &Keys, mut reply: Reply, lie: &Option<Lie>) -> Reply {
        let (kind, role) = (self.session.kind, self.role);
        match lie {
            Some(Lie::Flip { kind: k, role: r, round, to, at, bit }) => {
                if *k == kind && *r == role && *round == self.round && reply.out[*to].is_some() {
                    let mut plain = self.plain_sent[*to].clone();
                    if *at < plain.len() {
                        plain[*at] ^= 1 << (bit % 8);
                    }
                    self.reencrypt(keys, &mut reply, *to, plain);
                }
            }
            Some(Lie::Replace { kind: k, role: r, round, to, with }) => {
                if *k == kind && *r == role && *round == self.round && reply.out[*to].is_some() {
                    self.reencrypt(keys, &mut reply, *to, with.clone());
                }
            }
            Some(Lie::Append { kind: k, role: r, round, to, with }) => {
                if *k == kind && *r == role && *round == self.round && reply.out[*to].is_some() {
                    let plain = [&self.plain_sent[*to][..], with].concat();
                    self.reencrypt(keys, &mut reply, *to, plain);
                }
            }
            Some(Lie::Write { kind: k, role: r, round, to, at, with }) => {
                if *k == kind && *r == role && *round == self.round && reply.out[*to].is_some() {
                    let mut plain = self.plain_sent[*to].clone();
                    for i in 0..with.len() {
                        if at + i < plain.len() {
                            plain[at + i] = with[i];
                        }
                    }
                    self.reencrypt(keys, &mut reply, *to, plain);
                }
            }
            Some(Lie::FalseRounding) => {
                for i in 0..reply.report.len() {
                    if let Fact::Rounding(nu, g) = &reply.report[i].fact {
                        let mut g = g.clone();
                        g[0] = (g[0] + 1) % 8;
                        let fact = Fact::Rounding(*nu, g);
                        reply.report[i] = self.reported_one(keys, &fact);
                    }
                }
            }
            Some(Lie::PadReports) => {
                let fact = Fact::High(LIMIT - 1);
                for _ in 0..self.session.items.len() + self.session.nonces().len() + 1 {
                    reply.report.push(self.reported_one(keys, &fact));
                }
            }
            Some(Lie::Linger) => {
                // The last reply does not say so, and later requests get empty replies.
                reply.done = false;
            }
            Some(Lie::FalseMacs) => {
                for i in 0..reply.report.len() {
                    for x in 0..PARTIES {
                        reply.report[i].directed[x][0] ^= 1;
                    }
                }
            }
            _ => {}
        }
        reply
    }

    /// Sends another plain message to the role in place to, under the same view.
    fn reencrypt(&mut self, keys: &Keys, reply: &mut Reply, to: usize, mut plain: Vec<u8>) {
        let party = self.parties[to];
        let encrypted =
            encrypt_named(&keys.pair[party], &keys.names[party], &self.view, self.me, party, &plain);
        zeroize::Zeroize::zeroize(&mut plain);
        self.sent[to] = Some(encrypted.clone());
        reply.out[to] = Some(encrypted);
    }

    /// A fact as a report, with the party's cookie and MACs.
    fn reported_one(&self, keys: &Keys, fact: &Fact) -> Reported {
        let mut directed = [[0u8; 32]; PARTIES];
        for x in 0..PARTIES {
            if x != self.me && !keys.lacks[x] {
                directed[x] = link::directed(&keys.pair[x], &keys.kd, &self.mu, self.me, x, fact);
            }
        }
        Reported {
            fact: fact.clone(),
            cookie: link::cookie(&keys.cookie, &keys.kd, &self.mu, fact),
            directed,
        }
    }
}
