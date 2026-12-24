//! Accounts, and certificates on them.
use super::Blame;
use super::Coordinator;
use super::Got;
use super::Job;
use super::Turn;
use super::after::Sums;
use super::body_for;
use super::led;
use super::run::Run;
use crate::letter;
use crate::watch::Inquiry;
use crate::watch::Watch;
use seed_engine::Set;
use seed_engine::firm::Data;
use seed_engine::firm::Fault;
use seed_engine::firm::account;
use seed_engine::firm::account::Account;
use seed_engine::firm::certificate;
use seed_engine::firm::claims::Roster;
use seed_engine::firm::claims::SIGNATURE_BYTES;
use seed_engine::firm::claims::Tag;
use seed_engine::firm::spot;
use seed_engine::firm::spot::Signed;
use seed_engine::firm::spot::Spot;
use seed_engine::hash::Digest;
use seed_engine::program::Ring;
use seed_engine::program::members;

/// What the accounts end.
pub enum Then {
    Batch(Box<Watch>),
    Lanes(Box<Run>, Sums),
    Dispute(Box<Run>),
}

/// Accounts in work. They are empty until the provers have answered.
pub struct Trial {
    inquiry: Inquiry,
    accounts: Option<Vec<Account>>,
    blame: Blame,
    then: Then,
}

/// The call for signed values or points, the certificate before them, what they are signed on, and their rings.
pub struct Exhibit {
    pub body: Vec<u8>,
    pub head: Vec<u8>,
    pub tag: Tag,
    pub on: Digest,
    pub rings: Vec<Ring>,
}

/// The values on each account, with their senders.
type Values = Vec<Vec<(usize, Vec<u8>)>>;

/// Takes the summary of an account, or the holders that its refusal names or counts as late.
fn note(found: Result<Account, Fault>, accounts: &mut Vec<Account>, blame: &mut Blame) {
    match found {
        Ok(account) => accounts.push(account),
        Err(Fault::Named(set)) => blame.named |= set,
        Err(Fault::Late(set)) => blame.late |= set,
        Err(Fault::Order) => {}
    }
}

/// The case, what goes beside it and the tails of all other provers, for holder l.
fn parts_for(inquiry: &Inquiry, accounts: &[Account], l: usize) -> Vec<Vec<u8>> {
    let beside = if (inquiry.provers >> l) & 1 == 1 { Vec::new() } else { inquiry.beside.clone() };
    let mut parts = vec![inquiry.case.clone(), beside];
    for k in 0..accounts.len() {
        if accounts[k].j != l {
            parts.push(accounts[k].tail.clone());
        }
    }
    parts
}

/// The holders that have an account to answer, and the bodies for them.
fn calls(inquiry: &Inquiry, accounts: &[Account], holders: &[usize]) -> (Set, Vec<Vec<u8>>) {
    let (mut to, mut bodies) = (0, Vec::new());
    for i in 0..holders.len() {
        let parts = parts_for(inquiry, accounts, holders[i]);
        if parts.len() > 2 {
            to |= 1 << holders[i];
            bodies.push(led(parts.len() as u8 - 2, &letter::join(&parts)));
        }
    }
    (to, bodies)
}

/// The places of the accounts of all provers but l.
fn others(accounts: &[Account], l: usize) -> Vec<usize> {
    let mut out = Vec::new();
    for k in 0..accounts.len() {
        if accounts[k].j != l {
            out.push(k);
        }
    }
    out
}

/// Takes the values of holder l. False if its answer is missing or malformed.
fn take(accounts: &[Account], l: usize, answer: &Option<Vec<u8>>, values: &mut Values) -> bool {
    let theirs = others(accounts, l);
    let Some(x) = answer else { return false };
    let Ok(parts) = letter::split(x, theirs.len()) else { return false };
    for k in 0..parts.len() {
        values[theirs[k]].push((l, parts[k].clone()));
    }
    true
}

/// The call for a certificate on a false account.
fn exhibit(inquiry: &Inquiry, a: &Account) -> Exhibit {
    let parts = [inquiry.case.clone(), inquiry.beside.clone(), a.tail.clone()];
    let signature = &a.tail[a.tail.len() - SIGNATURE_BYTES..];
    let head = certificate::of_account(a.j, &a.summary, signature, &a.rings, &[]);
    Exhibit {
        body: led(0, &letter::join(&parts)),
        head,
        tag: Tag::Value,
        on: a.summary,
        rings: a.rings.clone(),
    }
}

/// Whether the bytes begin with one element of each ring.
fn formed(rings: &[Ring], x: &[u8]) -> bool {
    let (mut at, mut good) = (0, true);
    for r in 0..rings.len() {
        good &= Data::decode(rings[r], 1, &x[at..at + rings[r].bytes(1)]).is_ok();
        at += rings[r].bytes(1);
    }
    good
}

impl Exhibit {
    /// What is signed with these values. Values on an account follow the last byte of the head.
    fn signed(&self, values: &[u8]) -> Vec<u8> {
        if self.tag == Tag::Value { led(self.head[self.head.len() - 1], values) } else { values.to_vec() }
    }

    /// The entry of holder l, if it is well formed and signed.
    fn entry(&self, roster: &Roster, l: usize, x: &[u8]) -> Option<Signed> {
        let len = Ring::elements(&self.rings);
        if x.len() != len + SIGNATURE_BYTES || !formed(&self.rings, x) {
            return None;
        }
        if !roster.holds(self.tag, l, &self.on, &self.signed(&x[..len]), &x[len..]) {
            return None;
        }
        Some(Signed { by: l, values: x[..len].to_vec(), signature: x[len..].to_vec() })
    }

    /// Appends it. False if an answer came and gives none.
    fn put(&self, roster: &Roster, l: usize, answer: &Option<Vec<u8>>, whole: &mut Vec<u8>) -> bool {
        let Some(x) = answer else { return true };
        let Some(entry) = self.entry(roster, l, x) else { return false };
        entry.put(whole);
        true
    }
}

impl Coordinator {
    /// One part that goes ahead of the next one.
    fn owe_each(&mut self, all: &[usize], kind: u8, bodies: &[Vec<u8>]) {
        for i in 0..all.len() {
            self.owed[all[i]].push((kind, body_for(bodies, i)));
        }
    }

    /// Parts that go ahead of the next one to these holders.
    pub(super) fn before(&mut self, to: Set, before: &[(u8, Vec<Vec<u8>>)]) {
        let all = members(to);
        for k in 0..before.len() {
            self.owe_each(&all, before[k].0, &before[k].1);
        }
    }

    /// Asks the provers for their accounts, after these parts.
    pub(super) fn summon(&mut self, before: &[(u8, Vec<Vec<u8>>)], inquiry: Inquiry, then: Then) -> Turn {
        let (to, ask) = (inquiry.provers, [inquiry.ask.clone()]);
        self.before(to, before);
        let trial = Trial { inquiry, accounts: None, blame: Blame::default(), then };
        self.send(Job::Trial(Box::new(trial)), to, letter::ACCOUNT, &ask)
    }

    pub(super) fn try_on(&mut self, trial: Box<Trial>, got: &Got) -> Turn {
        let Trial { inquiry, accounts, blame, then } = *trial;
        match accounts {
            None => self.proved(inquiry, then, got),
            Some(accounts) => self.answered((&inquiry, accounts), blame, then, got),
        }
    }

    /// The summary of the account of prover j, on the last shadow that was not taken. Each prover has a shadow, which
    /// leaves also if its answer is missing.
    fn summary(&self, inquiry: &mut Inquiry, j: usize, answer: &Option<Vec<u8>>) -> Result<Account, Fault> {
        let rows = inquiry.last(j);
        let Some(x) = answer else { return Err(Fault::Late(1 << j)) };
        let Ok(rows) = rows else { return Err(Fault::Order) };
        account::summarize(&self.roster, &self.group.kid, &inquiry.case, rows, x)
    }

    /// The summaries, rising, which are formed from the last prover down.
    fn summaries(&self, inquiry: &mut Inquiry, got: &Got) -> (Vec<Account>, Blame) {
        let (provers, mut blame, mut accounts) = (members(inquiry.provers), Blame::default(), Vec::new());
        for k in 0..provers.len() {
            let j = provers[provers.len() - 1 - k];
            note(self.summary(inquiry, j, &got[j]), &mut accounts, &mut blame);
        }
        accounts.reverse();
        (accounts, blame)
    }

    /// Takes the accounts, and asks all holders that are not named for their values. If the rows of a prover are missing
    /// from the shadows, no account counts for or against anyone.
    pub(super) fn proved(&mut self, mut inquiry: Inquiry, then: Then, got: &Got) -> Turn {
        self.counts.trials += 1;
        #[cfg(feature = "lab")]
        self.lost.take().into_iter().for_each(|rank| drop(inquiry.shadows.remove(rank)));
        if !inquiry.whole() {
            return self.judged(then, Blame::default(), 0);
        }
        let (accounts, blame) = self.summaries(&mut inquiry, got);
        inquiry.run = None;
        let (to, bodies) = calls(&inquiry, &accounts, &members(self.group.profile.all() & !self.named));
        if to == 0 {
            return self.judged(then, blame, 0);
        }
        let trial = Trial { inquiry, accounts: Some(accounts), blame, then };
        self.send(Job::Trial(Box::new(trial)), to, letter::ANSWER, &bodies)
    }

    /// Decides one account. It gives the holders that it names, and its prover if it is cleared.
    fn decide(&mut self, inquiry: &Inquiry, a: &Account, values: &[(usize, Vec<u8>)]) -> (Set, Set) {
        let decision = account::decide(&self.terms, a, values);
        if decision.cleared == Some(false) && self.choice.certify {
            self.docket.push(exhibit(inquiry, a));
        }
        (decision.named, ((decision.cleared == Some(true)) as Set) << a.j)
    }

    fn answered(
        &mut self,
        (inquiry, accounts): (&Inquiry, Vec<Account>),
        mut blame: Blame,
        then: Then,
        got: &Got,
    ) -> Turn {
        let (holders, count, mut cleared) = (members(self.asked), accounts.len(), 0);
        let mut values = vec![Vec::new(); count];
        for i in 0..holders.len() {
            if !take(&accounts, holders[i], &got[holders[i]], &mut values) {
                blame.fault(holders[i], got[holders[i]].is_some());
            }
        }
        for k in 0..count {
            let found = self.decide(inquiry, &accounts[count - 1 - k], &values[count - 1 - k]);
            blame.named |= found.0;
            cleared |= found.1;
        }
        self.judged(then, blame, cleared)
    }

    fn judged(&mut self, then: Then, mut blame: Blame, cleared: Set) -> Turn {
        match then {
            Then::Batch(watch) => self.lose(&watch, blame),
            Then::Lanes(run, mut sums) => {
                (sums.blame.named, sums.blame.late) =
                    (sums.blame.named | blame.named, sums.blame.late | blame.late);
                self.tested(run, sums, cleared)
            }
            Then::Dispute(run) => {
                if cleared == run.story.signers {
                    blame.named |= self.by_tags(&run);
                }
                self.dismiss(&run, blame)
            }
        }
    }

    /// Files a call for points on each disputed claim. A true one gives a certificate only if a point is off.
    pub(super) fn file(&mut self, request: &[u8]) {
        let Ok(at) = Spot::decode(&self.terms, &request[..spot::BYTES]) else { return };
        let Ok(claims) = Signed::list(&request[spot::BYTES..], at.bytes()) else { return };
        for i in 0..claims.len() {
            self.docket.push(Exhibit {
                body: led(1, request),
                head: certificate::of_key(&at, &claims[i], &[]),
                tag: Tag::Point,
                on: at.digest(&self.group.setup),
                rings: vec![Ring::K],
            });
        }
    }

    /// The certificate from all values that are well formed and signed. It names the other senders, and those that the
    /// certificate names.
    pub(super) fn sealed(&mut self, exhibit: &Exhibit, got: &Got) -> Turn {
        let (mut whole, mut named) = (exhibit.head.clone(), 0);
        for l in 0..got.len() {
            let good = exhibit.put(&self.roster, l, &got[l], &mut whole);
            named |= (!good as Set) << l;
        }
        if let Ok(found) = crate::certificate::judged(&self.group, &self.terms, &self.roster, &whole) {
            self.certificates.push((found, whole));
            named |= found;
        }
        self.settle(Blame { named, late: 0 });
        self.next()
    }
}
