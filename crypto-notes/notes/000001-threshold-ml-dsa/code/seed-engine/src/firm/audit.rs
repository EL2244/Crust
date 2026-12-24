//! Audits: a check on the rows of closed attempts that no passed check covers.
use super::mirror::Mirror;
use super::mirror::copy;
use crate::Abort;
use crate::Set;
use crate::hash;
use crate::hash::Digest;
use crate::keys::Keys;
use crate::keys::Terms;
use crate::program::Check;
use crate::program::Plan;
use crate::program::Program;
use crate::program::Public;
use crate::program::Wire;
use crate::program::audit::Taken;
use crate::relay::Relay;
use crate::run::Run;
use crate::run::firm::Phase;
use crate::store::Data;
use crate::store::Store;

/// The most attempts of an audit.
pub const MOST: usize = 5;

/// The program of an audit in the making.
pub struct Draft {
    terms: Terms,
    online: Set,
    program: Program,
    taken: Vec<Taken>,
    refused: bool,
}

/// The program of an audit.
pub struct Audit {
    /// The plan, a firm run with one name, that of the first attempt.
    pub plan: Plan,
    /// Its check.
    pub check: Check,
    taken: Vec<Taken>,
}

/// Whether attempt i has the name and index of an earlier one.
fn repeats(attempts: &[(Digest, u16, Digest)], i: usize) -> bool {
    let mut out = false;
    for k in 0..i {
        out |= (attempts[k].0, attempts[k].1) == (attempts[i].0, attempts[i].1);
    }
    out
}

/// The bytes of the first count attempts, and whether good holds and none repeats.
fn listed(attempts: &[(Digest, u16, Digest)], count: usize, mut good: bool) -> (Vec<u8>, bool) {
    let mut b = Vec::with_capacity(130 * MOST);
    for i in 0..count {
        good &= !repeats(attempts, i);
        b.extend_from_slice(&attempts[i].0);
        b.extend_from_slice(&attempts[i].1.to_le_bytes());
        b.extend_from_slice(&attempts[i].2);
    }
    (b, good)
}

/// g_a, from kid and from rid, index and last digest of each attempt. Order on a repeat and on more than MOST.
pub fn name(kid: &Digest, attempts: &[(Digest, u16, Digest)]) -> Result<Digest, Abort> {
    let good = !attempts.is_empty() && attempts.len() <= MOST;
    let (b, good) = listed(attempts, if good { attempts.len() } else { 0 }, good);
    let out = hash::digest("seed-engine/firm-audit", &[kid, &[attempts.len() as u8], &b]);
    if good { Ok(out) } else { Err(Abort::Order) }
}

fn import(program: &mut Program, plan: &Plan, lines: &[usize], taken: &mut Taken) -> Result<(), Abort> {
    for k in 0..lines.len() {
        if plan.starred(lines[k]) {
            return Err(Abort::Order);
        }
        program.import(plan, lines[k], taken);
    }
    Ok(())
}

impl Draft {
    /// For attempts of runs among the online set of this plan, at a position of the streams of the first attempt.
    pub fn new(first: &Plan, position: usize) -> Draft {
        let (terms, online) = (first.terms, first.parties.preparers);
        let mut program = Program::firm_audit(&terms, online);
        program.named(0, position);
        Draft { terms, online, program, taken: Vec::new(), refused: false }
    }

    fn add(&mut self, plan: &Plan, done: usize, attempt: usize) -> Result<(), Abort> {
        if self.refused || self.taken.len() >= MOST {
            return Err(Abort::Order);
        }
        let (lines, mut these) = (plan.audited(done, attempt), Taken::default());
        let same = plan.terms == self.terms && plan.parties.preparers == self.online && !plan.is_audit();
        if !same || !plan.run || lines.is_empty() {
            return Err(Abort::Order);
        }
        import(&mut self.program, plan, &lines, &mut these)?;
        self.taken.push(these);
        Ok(())
    }

    /// Takes a closed attempt: the plan of its run, the last round whose reply is in, and its number in the run. Order
    /// on another set, on no row, past MOST attempts and after a refusal.
    pub fn take(&mut self, plan: &Plan, done: usize, attempt: usize) -> Result<(), Abort> {
        let out = self.add(plan, done, attempt);
        self.refused = out.is_err();
        out
    }

    /// The audit. Order on no attempt and after a refusal.
    pub fn finish(mut self) -> Result<Audit, Abort> {
        if self.refused || self.taken.is_empty() {
            return Err(Abort::Order);
        }
        let check = self.program.tally(0, 0);
        Ok(Audit { plan: self.program.grow()?, check, taken: self.taken })
    }
}

/// Whether good holds and a list has this entry.
fn there(from: &[Data], at: usize, good: bool) -> bool {
    good && at < from.len() && from[at].is_some()
}

fn wires_there(wires: &[(Wire, Wire)], from: &[Data], mut good: bool) -> bool {
    for k in 0..wires.len() {
        let pair = wires[k];
        good = there(from, pair.0.0, good);
    }
    good
}

fn publics_there(publics: &[(Public, Public)], from: &[Data], mut good: bool) -> bool {
    for k in 0..publics.len() {
        let pair = publics[k];
        good = there(from, pair.0.0, good);
    }
    good
}

fn copied(from: &[Data], at: usize, good: bool) -> Data {
    if good { copy(&from[at]) } else { Data::None }
}

fn copy_wires(wires: &[(Wire, Wire)], into: &mut [Data], from: &[Data], good: bool) {
    for k in 0..wires.len() {
        let pair = wires[k];
        let (a, b) = pair;
        into[b.0] = copied(from, a.0, good);
    }
}

fn copy_publics(publics: &[(Public, Public)], into: &mut [Data], from: &[Data], good: bool) {
    for k in 0..publics.len() {
        let pair = publics[k];
        let (a, b) = pair;
        into[b.0] = copied(from, a.0, good);
    }
}

impl Audit {
    /// A party's part, which pour fills attempt by attempt. It sends nothing before, and stops after its reveal.
    pub fn open(
        &self,
        keys: &Keys,
        (name, first): (&Digest, &Digest),
        coins: &[u8; 64],
    ) -> Result<Run, Abort> {
        Run::open_firm(keys, name, &[*first], self.plan.clone(), coins)
    }

    /// Fills the party's part from its run of attempt i, before its first message. Order unless this is a closed run
    /// on the same set-up, and no audit. A refusal stops the part.
    pub fn pour(&self, i: usize, into: &mut Run, from: &Run) -> Result<(), Abort> {
        ct::wiped!(1 << 12, {
            let run =
                from.firm.is_some() && from.plan.run && !from.plan.is_audit() && from.setup == into.setup;
            let closed = run && from.phase() == Phase::Closed;
            let open = into.open_until(0) && into.plan.is_audit() && into.me == from.me && closed;
            let out = if open { self.copy(i, &mut into.store, &from.store) } else { Err(Abort::Order) };
            if out.is_err() {
                into.stop();
            }
            out
        })
    }

    /// The coordinator's part.
    pub fn relay(&self, name: &Digest) -> Relay {
        Relay::open(self.plan.clone(), name)
    }

    /// Fills a mirror of the audit (Mirror::holder, of_run or of_relay) from the mirror of the closed run of attempt i,
    /// on which Sheet::closed has run. Order, with no change, unless both are shadows or neither is, since a shadow is
    /// public, and on a missing attempt or a mirror with no room. A refusal for a missing vector leaves the attempt empty.
    pub fn fill(&self, i: usize, into: &mut Mirror, from: &Mirror) -> Result<(), Abort> {
        ct::wiped!(1 << 12, {
            if into.shadow != from.shadow {
                return Err(Abort::Order);
            }
            self.copy(i, &mut into.store, &from.store)
        })
    }

    fn copy(&self, i: usize, into: &mut Store, from: &Store) -> Result<(), Abort> {
        let room =
            into.points.len() == self.plan.nodes.len() && into.publics.len() >= self.plan.publics.len();
        if i >= self.taken.len() || !room {
            return Err(Abort::Order);
        }
        let good = wires_there(&self.taken[i].wires, &from.points, true);
        let good = publics_there(&self.taken[i].publics, &from.publics, good);
        copy_wires(&self.taken[i].wires, &mut into.points, &from.points, good);
        copy_publics(&self.taken[i].publics, &mut into.publics, &from.publics, good);
        if good { Ok(()) } else { Err(Abort::Order) }
    }
}
