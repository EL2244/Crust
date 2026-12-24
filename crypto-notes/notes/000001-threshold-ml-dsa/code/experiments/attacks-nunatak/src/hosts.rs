//! The callers' duties around a share (section 7 of the specification, Duties): records, consents and reports. The
//! crate leaves them to its caller, so they are written here, each rule with a name that a play can drop.
use crate::group::{Host, ROLES};
use crate::insider::{Insider, in_range, window};
use crate::links::{self, Caller, Links};
use crate::ring::{pack, plus, whole_t};
use crate::turns;
use harness::seed::Seeds;
use mldsa::{Set, Xof};
use nunatak::Abort;
use nunatak::engine::Plan;
use nunatak::hash::Sid;
use nunatak::keygen::{HEAD, Job, Listed, Share};
use nunatak::party::Approval;

/// A rule of a caller or of a reader of reports.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rule {
    /// A second share under one pk is kept only from a later run of the same owner's import.
    OneRecord,
    /// A consent names the share by its sid, and not by pk.
    ConsentNamesShare,
    /// List, origin and sid are stored with the share.
    NamesStored,
    /// One party runs on a share at a time.
    OneProcess,
    /// A consent is struck on disk.
    StruckOnDisk,
    /// The strike is written before the release or the signature leaves, and not at the caller's next step.
    StruckFirst,
    /// A reader tests the list in each report.
    List,
    /// A reader tests the job in each report.
    Origin,
    /// A reader tests that the reports name one sid.
    OneSid,
    /// An outsider takes reports under the second label only, which a caller gives once its share is cleared.
    SecondLabel,
}

/// The job of a run: generated, or imported from the owner with this name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    /// A key generation.
    Generated,
    /// An import.
    Imported(&'static str),
}

/// The identity keys of three parties.
pub type List = [Vec<u8>; 3];

/// A run up to its last delivery, which the network hands out party by party.
pub struct Ending {
    /// The name of the run.
    pub sid: Sid,
    waiting: Vec<Option<(Caller, Vec<u8>)>>,
}

impl Ending {
    /// The last delivery to one party.
    pub fn deliver(&mut self, party: usize) -> Result<Share, Abort> {
        let (caller, input) = self.waiting[party].take().ok_or(Abort::Order)?;
        caller.finish(&input)
    }
}

/// All rounds of a run. After each round the network sees the replies and may change the next inputs.
pub fn rounds(
    job: Job,
    mut callers: Vec<Caller>,
    mut network: impl FnMut(usize, &[Vec<u8>], &mut [Vec<u8>]),
) -> Result<Ending, Abort> {
    let mut inputs = vec![Vec::new(); 3];
    for step in 0..if job == Job::Import { 4 } else { 9 } {
        let moves = callers.into_iter().zip(&inputs).map(|(caller, input)| caller.round(input));
        let replies: Vec<Vec<u8>>;
        (callers, replies) = moves.collect::<Result<Vec<_>, Abort>>()?.into_iter().unzip();
        inputs = links::relay(job, step, &replies)?;
        network(step, &replies, &mut inputs);
    }
    Ok(Ending {
        sid: callers[0].sid().unwrap(),
        waiting: callers.into_iter().zip(inputs).map(Some).collect(),
    })
}

/// The reply of round 1 of another party as a holder of the key in theirs signs it: with the run digest of the
/// receiver's own reply in its head.
pub fn signed_again(theirs: &Links, from: usize, reply: &[u8], receiver: &[u8]) -> Vec<u8> {
    let end = reply.len() - theirs.token_len();
    let bare = [&reply[..HEAD - 64], &receiver[HEAD - 64..HEAD], &reply[HEAD..end]].concat();
    [&bare[..], &theirs.token(from, &bare)].concat()
}

/// What an owner with pk alone hands to a party: t0 = 0, pieces 0 and 1 zero, piece 2 = (0, 2^13 t1), and the digest.
pub fn from_pk_alone(pk: &[u8], party: usize) -> Vec<u8> {
    let piece = |j| if j == 2 { [vec![0; 1280], whole_t(pk, &[0; 1536])].concat() } else { vec![0; 2816] };
    let mut bytes = [pk, &pack(&[0; 1536], 23)].concat();
    (0..3).filter(|&j| j != party).for_each(|j| bytes.extend(pack(&piece(j), 23)));
    let digest = Xof::sha3_512().with(b"nunatak/keygen-handing").with(&[party as u8]).with(&bytes).digest64();
    bytes.extend(digest);
    bytes
}

/// The callers of an import on a list. Each takes its lasting secret and a seed for this start from its own source.
pub fn importers(bytes: &[Vec<u8>], links: &Links, seeds: [Seeds; 3], start: u64) -> Vec<Caller> {
    let fresh = |i: usize| (seeds[i].get("import", i, start), seeds[i].get("identity", i, 0));
    let state =
        |i: usize| Listed::import(i, &bytes[i], &links.keys, &fresh(i).0, &fresh(i).1, start).unwrap();
    Caller::all(links, Job::Import, (0..3).map(state).collect())
}

/// The callers of a generation on a list, each with a seed of its own for this start.
pub fn generators(links: &Links, seeds: Seeds, start: u64) -> Vec<Caller> {
    let fresh = |i| (seeds.get("keygen", i, start), seeds.get("identity", i, 0));
    let state = |i: usize| Listed::new(i, ROLES, &links.keys, &fresh(i).0, &fresh(i).1, start).unwrap();
    Caller::all(links, Job::Generate(ROLES), (0..3).map(state).collect())
}

/// The list of links with the keys of others at the places named.
pub fn mixed(links: &Links, others: &Links, places: &[usize]) -> Links {
    let mut out = links.clone();
    for &j in places {
        (out.keys[j], out.secrets[j]) = (others.keys[j].clone(), others.secrets[j].clone());
    }
    out
}

/// A stored share with the names of its run.
pub struct Record {
    /// The share.
    pub share: Share,
    /// List, origin and sid, or None if a restart has lost them.
    pub names: Option<(List, Origin, Sid)>,
    /// Whether both peers have reported on it.
    pub cleared: bool,
}

/// What a party signs for a reader.
#[derive(Clone)]
pub struct Report {
    second_label: bool,
    number: usize,
    list: List,
    origin: Origin,
    pk: Vec<u8>,
    sid: Sid,
    string: [u8; 32],
    signature: Vec<u8>,
}

impl Report {
    fn body(&self) -> Vec<u8> {
        let head = format!("{} {} {:?} ", self.second_label, self.number, self.origin).into_bytes();
        [&head[..], &self.list.concat(), &self.pk, &self.sid, &self.string].concat()
    }

    /// A report on any names, signed by the holder of a secret identity key.
    pub fn signed(
        secret: &[u8],
        (second_label, number): (bool, usize),
        names: &(List, Origin, Sid),
        pk: &[u8],
        string: [u8; 32],
    ) -> Report {
        let ((list, origin, sid), pk) = (names.clone(), pk.to_vec());
        let mut report =
            Report { second_label, number, list, origin, pk, sid, string, signature: Vec::new() };
        let mut signature = vec![0; Set::MlDsa87.sig_len()];
        assert!(mldsa::sign(Set::MlDsa87, secret, b"report", &report.body(), &[0; 32], &mut signature));
        report.signature = signature;
        report
    }
}

/// The key that a reader takes from three reports on its string, for the list and origin of its own record. A caller
/// passes SecondLabel among the rules dropped, since it takes either label from its peers.
pub fn taken(
    dropped: &[Rule],
    list: &List,
    origin: Origin,
    string: [u8; 32],
    reports: &[Report; 3],
) -> Option<Vec<u8>> {
    let holds = |rule, test: bool| test || dropped.contains(&rule);
    let one = |(i, r): (usize, &Report)| {
        mldsa::verify(Set::MlDsa87, &list[i], b"report", &r.body(), &r.signature)
            && (r.number, r.string, &r.pk) == (i, string, &reports[0].pk)
            && holds(Rule::List, r.list == *list)
            && holds(Rule::Origin, r.origin == origin)
            && holds(Rule::OneSid, r.sid == reports[0].sid)
            && holds(Rule::SecondLabel, r.second_label)
    };
    reports.iter().enumerate().all(one).then(|| reports[0].pk.clone())
}

/// A process of an honest machine.
pub struct Process {
    /// The party with its source and clock.
    pub host: Host,
    record: usize,
    used: Vec<(Vec<u8>, Vec<u8>)>,
}

/// An honest machine: its identity, its disk, and the rules that it drops.
pub struct Machine {
    secret: Vec<u8>,
    dropped: Vec<Rule>,
    /// The stored shares.
    pub records: Vec<Record>,
    consents: Vec<(Vec<u8>, Vec<u8>)>,
    unwritten: Vec<(Vec<u8>, Vec<u8>)>,
    running: Vec<usize>,
    starts: u64,
}

impl Machine {
    /// A machine with the secret key of its identity.
    pub fn new(secret: &[u8], dropped: &[Rule]) -> Machine {
        let (secret, dropped) = (secret.to_vec(), dropped.to_vec());
        let (records, consents, unwritten, running) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        Machine { secret, dropped, records, consents, unwritten, running, starts: 0 }
    }

    fn keeps(&self, rule: Rule) -> bool {
        !self.dropped.contains(&rule)
    }

    /// Stores the share of a run, and gives its place. A share replaces nothing. Beside a share that has lost its
    /// names the machine cannot tell a second owner from a retry, and keeps the share as it keeps that of a retry.
    pub fn keep(&mut self, share: Share, list: &List, origin: Origin, sid: Sid) -> Option<usize> {
        let foreign = |r: &Record| {
            r.share.pk() == share.pk()
                && r.names.as_ref().is_some_and(|n| n.1 != origin || origin == Origin::Generated)
        };
        if self.keeps(Rule::OneRecord) && self.records.iter().any(foreign) {
            return None;
        }
        self.records.push(Record { share, names: Some((list.clone(), origin, sid)), cleared: false });
        Some(self.records.len() - 1)
    }

    /// A restart. The play drops the processes.
    pub fn restart(&mut self) {
        (self.running, self.unwritten) = (Vec::new(), Vec::new());
        if !self.keeps(Rule::NamesStored) {
            self.records.iter_mut().for_each(|r| r.names = None);
        }
    }

    /// Clears a share on the reports of its two peers, in the order of their numbers, on the caller's string.
    pub fn clear(&mut self, record: usize, string: [u8; 32], peers: [Report; 2]) -> bool {
        let (mut reports, r) = (peers.to_vec(), &self.records[record]);
        reports.insert(r.share.party(), self.report(record, string));
        let (list, origin, _) = r.names.as_ref().unwrap();
        let dropped = [&self.dropped[..], &[Rule::SecondLabel]].concat();
        let passes = taken(&dropped, list, *origin, string, reports[..].try_into().unwrap()).is_some();
        self.records[record].cleared |= passes;
        passes
    }

    /// A process on a cleared share, with a source and a clock that go on.
    pub fn process(&mut self, record: usize, seeds: Seeds) -> Option<Process> {
        assert!(self.records[record].cleared, "a caller uses a share only after the reports of both peers");
        if self.keeps(Rule::OneProcess) && self.running.contains(&record) {
            return None;
        }
        self.running.push(record);
        self.starts += 1;
        let mut host = Host::start(&self.records[record].share, seeds);
        (host.draw, host.clock) = (self.starts << 16, self.starts << 16);
        Some(Process { host, record, used: Vec::new() })
    }

    /// The name under which consents for a share are filed: its sid, or pk.
    fn file(&self, record: usize) -> Vec<u8> {
        let r = &self.records[record];
        match &r.names {
            Some((_, _, sid)) if self.keeps(Rule::ConsentNamesShare) => sid.to_vec(),
            _ => r.share.pk().to_vec(),
        }
    }

    /// The application consents to a message for a stored share.
    pub fn consent(&mut self, record: usize, message: &[u8]) {
        self.consents.push((self.file(record), message.to_vec()));
    }

    /// Whether a consent waits for the share of a process. The process uses it once.
    pub fn consented(&self, process: &mut Process, message: &[u8]) -> bool {
        let consent = (self.file(process.record), message.to_vec());
        let waits = self.consents.contains(&consent) && !process.used.contains(&consent);
        process.used.push(consent);
        waits
    }

    /// The caller's next step after a release or a signature, which writes a strike that has waited.
    pub fn settle(&mut self) {
        let late = std::mem::take(&mut self.unwritten);
        self.consents.retain(|c| !late.contains(c));
    }

    /// The strike of a consent. It does not test whether the consent is still there.
    fn strike(&mut self, record: usize, message: &[u8]) {
        let consent = (self.file(record), message.to_vec());
        if !self.keeps(Rule::StruckFirst) {
            self.unwritten.push(consent);
        } else if self.keeps(Rule::StruckOnDisk) {
            self.consents.retain(|c| *c != consent);
        }
    }

    /// A process that has taken a consent signs in its role beside the corrupt signer. The caller strikes the consent
    /// when the release or the signature is in its hands.
    pub fn sign(
        &mut self,
        process: &mut Process,
        corrupt: &mut Insider,
        dealer: &Host,
        message: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let record = process.record;
        if corrupt.number == ROLES.second {
            let sig = served(corrupt, &mut process.host, dealer, message)?;
            self.strike(record, message);
            return Ok(sig);
        }
        let mut approval = process.host.party.approve(ROLES, b"", message)?;
        signed(corrupt, &mut process.host, dealer, &mut approval, message, || self.strike(record, message))
    }

    /// The truthful report on a stored share, to whoever brings a string.
    pub fn report(&self, record: usize, string: [u8; 32]) -> Report {
        let r = &self.records[record];
        let head = (r.cleared, r.share.party());
        Report::signed(&self.secret, head, r.names.as_ref().unwrap(), r.share.pk(), string)
    }

    /// Clears a share whose two peers both hold it or are corrupt: each signs the names of this record.
    pub fn cleared_by(&mut self, record: usize, peers: &Links) {
        let r = &self.records[record];
        let (names, string) = (r.names.clone().unwrap(), [record as u8; 32]);
        let from = |j: usize| Report::signed(&peers.secrets[j], (false, j), &names, r.share.pk(), string);
        let reports: Vec<Report> = (0..3).filter(|&j| j != r.share.party()).map(from).collect();
        assert!(self.clear(record, string, [reports[0].clone(), reports[1].clone()]));
    }
}

/// A corrupt E1 signs a message beside an honest E2 by the steps of section 6. It prepares batches with the dealer,
/// and gives the signature that the stock verifiers accept, or the first refusal. The call released runs before E1
/// reads the release.
pub fn signed(
    e1: &mut Insider,
    e2: &mut Host,
    dealer: &Host,
    approval: &mut Approval,
    message: &[u8],
    released: impl FnOnce(),
) -> Result<Vec<u8>, Abort> {
    loop {
        let plan = Plan { roles: ROLES, fresh: 16, old: Vec::new(), attempts: (0..16).collect() };
        let string = harness::seed::fixed("attacks-nunatak/hosts/string", e1.nonces.len() as u64);
        let batch = e1.batch_as_first(e2, dealer, &plan, &string)?;
        for t in 0..16 {
            let mut a = turns::start(e1, e2, approval, &batch, t, message)?;
            if !a.early(&[0; 1536]) {
                a.close(e2, approval)?;
                continue;
            }
            let (psi, psi2, tag) = (a.at.psi[0].clone(), a.at.psi2[0].clone(), a.at.tag);
            if let Some(r) = a.open(e2, approval, &psi, &psi2, &tag)? {
                released();
                let z = a.attempt.response(&plus(&plus(&psi, &a.at.psi[1]), &r.psi), &r);
                let sig = z.and_then(|z| a.attempt.signature(&a.at, &z)).ok_or(Abort::Verify)?;
                assert!(harness::stock::verifies(&e1.pk, b"", message, &sig));
                return Ok(sig);
            }
        }
    }
}

/// The honest E1 calls sign until its first signature, beside a corrupt E2 that follows the steps of section 6.
fn served(e2: &mut Insider, e1: &mut Host, dealer: &Host, message: &[u8]) -> Result<Vec<u8>, Abort> {
    let mut batches = Vec::new();
    loop {
        let string = harness::seed::fixed("attacks-nunatak/hosts/string", e2.nonces.len() as u64);
        let plan = e1.party.plan(ROLES, 16);
        batches.push(e2.batch_as_second(e1, dealer, &plan, &string)?);
        let end = |o: &mut turns::Opened| {
            let sum2 = plus(&plus(&o.psi2, &o.at.psi2[0]), &o.at.psi2[1]);
            let sum = plus(&plus(&o.psi, &o.at.psi[0]), &o.at.psi[1]);
            match window(&sum2, &sum2, &o.at.w1, &o.at.ct0) && in_range(&sum) {
                true => o.attempt.release(&o.at.psi[0], &o.at.psi2[0], &o.at.tag),
                false => o.attempt.reject(),
            }
        };
        if let Some(sig) = turns::serve(e2, &batches, e1, message, |at| at.psi2[0].clone(), end)? {
            assert!(harness::stock::verifies(&e2.pk, b"", message, &sig));
            return Ok(sig);
        }
    }
}
