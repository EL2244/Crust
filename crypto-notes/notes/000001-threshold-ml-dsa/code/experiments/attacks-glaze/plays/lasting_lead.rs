//! What the plays on glaze-lasting share: set-ups and pools under a coordinator that a play leads.
use crate::common::host::{Ask, Disk, Making};
use crate::common::play::{Play, Sent, refusals, sent};
use glaze_lasting::member::Member;
use glaze_lasting::params::Form;
use glaze_lasting::setup::{Coordinator, Request};
use harness::seed::Seeds;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Lattice;

pub fn report(play: &str, outcome: impl AsRef<str>) {
    println!("play: {play}: {}", outcome.as_ref());
}

/// A change of the messages or of the replies of a round, by party.
pub type Change<'a> = &'a dyn Fn(usize, &mut [Vec<u8>]);
pub const NONE: Change = &|_, _| ();
/// The round of a pool in which the products leave.
pub const MULTIPLY: usize = 6;

/// All parties of a key with their disks.
pub struct Committee {
    pub members: Vec<Member>,
    pub disks: Vec<Disk>,
    request: Request,
    crs: Crs,
    runs: u64,
}

fn side_by_side<A: Send, B: Send>(all: Vec<A>, f: impl Fn(usize, A) -> B + Sync) -> Vec<B> {
    let f = &f;
    std::thread::scope(|s| {
        let thread = || std::thread::Builder::new().stack_size(1 << 24);
        let start = |(i, x)| thread().spawn_scoped(s, move || f(i, x)).expect("a thread");
        let running = Vec::from_iter(all.into_iter().enumerate().map(start));
        running.into_iter().map(|t| t.join().expect("a party ends")).collect()
    })
}

impl Committee {
    pub fn new(members: Vec<Member>, form: Form) -> Committee {
        let (first, mut crs) = (&members[0], Crs::new());
        let request = Request::new(first.key(), first.threshold(), members.len(), form).expect("a request");
        request.expand(&mut crs);
        Committee { disks: members.iter().map(|_| Disk::memory()).collect(), members, request, crs, runs: 0 }
    }

    /// The parties on whose disk a store stands.
    pub fn stored(&self) -> Vec<usize> {
        (0..self.disks.len()).filter(|&i| self.disks[i].read("store").expect("a read").is_some()).collect()
    }

    /// A set-up through the sample hosts on the lattice engine. It tells where the run ended, and who holds a store.
    pub fn set_up(&mut self, messages: Change, replies: Change) -> String {
        let (mut hub, task) = Coordinator::<Lattice>::new(&self.request);
        let (crs, run, seeds) = (&self.crs, self.runs, Seeds::Fixed("attacks-glaze/lasting set-up"));
        self.runs += 1;
        let start = |i: usize, disk| {
            Making::<Lattice>::start(
                disk,
                crs,
                &self.members[i],
                &self.request,
                &task,
                &seeds.get("start", i, run),
            )
        };
        let begun = side_by_side(std::mem::take(&mut self.disks), start);
        if let Some(i) = begun.iter().position(Result::is_err) {
            let why = begun[i].as_ref().err().map(|x| format!("no start at party {i}: {:?}", x.1));
            self.disks = begun.into_iter().map(|x| x.map_or_else(|x| x.0, |x| x.0.end())).collect();
            return why.expect("a reason");
        }
        let (mut runs, mut sent): (Vec<_>, Vec<_>) =
            begun.into_iter().map(|x| x.ok().expect("a start")).unzip();
        let mut round = 0;
        let end = loop {
            messages(round, &mut sent);
            let taken = sent.iter().enumerate().try_for_each(|(p, m)| hub.take(p, m));
            let Ok((mut back, name)) = taken.and_then(|()| hub.close()) else {
                break format!("no reply in round {round}");
            };
            replies(round, &mut back);
            let next = side_by_side(runs.iter_mut().zip(&back).collect(), |_, (run, x)| run.round(crs, x));
            if let Some(Err(why)) = next.iter().find(|x| x.is_err()) {
                let count = next.iter().filter(|x| x.is_err()).count();
                break format!("{count} refuse the reply of round {round}: {why:?}");
            }
            if name.is_some() {
                break "all pass".into();
            }
            sent = next.into_iter().map(|x| x.ok().flatten().unwrap_or_default()).collect();
            round += 1;
        };
        self.disks = runs.into_iter().map(Making::end).collect();
        format!("{end}; stores at {} of {}", self.stored().len(), self.disks.len())
    }
}

/// The session of a new pool. help may change the messages of Multiply. An error names the round and the refusals.
pub fn session(p: &mut Play, help: &dyn Fn(&mut Play)) -> Result<(), String> {
    while p.round < p.request.rounds() {
        if p.round == MULTIPLY {
            help(p);
        }
        let (round, replies) = (p.round, p.close());
        let refused = Vec::from_iter(p.deliver(&replies).into_iter().flatten());
        if !refused.is_empty() {
            return Err(format!("{} refuse the reply of round {round}: {:?}", refused.len(), refused[0]));
        }
    }
    Ok(())
}

/// The blocks of a ready pool, until the stock verifiers accept a signature on the message m.
pub fn signed(p: &mut Play) -> Result<bool, String> {
    let (parts, [blocks, groups], mut group) = (p.parts(), p.request.counts(), 0);
    for b in 0..blocks {
        let mut block = p.scored(&parts, b);
        if group < groups && block.call(&p.hub).is_some() {
            let (k, request) = p.proved(&mut block, group);
            let each = p.weighed(&block, &request);
            let said = p.ask(Ask::Answer, &each);
            if let Some(why) = refusals(&said).into_iter().flatten().next() {
                return Err(format!("refused at Answer: {why:?}"));
            }
            group += 1;
            if let Some(signature) = block.combine(k, &sent(said)) {
                return Ok(harness::stock::verifies(&parts.0.public.pk, b"", b"m", &signature));
            }
        }
    }
    Ok(false)
}

/// Up to eight new pools, until one signs. It gives the ends of all pools that were refused, if none signs.
pub fn sign(p: &mut Play, help: &dyn Fn(&mut Play)) -> String {
    let mut ends = Vec::new();
    for _ in 0..8 {
        p.again();
        match session(p, help).and_then(|()| signed(p)) {
            Ok(true) => return "signed".into(),
            Ok(false) => {}
            Err(why) => ends.push(why),
        }
    }
    let count = ends.len();
    ends.dedup();
    format!(
        "no signature, {count} of 8 pools refused ({}), marks {}",
        ends.join("; "),
        p.marks().concat().len()
    )
}

/// How many parties refuse, and why.
pub fn said(all: &[Sent]) -> String {
    let refused = Vec::from_iter(refusals(all).into_iter().flatten());
    refused.first().map_or("all go on".into(), |why| format!("{} refuse: {why:?}", refused.len()))
}
