//! The duties of the caller on dealt masks, played on the sample host.
#[allow(dead_code)]
#[path = "common/host.rs"]
mod host;
#[allow(dead_code)]
#[path = "common/site.rs"]
mod site;

use glaze_helped::dealt::coordinator::{After, Coordinator};
use glaze_helped::key::Group;
use glaze_helped::rows::{Plan, find_dealt};
use glaze_helped::session::Approval;
use glaze_helped::{Abort, Layout};
use harness::seed::Seeds;
use host::dealt::Step::{self, *};
use host::{Host, No};
use site::{CTX, LIMITS, LINK, Site};
use std::sync::Arc;

const ALL: [usize; 5] = [0, 1, 2, 3, 4];
const APPROVERS: [usize; 3] = [0, 2, 4];
const V: u64 = 0b10101;
const MSG: &[u8] = b"a message";
const LAYOUT: Layout = Layout { blocks: 4, attempts: 8 };

struct Play {
    site: Site,
    group: Arc<Group>,
    handles: [u64; 5],
    /// Restarts party 2 before the first message of this round.
    restart: &'static str,
    /// With sources that repeat, the one round in which they are sound.
    sound: Option<&'static str>,
    /// The replies of each round.
    log: Vec<(&'static str, Vec<Vec<u8>>)>,
}

impl Play {
    fn new(label: &'static str) -> Play {
        let plan = Plan::dealt(&find_dealt(5, 11).unwrap(), 3, 1).unwrap();
        let (site, group) = Site::keyed(&plan, Seeds::Fixed(label));
        let mut p = Play { site, group, handles: [0; 5], restart: "", sound: None, log: Vec::new() };
        ALL.iter().for_each(|&i| p.site.at(i).serve_dealt().unwrap());
        p
    }

    fn approve(&mut self) {
        APPROVERS.iter().for_each(|&i| self.site.approve_for(i, &ALL, CTX, MSG));
    }

    fn send(&mut self, i: usize, step: Step, m: &[u8]) -> Result<Vec<u8>, No> {
        self.site.sent += 1;
        let (from, handle) = ((LINK, self.site.sent), self.handles[i]);
        self.site.at(i).step_dealt(from, handle, step, m)
    }

    fn round(&mut self, name: &'static str, step: Step, each: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, No> {
        if self.restart == name {
            self.site.restart(2);
            self.site.at(2).serve_dealt()?;
        }
        self.sound.inspect(|&at| self.site.stick(at != name));
        let sent: Vec<_> =
            ALL.iter().map(|&i| self.send(i, step, &each[i % each.len()])).collect::<Result<_, No>>()?;
        self.log.push((name, sent.clone()));
        Ok(sent)
    }

    fn pool(&mut self) -> Result<Coordinator, No> {
        ALL.iter().for_each(|&i| self.site.hosts[i].as_mut().unwrap().expire_dealt(self.handles[i], None));
        let (mut c, request) = Coordinator::new(self.group.clone(), LAYOUT)?;
        let mut fresh = Vec::new();
        for i in ALL {
            let (handle, reply) = self.site.at(i).open_dealt(LINK, &request)?;
            self.handles[i] = handle;
            fresh.push(reply);
        }
        let (mut sent, mut name) = (self.round("start", Start, &[c.named(&fresh)?])?, "note");
        let roots = loop {
            match c.coins(&sent)? {
                After::Coins(m) => sent = self.round(name, Coins, &m)?,
                After::Roots(m) => break self.round("roots", Coins, &m)?,
            }
            name = "coins";
        };
        let openings = self.round("toss", Toss, &c.rooted(&roots)?)?;
        let links = self.round("link", Link, &[c.tossed(&openings)?])?;
        self.round("ready", Ready, &c.linked(&links)?)?;
        Ok(c)
    }

    /// The blocks in turn, until one signs.
    fn sign(&mut self, c: &Coordinator) -> Result<(), No> {
        for b in 0..LAYOUT.blocks {
            let sent = self.round("commit", Commit, &[c.commit(b)])?;
            let (mut s, each) = c.reveal(c.committed(b, &sent)?, V, CTX, MSG)?;
            let sent = self.round("reveal", Reveal(CTX, MSG), &each)?;
            let sent = self.round("score", Score, &[c.revealed(&mut s, &sent)?])?;
            let Some((_, m)) = c.scored(&mut s, &sent, 0)? else {
                ALL.iter().try_for_each(|&i| {
                    self.site.hosts[i].as_mut().unwrap().close(LINK, self.handles[i], Some(b))
                })?;
                continue;
            };
            let sent = self.round("prove", Prove, &[m])?;
            let sent = self.round("answer", Answer, &c.proved(&mut s, &sent)?)?;
            if let Some(sig) = c.answered(s, &sent)? {
                harness::stock::assert_verifies(&self.group.public.pk, CTX, MSG, &sig);
                return Ok(());
            }
        }
        Err(No::Duty("the pool is used up"))
    }

    fn all(&mut self) -> Result<(), No> {
        let c = self.pool()?;
        self.sign(&c)
    }

    /// For each block, whether the own bits of its masks are wiped.
    fn wiped(&mut self, i: usize) -> Vec<bool> {
        let handle = self.handles[i];
        let own = &self.site.at(i).pool_dealt(handle).unwrap().living().unwrap().0.own;
        let each = 13 * LAYOUT.attempts;
        own[..each * LAYOUT.blocks].chunks(each).map(|x| x.iter().all(|&bit| bit == 0)).collect()
    }
}

#[test]
fn an_approval_names_key_holders_and_party_and_ends_with_the_process() {
    let mut p = Play::new("dealt approvals");
    let missing = Err(No::Duty("no approval for this key"));
    [0, 4].iter().for_each(|&i| p.site.approve_for(i, &ALL, CTX, MSG));
    let word = |(did, kid), set: &[usize], party, ctx: &[u8], message: &[u8]| Approval {
        did,
        kid,
        set: set.into(),
        party,
        ctx: ctx.into(),
        message: message.into(),
    };
    let own = (p.site.did(), p.site.kid);
    for other in [
        word(([0; 64], own.1), &ALL, 2, CTX, MSG),
        word((own.0, [0; 64]), &ALL, 2, CTX, MSG),
        word(own, &ALL[..4], 2, CTX, MSG),
        word(own, &ALL, 0, CTX, MSG),
        word(own, &ALL, 2, b"other", MSG),
        word(own, &ALL, 2, CTX, b"another"),
    ] {
        p.site.at(2).approve_for(other);
    }
    assert_eq!(p.all(), missing);
    p.approve();
    assert_eq!(p.all(), Ok(()));
    p.site.restart(2);
    assert_eq!(p.all(), Err(No::Duty("no key is served")));
    p.site.at(2).serve_dealt().unwrap();
    assert_eq!(p.all(), missing);
    p.approve();
    assert_eq!(p.all(), Ok(()));
}

#[test]
fn a_restart_drops_the_pool_at_each_step() {
    let mut p = Play::new("dealt restarts");
    let pool = ["start", "note", "coins", "roots", "toss", "link", "ready"];
    for name in pool.into_iter().chain(["commit", "reveal", "score", "prove", "answer"]) {
        p.approve();
        p.restart = name;
        assert_eq!(p.all(), Err(No::Duty("no such pool")), "{name}");
    }
    p.restart = "";
    p.approve();
    assert_eq!(p.all(), Ok(()));
}

#[test]
fn a_source_that_repeats_gives_new_pools() {
    let mut p = Play::new("dealt stuck");
    p.site.stick(true);
    let mut name = || {
        ALL.iter().for_each(|&i| p.site.restart(i));
        ALL.iter().for_each(|&i| p.site.at(i).serve_dealt().unwrap());
        *p.pool().unwrap().names()[0]
    };
    assert_ne!(name(), name());
}

/// Outside the model: all folders are restored and all sources repeat, so the run comes back byte for byte, up to the
/// round in which the sources are sound.
#[test]
fn each_step_that_draws_reads_the_source() {
    let mut p = Play::new("dealt restored");
    let calls = std::fs::read(p.site.folder(0).join("calls")).unwrap();
    let mut run = |at| {
        p.site.stick(true);
        for i in ALL {
            std::fs::write(p.site.folder(i).join("calls"), &calls).unwrap();
            p.site.restart(i);
            p.site.at(i).serve_dealt().unwrap();
        }
        p.approve();
        p.sound = Some(at);
        let _ = p.all();
        std::mem::take(&mut p.log)
    };
    let first = run("never");
    assert!(first == run("never") && first.last().unwrap().0 == "answer");
    for at in ["note", "roots", "link", "commit", "score", "prove"] {
        let (other, place) = (run(at), first.iter().position(|x| x.0 == at).unwrap());
        assert!(first[..place] == other[..place] && first[place] != other[place], "{at}");
        if at == "roots" {
            // The roots of blocks read the first 32 bytes, and the openings at Toss the second.
            let differ = |round: usize, i: usize| first[round].1[i][..32] != other[round].1[i][..32];
            assert!(ALL.iter().all(|&i| differ(place, i) && differ(place + 1, i)));
        }
    }
}

/// The same, but party 0 draws other bytes for the second 32 of each step, which its opening alone reads.
#[test]
fn roots_draws_twice() {
    let mut p = Play::new("dealt twice");
    let calls = std::fs::read(p.site.folder(0).join("calls")).unwrap();
    let mut run = |second| {
        p.site.stick(true);
        for i in ALL {
            std::fs::write(p.site.folder(i).join("calls"), &calls).unwrap();
            p.site.restart(i);
        }
        // Name draws once.
        let mut draws = 0;
        let source = move || {
            draws += 1;
            [if draws > 1 && draws % 2 == 1 { second } else { 0 }; 64]
        };
        p.site.hosts[0] = None;
        p.site.hosts[0] =
            Host::start(&p.site.folder(0), 0, &p.site.description, LIMITS, Box::new(source)).ok();
        ALL.iter().for_each(|&i| p.site.at(i).serve_dealt().unwrap());
        p.pool().unwrap();
        std::mem::take(&mut p.log)
    };
    let (first, other) = (run(1), run(2));
    let at = first.iter().position(|x| x.0 == "roots").unwrap();
    assert!(first[..at] == other[..at] && first[at].1[0][..64] == other[at].1[0][..64]);
    assert_ne!(first[at + 1].1[0], other[at + 1].1[0]);
}

#[test]
fn links_bounds_and_old_messages() {
    let mut p = Play::new("dealt bounds");
    let request =
        |blocks, attempts| Coordinator::new(p.group.clone(), Layout { blocks, attempts }).unwrap().1;
    let (small, refused) = (request(1, 1), Some(No::Step(Abort::Refused)));
    let wide = [request(17, 1), request(1, 17), request(16, 16)];
    let host = p.site.at(0);
    assert_eq!(host.open_dealt(LINK + 1, &small).err(), Some(No::Duty("another link")));
    assert!(
        host.open_dealt(LINK, &wide[0]).err() == refused && host.open_dealt(LINK, &wide[1]).err() == refused
    );
    let handles = [&wide[2], &small].map(|r| host.open_dealt(LINK, r).unwrap().0);
    assert_eq!(host.open_dealt(LINK, &small).err(), Some(No::Duty("too many pools")));
    handles.iter().for_each(|&h| host.expire_dealt(h, None));
    let c = p.pool().unwrap();
    let first = p.send(0, Commit, &c.commit(1));
    let (from, handle, old) = ((LINK, p.site.sent), p.handles[0], Err(No::Duty("an old message")));
    let host = p.site.at(0);
    assert!(first.is_ok() && first == host.step_dealt(from, handle, Commit, &c.commit(1)));
    assert_eq!(host.step_dealt(from, handle, Commit, &c.commit(2)), old);
    assert_eq!(host.step_dealt(from, handle, Score, &c.commit(1)), old);
    assert_eq!(host.step_dealt((LINK, from.1 - 1), handle, Commit, &c.commit(2)), old);
    assert_eq!(host.step_dealt((LINK + 1, 1 << 20), handle, Toss, &[]), Err(No::Duty("another link")));
    // Under a new number the request goes to the library, which refuses it, and the number is then old.
    assert_eq!(p.send(0, Commit, &c.commit(1)).err(), refused);
    let from = (LINK, p.site.sent);
    assert_eq!(p.site.at(0).step_dealt(from, handle, Commit, &c.commit(1)), old);
    // A failed step of the pool drops it.
    assert!(p.send(0, Commit, &c.commit(2)).is_ok());
    assert_eq!(p.send(0, Ready, &[]).err(), refused);
    assert_eq!(p.send(0, Commit, &c.commit(3)), Err(No::Duty("no such pool")));
}

/// A failed step and the word of the link close a block, which wipes its masks. A request with no approval leaves it as it is.
#[test]
fn a_block_that_fails_is_closed() {
    let mut p = Play::new("dealt closing");
    let c = p.pool().unwrap();
    let sent = p.round("commit", Commit, &[c.commit(0)]).unwrap();
    let each = c.reveal(c.committed(0, &sent).unwrap(), V, CTX, MSG).unwrap().1;
    assert_eq!(p.send(2, Reveal(CTX, MSG), &each[2]), Err(No::Duty("no approval for this key")));
    assert_eq!(p.wiped(2), [false; 4]);
    p.approve();
    assert!(p.send(2, Reveal(CTX, MSG), &each[2]).is_ok() && p.send(1, Reveal(CTX, MSG), &each[1]).is_ok());
    assert!(p.send(2, Score, &c.commit(0)).is_err() && p.send(2, Commit, &[3, 0, 0]).is_err());
    assert_eq!(p.wiped(2), [true, false, false, true]);
    assert!(p.send(2, Commit, &[2]).is_err() && p.send(2, Commit, &[2, 1]).is_err());
    let handle = p.handles[2];
    p.site.at(2).close(LINK, handle, Some(1)).unwrap();
    assert_eq!(p.wiped(2), [true, true, false, true]);
    assert!(p.send(2, Commit, &c.commit(1)).is_err() && p.send(2, Commit, &c.commit(2)).is_ok());
    // The other steps, and Reveal in both roles.
    for (i, b, step) in [(0, 1, Reveal(CTX, MSG)), (3, 1, Reveal(CTX, MSG)), (3, 2, Prove), (3, 3, Answer)] {
        let request = [&c.commit(b)[..], &V.to_le_bytes()].concat();
        assert!(!p.wiped(i)[b] && matches!(p.send(i, step, &request), Err(No::Step(_))) && p.wiped(i)[b]);
    }
    p.site.at(2).close(LINK, handle, None).unwrap();
    assert!(p.site.at(2).pool_dealt(handle).is_none());
}

#[test]
fn a_key_of_another_form_is_not_served() {
    let plan =
        Plan::new(&glaze_helped::rows::find(glaze_helped::rows::Kind::Ramp, false, 5, 3).unwrap(), 3, &[]);
    let mut site = Site::keyed(&plan.unwrap(), Seeds::Fixed("dealt form")).0;
    assert_eq!(site.at(0).serve_dealt(), Err(No::Step(Abort::Refused)));
}
