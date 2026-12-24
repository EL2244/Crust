//! The duties of the caller with helpers ahead, played on the sample host.
#[allow(dead_code)]
#[path = "common/host.rs"]
mod host;
#[allow(dead_code)]
#[path = "common/site.rs"]
mod site;

use glaze_helped::Abort;
use glaze_helped::ahead::{After, Approval, Coordinator, Shape};
use glaze_helped::key::Group;
use glaze_helped::rows::{Kind, Plan, find};
use harness::seed::Seeds;
use host::No;
use host::ahead::Step::{self, *};
use site::{CTX, LINK, Site};
use std::sync::Arc;

const SET: [usize; 5] = [0, 1, 2, 3, 4];
const SIGNERS: [usize; 3] = [0, 2, 4];
const MSG: &[u8] = b"a message";

struct Play {
    site: Site,
    group: Arc<Group>,
    handles: [u64; 5],
    /// Restarts party 2 before the first message of this step.
    restart: Option<Step<'static>>,
    /// With sources that repeat, the one round in which they are sound.
    sound: Option<&'static str>,
    /// The replies of each round that draws.
    log: Vec<(&'static str, Vec<Vec<u8>>)>,
}

impl Play {
    fn new(label: &'static str) -> Play {
        let plan = Plan::ahead(&find(Kind::Ramp, false, 5, 3).unwrap(), 3, &[]).unwrap();
        let (site, group) = Site::keyed(&plan, Seeds::Fixed(label));
        let mut p = Play { site, group, handles: [0; 5], restart: None, sound: None, log: Vec::new() };
        SET.iter().for_each(|&i| p.serve(i));
        p
    }

    fn serve(&mut self, i: usize) {
        self.site.at(i).serve(&SET, &SIGNERS).unwrap();
    }

    fn approve(&mut self, party: usize, signers: &[usize]) {
        let (set, signers) = (SET.to_vec(), signers.to_vec());
        let (did, kid) = (self.site.did(), self.site.kid);
        let word = Approval { did, kid, set, signers, party, ctx: CTX.into(), message: MSG.into() };
        self.site.at(party).approve_ahead(word);
    }

    fn send(&mut self, i: usize, step: Step, m: &[u8]) -> Result<Vec<u8>, No> {
        self.site.sent += 1;
        let (from, handle) = ((LINK, self.site.sent), self.handles[i]);
        self.site.at(i).step_ahead(from, handle, step, m)
    }

    fn round(&mut self, who: &[usize], step: Step, each: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, No> {
        if self.restart.take_if(|s| *s == step).is_some() {
            self.site.restart(2);
            self.serve(2);
        }
        who.iter().enumerate().map(|(a, &i)| self.send(i, step, &each[a % each.len()])).collect()
    }

    fn drawing(
        &mut self,
        name: &'static str,
        who: &[usize],
        step: Step,
        each: &[Vec<u8>],
    ) -> Result<Vec<Vec<u8>>, No> {
        self.sound.inspect(|&at| self.site.stick(at != name));
        let sent = self.round(who, step, each)?;
        self.sound.inspect(|_| self.site.stick(true));
        self.log.push((name, sent.clone()));
        Ok(sent)
    }

    /// A pool up to the request of Echo.
    fn tossed(&mut self, coin: bool) -> Result<(Coordinator, Vec<u8>), No> {
        SET.iter().for_each(|&i| self.site.hosts[i].as_mut().unwrap().expire_ahead(self.handles[i], None));
        let shape = Shape { coin, series: 4, blocks: 2, attempts: 8 };
        let (mut c, request) = Coordinator::new(self.group.clone(), &SET, &SIGNERS, shape)?;
        let (order, mut fresh) = (c.order().to_vec(), Vec::new());
        for &i in &order {
            let (handle, reply) = self.site.at(i).open_ahead(LINK, &request, 4)?;
            self.handles[i] = handle;
            fresh.push(reply);
        }
        let mut sent = self.round(&order, Start, &[c.named(&fresh)?])?;
        let roots = loop {
            match c.engines(&sent)? {
                After::Engines(m) => sent = self.round(&order, Engines, &m)?,
                After::Roots(m) => break self.drawing("roots", &order, Engines, &m)?,
            }
        };
        let points = self.round(&order, Toss, &c.rooted(&roots[..3])?)?;
        let toss = c.tossed(&points)?;
        Ok((c, toss))
    }

    /// A ready pool, whose helpers have dropped all.
    fn pool(&mut self, coin: bool) -> Result<Coordinator, No> {
        let (mut c, toss) = self.tossed(coin)?;
        let echo = self.round(c.order(), Echo, &[toss])?;
        self.round(&SIGNERS, Ready, &c.echoed(&echo)?)?;
        [1, 3].iter().for_each(|&j| self.site.hosts[j].as_mut().unwrap().expire_ahead(self.handles[j], None));
        Ok(c)
    }

    /// The first block of each series in turn, until one signs.
    fn sign(&mut self, c: &Coordinator, coin: bool) -> Result<(), No> {
        for b in [0, 2, 4, 6] {
            let sent = self.drawing("commit", &SIGNERS, Commit, &[c.commit(b)])?;
            let (mut s, m) = c.reveal(c.committed(b, &sent)?, CTX, MSG)?;
            let sent = self.round(&SIGNERS, Reveal(CTX, MSG), &[m])?;
            let sent = self.drawing("score", &SIGNERS, Score, &[c.revealed(&mut s, &sent)?])?;
            let Some((_, m)) = c.scored(&mut s, &sent, 0)? else { continue };
            let sent = self.round(&SIGNERS, Prove, &[m])?;
            let mut each = c.proved(&mut s, &sent)?;
            if coin {
                let sent = self.round(&SIGNERS, Coin, &each)?;
                let sent = self.round(&SIGNERS, Second, &[c.coined(&mut s, &sent)?])?;
                each = c.folded(&mut s, &sent)?;
            }
            let sent = self.round(&SIGNERS, Open, &each)?;
            let sent = self.round(&SIGNERS, Answer, &[c.opened(&mut s, &sent)?])?;
            if let Some(sig) = c.answered(s, &sent)? {
                harness::stock::assert_verifies(&self.group.public.pk, CTX, MSG, &sig);
                return Ok(());
            }
        }
        Err(No::Duty("the pool is used up"))
    }

    fn all(&mut self, coin: bool) -> Result<(), No> {
        let c = self.pool(coin)?;
        self.sign(&c, coin)
    }
}

#[test]
fn an_approval_names_the_signers_and_ends_with_the_process() {
    let mut p = Play::new("ahead approvals");
    let missing = Err(No::Duty("no approval for these sets"));
    SIGNERS.iter().for_each(|&i| p.approve(i, if i == 2 { &[0, 1, 2] } else { &SIGNERS }));
    let (did, kid) = (p.site.did(), p.site.kid);
    for (did, kid, set, party) in
        [([0; 64], kid, &SET[..], 2), (did, [0; 64], &SET, 2), (did, kid, &SET[..4], 2), (did, kid, &SET, 0)]
    {
        let (set, signers) = (set.to_vec(), SIGNERS.to_vec());
        p.site.at(2).approve_ahead(Approval {
            did,
            kid,
            set,
            signers,
            party,
            ctx: CTX.into(),
            message: MSG.into(),
        });
    }
    assert_eq!(p.all(false), missing);
    p.approve(2, &SIGNERS);
    assert_eq!(p.all(false), Ok(()));
    p.site.restart(2);
    p.serve(2);
    assert_eq!(p.all(true), missing);
    p.approve(2, &SIGNERS);
    assert_eq!(p.all(true), Ok(()));
}

#[test]
fn a_restart_drops_the_pool_at_each_step() {
    let mut p = Play::new("ahead restarts");
    let steps =
        [Start, Engines, Toss, Echo, Ready, Commit, Reveal(CTX, MSG), Score, Prove, Coin, Second, Open];
    for step in steps.into_iter().chain([Answer]) {
        SIGNERS.iter().for_each(|&i| p.approve(i, &SIGNERS));
        p.restart = Some(step);
        assert_eq!(p.all(true), Err(No::Duty("no such pool")));
    }
    p.approve(2, &SIGNERS);
    assert_eq!(p.all(true), Ok(()));
}

#[test]
fn a_helper_repeats_its_deposits_and_makes_no_others() {
    let mut p = Play::new("ahead deposits");
    let (_, toss) = p.tossed(true).unwrap();
    let first = p.send(1, Echo, &toss).unwrap();
    let (from, handle) = ((LINK, p.site.sent), p.handles[1]);
    assert_eq!(p.site.at(1).step_ahead(from, handle, Echo, &toss), Ok(first));
    assert_eq!(p.send(1, Echo, &toss), Err(No::Step(Abort::Refused)));
    assert_eq!(p.send(1, Echo, &toss), Err(No::Duty("no such pool")));
    // Another link reaches no pool, and the operator's bound on series holds.
    let handle = p.handles[3];
    assert_eq!(
        p.site.at(3).step_ahead((LINK + 1, 1 << 20), handle, Echo, &toss),
        Err(No::Duty("another link"))
    );
    let shape = Shape { coin: false, series: 5, blocks: 1, attempts: 1 };
    let request = Coordinator::new(p.group.clone(), &SET, &SIGNERS, shape).unwrap().1;
    assert_eq!(p.site.at(1).open_ahead(LINK, &request, 4).err(), Some(No::Step(Abort::Refused)));
    assert!(p.site.at(1).open_ahead(LINK, &request, 5).is_ok());
}

#[test]
fn a_source_that_repeats_gives_new_pools() {
    let mut p = Play::new("ahead stuck");
    p.site.stick(true);
    let mut name = || {
        SET.iter().for_each(|&i| p.site.restart(i));
        SET.iter().for_each(|&i| p.serve(i));
        *p.tossed(true).unwrap().0.names()[0]
    };
    assert_ne!(name(), name());
}

/// Outside the model: all folders are restored and all sources repeat, so the run comes back byte for byte, up to the
/// round in which the sources are sound.
#[test]
fn each_step_that_draws_reads_the_source() {
    let mut p = Play::new("ahead restored");
    let calls = std::fs::read(p.site.folder(0).join("calls")).unwrap();
    let mut run = |at| {
        p.site.stick(true);
        for i in SET {
            std::fs::write(p.site.folder(i).join("calls"), &calls).unwrap();
            p.site.restart(i);
            p.serve(i);
            p.approve(i, &SIGNERS);
        }
        p.sound = Some(at);
        let _ = p.all(true);
        std::mem::take(&mut p.log)
    };
    let first = run("never");
    assert!(first == run("never") && first.len() >= 3);
    for (place, at) in ["roots", "commit", "score"].into_iter().enumerate() {
        let other = run(at);
        assert!(first[..place] == other[..place] && first[place] != other[place], "{at}");
    }
}

#[test]
fn links_bounds_old_messages_and_closed_blocks() {
    let mut p = Play::new("ahead bounds");
    let request = |blocks, attempts| {
        let shape = Shape { coin: false, series: 1, blocks, attempts };
        Coordinator::new(p.group.clone(), &SET, &SIGNERS, shape).unwrap().1
    };
    let (small, refused) = (request(1, 1), Some(No::Step(Abort::Refused)));
    let wide = [request(17, 1), request(1, 17), request(16, 16)];
    let host = p.site.at(0);
    assert_eq!(host.open_ahead(LINK + 1, &small, 1).err(), Some(No::Duty("another link")));
    assert!(
        host.open_ahead(LINK, &wide[0], 1).err() == refused
            && host.open_ahead(LINK, &wide[1], 1).err() == refused
    );
    let handles = [&wide[2], &small].map(|r| host.open_ahead(LINK, r, 1).unwrap().0);
    assert_eq!(host.open_ahead(LINK, &small, 1).err(), Some(No::Duty("too many pools")));
    handles.iter().for_each(|&h| host.expire_ahead(h, None));
    let c = p.pool(false).unwrap();
    let first = p.send(0, Commit, &c.commit(1));
    let (from, handle) = ((LINK, p.site.sent), p.handles[0]);
    assert!(first.is_ok() && first == p.site.at(0).step_ahead(from, handle, Commit, &c.commit(1)));
    let old = Err(No::Duty("an old message"));
    assert_eq!(p.site.at(0).step_ahead(from, handle, Commit, &c.commit(3)), old);
    assert_eq!(p.site.at(0).step_ahead(from, handle, Score, &c.commit(1)), old);
    assert_eq!(p.site.at(0).step_ahead((LINK, from.1 - 1), handle, Commit, &c.commit(3)), old);
    // Under a new number the request goes to the library, which refuses it, and the number is then old.
    assert_eq!(p.send(0, Commit, &c.commit(1)).err(), refused);
    let from = (LINK, p.site.sent);
    assert_eq!(p.site.at(0).step_ahead(from, handle, Commit, &c.commit(1)), old);
    // A closed block serves no step, and a message that nobody approved gets no reply.
    p.site.at(0).expire_ahead(handle, Some(3));
    assert_eq!(p.send(0, Commit, &c.commit(3)).err(), refused);
    assert!(p.send(0, Commit, &c.commit(5)).is_ok());
    SIGNERS.iter().for_each(|&i| p.approve(i, &SIGNERS));
    let sent = p.round(&SIGNERS, Commit, &[c.commit(7)]).unwrap();
    let m = c.reveal(c.committed(7, &sent).unwrap(), CTX, MSG).unwrap().1;
    assert_eq!(p.send(2, Reveal(CTX, b"another"), &m), Err(No::Duty("no approval for these sets")));
    assert_eq!(p.send(2, Reveal(b"other", MSG), &m), Err(No::Duty("no approval for these sets")));
    assert!(p.send(2, Reveal(CTX, MSG), &m).is_ok());
    assert_eq!(p.sign(&c, false), Ok(()));
    // A failed step of the pool drops it.
    assert_eq!(p.send(4, Ready, &[]).err(), refused);
    assert_eq!(p.send(4, Commit, &c.commit(3)), Err(No::Duty("no such pool")));
}

/// A failed step uses its block up, and the close that follows spends the series with its last block, so that work on
/// it is refused. A request with no approval closes nothing.
#[test]
fn a_failed_step_closes_its_block() {
    let mut p = Play::new("ahead closing");
    let c = p.pool(false).unwrap();
    let (handle, refused) = (p.handles[0], Err(No::Step(Abort::Refused)));
    let sent = p.round(&SIGNERS, Commit, &[c.commit(1)]).unwrap();
    let m = c.reveal(c.committed(1, &sent).unwrap(), CTX, MSG).unwrap().1;
    assert_eq!(p.send(0, Reveal(CTX, MSG), &m), Err(No::Duty("no approval for these sets")));
    // Series 0 keeps the block that waits for its approval, series 1 loses both blocks, and series 2 one.
    for b in [0, 2, 3, 5] {
        assert!(p.send(0, Commit, &c.commit(b)).is_ok() && p.send(0, Score, &c.commit(b)).is_err());
    }
    assert!(p.send(0, Commit, &[4]).is_err() && p.send(0, Commit, &[4, 1]).is_err());
    let host = p.site.at(0);
    assert_eq!([0, 1, 2].map(|s| host.work_ahead(handle, s)), [Ok(()), refused, Ok(())]);
    // A timeout does the same.
    [6, 7].iter().for_each(|&b| host.expire_ahead(handle, Some(b)));
    assert!(host.work_ahead(handle, 3).is_err());
    assert_eq!(host.work_ahead(handle + 1, 0), Err(No::Duty("no such pool")));
    // Each step of a block, on the last block of a series at another signer, whose first block the link has closed.
    let steps = [Commit, Reveal(CTX, MSG), Score, Prove, Coin, Second, Open, Answer];
    for (x, step) in steps.into_iter().enumerate() {
        let (i, s) = (SIGNERS[1 + x / 4], x % 4);
        let handle = p.handles[i];
        p.approve(i, &SIGNERS);
        p.site.at(i).close(LINK, handle, Some(2 * s)).unwrap();
        assert!(matches!(p.send(i, step, &[2 * s as u8 + 1, 0, 0]), Err(No::Step(_))));
        assert!(p.site.at(i).work_ahead(handle, s).is_err());
    }
}

#[test]
fn a_damaged_string_serves_nothing() {
    let mut p = Play::new("ahead damage");
    let path = p.site.folder(2).join(format!("string-{}-2", harness::hex(&p.site.kid)));
    let whole = std::fs::read(&path).unwrap();
    let mut cut = whole.clone();
    *cut.last_mut().unwrap() ^= 1;
    for (bytes, serves) in [(cut, false), (whole, true)] {
        std::fs::write(&path, bytes).unwrap();
        p.site.restart(2);
        assert_eq!(p.site.at(2).serve(&SET, &SIGNERS).is_ok(), serves);
    }
}
