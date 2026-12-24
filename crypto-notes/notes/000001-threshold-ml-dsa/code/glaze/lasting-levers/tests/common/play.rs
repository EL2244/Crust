//! A coordinator that tests play by hand, among five signers on dealt stores of the small form.
use super::base::keys::{Listed, REDUCED};
use super::host::{Ask, Host, Refused};
use glaze::params::P;
use glaze_joined::form::Form as Kind;
use glaze_joined::keys::{Group, Key};
use glaze_lasting_levers::class::Class;
use glaze_lasting_levers::coordinator::{self, Block, Public};
use glaze_lasting_levers::error::Abort;
use glaze_lasting_levers::layout::Layout;
use glaze_lasting_levers::member::Member;
use glaze_lasting_levers::pool::{Levers, Request};
use std::sync::{Arc, OnceLock};

const ROW: u8 = 207;

pub type Sent = Result<Vec<u8>, Abort>;

/// Keys at 5 of 5, or under a lower threshold, with the window of the row or one that takes all residues.
pub fn keys(t: usize, per_block: usize, wide: bool) -> (Arc<Group>, Vec<Key>) {
    static DEALT: OnceLock<Listed> = OnceLock::new();
    let key = DEALT.get_or_init(|| Listed::passing_in(Kind::PLAIN, &[ROW], 0, 1).under_reduced());
    let (mut group, mut keys) =
        (key.group(ROW, REDUCED, key.assumed(ROW, REDUCED)).expect("a group"), key.keys(ROW));
    (group.row.core.t, group.row.core.per_block) = (t, per_block);
    let scale = glaze::list::scale(&group.row.core);
    for k in keys.iter_mut() {
        k.share.iter_mut().flatten().for_each(|x| *x *= scale);
        k.scale = scale;
    }
    if wide {
        (group.follows.score.level, group.follows.score.window) = (0, P as i64);
    }
    (Arc::new(group), keys)
}

pub fn hosts(t: usize, per_block: usize, wide: bool) -> (Arc<Group>, Vec<Host>) {
    let (group, keys) = keys(t, per_block, wide);
    let members: Vec<_> = keys.iter().map(|k| Member::of(&group, k).expect("a member")).collect();
    let hosts = super::hosts(&group, super::dealt(super::SMALL, &members, &[3; 32]), keys);
    (group, hosts)
}

pub fn why(refused: Refused) -> Abort {
    match refused {
        Refused::Step(why) => why,
        other => panic!("{other:?}"),
    }
}

pub fn sent(all: Vec<Sent>) -> Vec<Vec<u8>> {
    all.into_iter().map(|x| x.expect("an honest step")).collect()
}

pub fn refusals(all: &[Sent]) -> Vec<Option<Abort>> {
    all.iter().map(|x| x.as_ref().err().copied()).collect()
}

pub struct Play {
    pub group: Arc<Group>,
    pub hosts: Vec<Host>,
    pub request: Request,
    pub hub: coordinator::Pool,
    /// The messages of the open round, and its number.
    pub messages: Vec<Vec<u8>>,
    pub round: usize,
    pub starts: u8,
}

impl Play {
    /// Round 0 of a pool in which each attempt passes the window.
    pub fn new(t: usize, per_block: usize, blocks: usize, groups: usize) -> Play {
        Play::on(hosts(t, per_block, true), blocks, groups)
    }

    pub fn on((group, hosts): (Arc<Group>, Vec<Host>), blocks: usize, groups: usize) -> Play {
        let request = super::request(&group, &hosts, blocks, groups);
        let hub = coordinator::Pool::new(&request).0;
        let mut play = Play { group, hosts, request, hub, messages: Vec::new(), round: 0, starts: 0 };
        play.again();
        play
    }

    /// A new pool on the same request.
    pub fn again(&mut self) {
        let (hub, task) = coordinator::Pool::new(&self.request);
        let (request, fresh) = (self.request.clone(), [self.starts + 1; 64]);
        self.messages = sent(self.each(|_, h| h.start(&request, &task, &fresh)));
        (self.hub, self.round, self.starts) = (hub, 0, self.starts + 1);
    }

    /// One call at all hosts, side by side.
    pub fn each(&mut self, f: impl Fn(usize, &mut Host) -> Result<Vec<u8>, Refused> + Sync) -> Vec<Sent> {
        let f = &f;
        std::thread::scope(|s| {
            let start = |(p, h)| {
                let thread = std::thread::Builder::new().stack_size(1 << 23);
                thread.spawn_scoped(s, move || f(p, h).map_err(why)).expect("a thread")
            };
            let running: Vec<_> = self.hosts.iter_mut().enumerate().map(start).collect();
            running.into_iter().map(|t| t.join().expect("a host ends")).collect()
        })
    }

    /// The replies to the open round, with no word.
    pub fn close(&mut self) -> Vec<Vec<u8>> {
        self.worded(false)
    }

    /// The same, with a word if it is asked for and fits.
    pub fn worded(&mut self, word: bool) -> Vec<Vec<u8>> {
        self.messages.iter().enumerate().for_each(|(p, m)| self.hub.take(p, m).expect("a message"));
        self.hub.close().expect("a closed round");
        self.hub.replies(word && self.hub.takes_word()).expect("replies")
    }

    /// Delivers replies. If all parties go on, their messages open the next round.
    pub fn deliver(&mut self, replies: &[Vec<u8>]) -> Vec<Option<Abort>> {
        assert!(self.round < 999, "a session with no end");
        let out = self.each(|p, h| h.round(&replies[p]));
        let refused = refusals(&out);
        if refused.iter().all(Option::is_none) {
            (self.messages, self.round) = (sent(out), self.round + 1);
        }
        refused
    }

    /// Honest rounds, until the messages of this round are sent. Multiply is round 5, or 4 in a hashed class.
    pub fn upto(&mut self, round: usize) {
        while self.round < round {
            let replies = self.close();
            assert_eq!(self.deliver(&replies), vec![None; replies.len()]);
        }
    }

    /// Honest rounds with a word wherever it fits, until all blocks are ready.
    pub fn ready(&mut self) {
        while !self.hub.over() {
            let replies = self.worded(true);
            assert_eq!(self.deliver(&replies), vec![None; replies.len()]);
        }
    }

    /// The layout of the pool.
    pub fn layout(&self) -> Layout {
        let (row, [blocks, groups]) = (&self.group.row, self.request.counts());
        let made = Layout::new(row.core.per_block, blocks, groups, row.core.chain, row.comb, true, Class::A);
        made.expect("a layout")
    }

    /// The same hosts under other fields.
    pub fn under(&mut self, levers: Levers) {
        let (loaded, [blocks, groups]) = (&self.hosts[0].loaded, self.request.counts());
        let made =
            Request::new(&self.group, loaded.name(), loaded.form(), &[0, 1, 2, 3, 4], blocks, groups, levers);
        self.request = made.expect("a request");
        self.again();
    }

    /// What blocks borrow.
    pub fn parts(&self) -> (Arc<Group>, Public) {
        (self.group.clone(), self.hub.public())
    }

    /// A step at all parties, on one request or on one for each.
    pub fn ask(&mut self, ask: Ask, requests: &[Vec<u8>]) -> Vec<Sent> {
        self.each(|p, h| h.block(ask, &requests[p % requests.len()], &[7; 32]))
    }

    /// A step at one party.
    pub fn one(&mut self, p: usize, ask: Ask, request: &[u8]) -> Sent {
        self.hosts[p].block(ask, request, &[7; 32]).map_err(why)
    }

    pub fn approve(&mut self, message: &[u8]) {
        let (key, set) = (self.group.digest, self.request.set().to_vec());
        self.hosts.iter_mut().for_each(|h| h.approve(&key, &set, message));
    }

    /// Commit and Reveal of block b, and the request for Score.
    pub fn revealed<'p>(&mut self, parts: &'p (Arc<Group>, Public), b: usize) -> (Block<'p>, Vec<u8>) {
        let cells = sent(self.ask(Ask::Commit, &[coordinator::commit_request(&parts.1, b)]));
        let mut block = Block::new(&parts.0, &parts.1, b, &cells).expect("cells");
        self.approve(b"m");
        let seeds = sent(self.ask(Ask::Reveal, &[block.reveal_request()]));
        assert!(block.take_seeds(b"m", &seeds));
        let request = block.score_request((0..parts.0.row.core.per_block).map(|k| block.steer(k)).collect());
        (block, request)
    }

    pub fn scored<'p>(&mut self, parts: &'p (Arc<Group>, Public), b: usize) -> Block<'p> {
        let (mut block, request) = self.revealed(parts, b);
        assert!(block.take_scores(&sent(self.ask(Ask::Score, &[request]))));
        block
    }

    /// Step 8 on the attempt that the coordinator calls, and the request for Weigh.
    pub fn proved(&mut self, block: &mut Block, group: usize) -> (usize, Vec<u8>) {
        let k = block.call(&self.hub).expect("an attempt in the window");
        let replies = sent(self.ask(Ask::Prove, &[block.prove_request(k, group)]));
        (k, block.weigh_request(&self.hub, &replies).expect("a request"))
    }

    /// From that request to the requests for Answer.
    pub fn weighed(&mut self, block: &Block, request: &[u8]) -> Vec<Vec<u8>> {
        let replies = sent(self.ask(Ask::Weigh, &[request.to_vec()]));
        block.answer_requests(&replies).expect("requests")
    }

    /// A whole call: what each party says at Answer.
    pub fn called(&mut self, block: &mut Block, group: usize) -> Vec<Sent> {
        let (_, request) = self.proved(block, group);
        let each = self.weighed(block, &request);
        self.ask(Ask::Answer, &each)
    }

    /// The marks of all parties.
    pub fn marks(&self) -> Vec<Vec<usize>> {
        self.hosts.iter().map(|h| h.loaded.marked().expect("written")).collect()
    }

    pub fn pooled(&self) -> Vec<bool> {
        self.hosts.iter().map(|h| h.signer.pooled()).collect()
    }
}
