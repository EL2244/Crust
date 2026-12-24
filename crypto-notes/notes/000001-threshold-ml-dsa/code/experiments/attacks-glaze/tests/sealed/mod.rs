//! The sealed form of Glaze (proofs/resets-glaze.md, section 2, and proofs/resets-glaze-requests.md) as a thin layer
//! over the calls of the crates, on the lattice engine, with rules that a play can drop one at a time.
//!
//! Real: the engine, the pool, the blocks, the proofs at 192 bits, the tests before the tags and the parts. String,
//! nodes, digests, coins, tags and seals come from the streams of glaze. One opening request is fixed for all
//! processes, and the digest of the build is a constant. Left out: caps and fixed times, requests on several blocks,
//! Pool1 with no delivery before it, the count in the draw, and the tests of a deal, a start and an opening. So this
//! layer is no build of the form.
use attacks_glaze::honest::copy_coins;
use attacks_glaze::plain::{World, load};
use glaze::draw::Draw;
use glaze::session::{Abort, Coin, Signer};
use glaze_engine::Pool;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Lattice;
use moulin_mpc::session::{Party, Step};

pub type Node = [u8; 48];
pub type Tag = [u8; 32];

/// The rules in the first column of Table 4 of the requests.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Rule {
    /// The own private part hashes to the digest at the own place.
    Digest,
    /// (R2), for the reference string: the process forms it, and no call takes it from the caller.
    OwnTables,
    /// (R4): a round that the engine does not await runs no call.
    Turns,
    /// A request on a marked block is ignored. Without the rule the call refuses it, after the tags.
    MarksFirst,
    /// A request of Reveal with no approval is ignored. Without the rule the call reads the approval, after the tags.
    ApprovalsFirst,
    /// The bytes of a call are coins of its node. Without the rule each call draws them from the party's source.
    NodeCoins,
}

/// The names of requests. Pool1 brings the last delivery of the engine, and FirstCommit the openings of the check.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Name {
    Engine(usize),
    Pool1,
    Pool(usize),
    FirstCommit,
    Commit,
    Reveal,
    Score,
    Prove,
    Answer,
}

/// A request to one place. In Answer the private part is the own digest and the replies of the others.
#[derive(Clone)]
pub struct Request {
    pub name: Name,
    pub common: Vec<u8>,
    pub digests: Vec<Node>,
    pub private: Vec<u8>,
}

/// What leaves a process: a tag for each place, with zeros at its own, and the parts under the seal.
#[derive(Clone, PartialEq, Eq)]
pub struct Reply {
    pub tags: Vec<Tag>,
    pub sealed: Vec<u8>,
}

pub fn hash<const N: usize>(label: &str, parts: &[&[u8]]) -> [u8; N] {
    let mut out = [0; N];
    Draw::new(label, parts).fill(&mut out);
    out
}

pub fn digest(bytes: &[u8]) -> Node {
    hash("sealed/digest", &[bytes])
}

pub fn xor(a: &[u8], b: &[u8]) -> Vec<u8> {
    a.iter().zip(b).map(|(x, y)| x ^ y).collect()
}

fn two(x: usize) -> [u8; 2] {
    (x as u16).to_le_bytes()
}

/// The tag from one place to another on a node, under their key of the compiler.
pub fn tag(key: &[u8; 32], from: usize, to: usize, node: &Node) -> Tag {
    hash("sealed/tag", &[key, &two(from), &two(to), node])
}

/// The replies in a request of Answer after the own digest, if they are m - 1 strings after their lengths.
fn listed(mut rest: &[u8], count: usize) -> Option<Vec<&[u8]>> {
    let mut out = Vec::new();
    for _ in 0..count {
        let (length, tail) = rest.split_at_checked(4)?;
        let (reply, tail) = tail.split_at_checked(u32::from_le_bytes(length.try_into().ok()?) as usize)?;
        out.push(reply);
        rest = tail;
    }
    rest.is_empty().then_some(out)
}

impl Request {
    pub fn plain(name: Name, common: Vec<u8>) -> Request {
        Request { name, common, digests: Vec::new(), private: Vec::new() }
    }

    /// The block that the request names.
    pub fn block(&self) -> Option<usize> {
        let at = match self.name {
            Name::Engine(_) | Name::Pool1 | Name::Pool(_) => return None,
            Name::FirstCommit => self.common.len() - 2,
            _ => 32,
        };
        Some(u16::from_le_bytes([self.common[at], self.common[at + 1]]) as usize)
    }

    /// The message in a request of Reveal.
    pub fn message(&self) -> Option<&[u8]> {
        let length = u32::from_le_bytes(self.common.get(34..38)?.try_into().ok()?) as usize;
        self.common.get(38..38 + length)
    }
}

/// The dealt key with the keys of the compiler, the opening request, and all that follows from public data.
pub struct Session {
    pub world: World,
    pub blocks: usize,
    pub request: glaze_engine::Request,
}

impl Session {
    pub fn new(world: World, blocks: usize) -> Session {
        let request = glaze_engine::Request::new(&world.group, &world.set, blocks);
        Session { world, blocks, request }
    }

    pub fn signers(&self) -> usize {
        self.world.set.len()
    }

    /// The key of the compiler that two places share, or the own key of a place.
    pub fn key(&self, i: usize, j: usize) -> [u8; 32] {
        self.world.seeds.get("compiler", i.min(j), i.max(j) as u64)
    }

    /// The reference string of the engine.
    pub fn tables(&self) -> Crs {
        let mut crs = Crs::new();
        self.request.expand(&mut crs).expect("the pool fits the caps");
        crs
    }

    /// The last round of the program.
    pub fn last(&self) -> usize {
        3 + (self.world.group.row().chain - 1).max(6)
    }

    /// Table 1: common part, private part and reply of the request for round r at a place.
    fn engine_row(&self, r: usize, place: usize) -> Option<(usize, usize, usize)> {
        let (m, n, a, last) =
            (self.signers(), self.world.group.row().chain, self.request.attempts(), self.last());
        let placement = self.request.placement().expect("a placement");
        let (nc, np) = (placement.layout().ciphertexts(), placement.layout().pairs());
        let log = |x: usize| x.next_power_of_two().trailing_zeros() as usize;
        let v = |x: usize| (11 * x).div_ceil(2);
        let o = |r: usize| [5, 9, 5, 3, 2].get(r - 4).copied().unwrap_or(1);
        let (lambda, t) = (log(m), 32 * (m - 1));
        Some(match r {
            0 => (32 * m, 0, 64),
            1 => (64 * m, 0, 1_109_632 + 233_472 * nc),
            2 => (52_608 * m + 1_057_024 + 233_472 * nc, 0, 157_760 + t),
            3 => (64 * m + 2048 * (77 + lambda), t, 2048 * (40 + log(15 * m + 1)) * np + 3584),
            4 => (
                v((n + 7) * a) + 32 * (112 + 3 * lambda),
                v(placement.layout().held_count(place, m)),
                v(5 * a),
            ),
            _ if r <= last => (v(o(r - 1) * a), 0, v(o(r) * a)),
            _ if r == last + 1 => (v(a), 0, 64 + t),
            _ if r == last + 2 => (64 * m, t, 831_872),
            _ if r == last + 3 => (52_224 * m + 634_240 + 2048 * (71 + lambda), 0, 64 + t),
            _ if r == last + 4 => (64 * m, t, 39_424),
            _ if r == last + 5 => (10_752 * m + 2048 * (14 + lambda), 0, t),
            _ => return None,
        })
    }

    /// The bytes of a reply to Prove before its proof.
    pub fn before_proof(&self) -> usize {
        let depth = glaze::tree::depth(self.blocks + self.request.attempts());
        6374 + self.world.group.proof().salt_bytes + 128 * depth
    }

    /// Tables 1 and 2: the length L of each part of the reply, at the parameters for 192 bits.
    pub fn lengths(&self, name: Name) -> Vec<usize> {
        let (g, a) = (&self.world.group, self.request.attempts());
        let commit = 64 + g.cells_bytes() * g.per_block();
        match name {
            Name::Engine(r) => vec![self.engine_row(r, 0).expect("a round").2],
            Name::Pool1 => vec![192],
            Name::Pool(r) => vec![[32, 24 * a, 32, 64, 50][r - 2]],
            Name::FirstCommit => vec![0, commit],
            Name::Commit => vec![commit],
            Name::Reveal => vec![32],
            Name::Score => vec![6 * g.per_block()],
            Name::Prove => vec![self.before_proof() + 50_848],
            Name::Answer => vec![g.response_bytes()],
        }
    }

    /// (R5): the bytes under the seal.
    pub fn sealed_length(&self, name: Name) -> usize {
        self.lengths(name).iter().map(|l| 1 + l.max(&2)).sum()
    }

    /// (R3).
    fn parses(&self, r: &Request, place: usize) -> bool {
        let (g, m, a) = (&self.world.group, self.signers(), self.request.attempts());
        let (common, private) = match r.name {
            Name::Engine(round) => match self.engine_row(round, place) {
                Some((common, private, _)) => (common, private),
                None => return false,
            },
            Name::Pool1 => (36 + 2 * m, 32 * (m - 1)),
            Name::Pool(round @ 2..=6) => ([192 * m, 32 * m, 24 * a, 32 * m, 64 * m][round - 2], 0),
            Name::Pool(_) => return false,
            Name::FirstCommit => (50 * m + 34, 0),
            Name::Commit => (34, 0),
            Name::Reveal => match r.message() {
                Some(message) => (38 + message.len() + 64 * m + g.cells_bytes() * g.per_block(), 0),
                None => return false,
            },
            Name::Score => (34 + 32 * m, 0),
            Name::Prove => (36 + 6 * m, 0),
            Name::Answer => {
                let replies = r.private.get(48..).and_then(|rest| listed(rest, m - 1));
                return r.common.len() == 34 && r.digests.is_empty() && replies.is_some();
            }
        };
        let digests = if private > 0 { m } else { 0 };
        (r.common.len(), r.private.len(), r.digests.len()) == (common, private, digests)
    }

    fn numbers(&self) -> Vec<u8> {
        self.world.set.iter().flat_map(|&p| two(p)).collect()
    }

    /// The node of a request that parses, from its parent. The first node hashes key, set, count of blocks and strings.
    pub fn node(&self, parent: Option<Node>, r: &Request, place: usize) -> Node {
        let Some(parent) = parent else {
            let pk = &self.world.group.public().pk;
            return hash("sealed/first", &[pk, &self.numbers(), &two(self.blocks), &r.common]);
        };
        let mut digests = r.digests.clone();
        if r.name == Name::Answer {
            let replies = listed(&r.private[48..], self.signers() - 1).expect("it parses");
            digests = replies.iter().map(|reply| digest(reply)).collect();
            digests.insert(place, r.private[..48].try_into().expect("48 bytes"));
        }
        let name = format!("{:?}", r.name);
        hash("sealed/node", &[&parent, name.as_bytes(), &r.common, digests.as_flattened()])
    }

    /// Puts a seal on, or takes it off, with the tags of all others to this place.
    pub fn seal(&self, node: &Node, place: usize, tags: &[Tag], bytes: &[u8]) -> Vec<u8> {
        let key = tags.iter().fold(vec![0; 32], |sum, t| xor(&sum, t));
        let mut stream = vec![0; bytes.len()];
        Draw::new("sealed/stream", &[node, &self.numbers(), &two(place), &key]).fill(&mut stream);
        xor(bytes, &stream)
    }
}

/// One process of an honest party.
pub struct Process<'a> {
    s: &'a Session,
    place: usize,
    dropped: Option<Rule>,
    seed: [u8; 32],
    pub string: [u8; 32],
    node: Option<Node>,
    tables: Crs,
    engine: Option<Party<Pool<Lattice>>>,
    awaited: usize,
    signer: Signer,
    ready: bool,
    marks: Vec<usize>,
    approved: Vec<Vec<u8>>,
    /// The party's source, which the adversary may set, and the count of its uses.
    pub source: [u8; 32],
    drawn: usize,
    /// For the judge alone: the pool id and the coins that the engine delivered.
    pub held: Option<([u8; 32], Vec<Coin>)>,
}

impl<'a> Process<'a> {
    /// A start on the store, and the opening with its one draw.
    pub fn open(s: &'a Session, place: usize, source: [u8; 32], dropped: Option<Rule>) -> Process<'a> {
        let draw: [u8; 64] = hash("source", &[&source, &two(0)]);
        let both: [u8; 64] = hash("sealed/string", &[&two(place), &s.key(place, place), &draw, b"one build"]);
        Process {
            s,
            place,
            dropped,
            seed: both[..32].try_into().expect("32 bytes"),
            string: both[32..].try_into().expect("32 bytes"),
            node: None,
            tables: s.tables(),
            engine: None,
            awaited: 0,
            signer: Signer::new(s.world.group.clone(), load(&s.world.group, &s.world.stores[place])),
            ready: false,
            marks: Vec::new(),
            approved: Vec::new(),
            source,
            drawn: 0,
            held: None,
        }
    }

    fn keeps(&self, rule: Rule) -> bool {
        self.dropped != Some(rule)
    }

    pub fn approve(&mut self, message: &[u8]) {
        self.approved.push(message.to_vec());
    }

    /// A mark stays, and wipes nothing before the pool is ready.
    pub fn retire(&mut self, block: usize) {
        self.marks.push(block);
        if self.ready {
            self.signer.retire(block).expect("a ready pool has this block");
        }
    }

    /// One request, with the reference string that the caller lends. None if the request is ignored.
    pub fn take(&mut self, r: &Request, lent: &Crs) -> Option<Reply> {
        let (s, me) = (self.s, self.place);
        if !s.parses(r, me) || (r.name == Name::Engine(0)) != self.node.is_none() {
            return None;
        }
        if r.name == Name::Engine(0) && r.common[32 * me..32 * me + 32] != self.string {
            return None;
        }
        if self.keeps(Rule::Digest) && !r.digests.is_empty() && digest(&r.private) != r.digests[me] {
            return None;
        }
        if self.keeps(Rule::MarksFirst) && r.block().is_some_and(|b| self.marks.contains(&b)) {
            return None;
        }
        if self.keeps(Rule::ApprovalsFirst) && r.name == Name::Reveal && self.approval(r).is_none() {
            return None;
        }
        let node = s.node(self.node, r, me);
        self.node = Some(node);
        let mut parts = Vec::new();
        for (made, length) in self.calls(r, &node, lent).into_iter().zip(s.lengths(r.name)) {
            let end = parts.len() + 1 + length.max(2);
            parts.push(u8::from(made.is_ok()));
            match made {
                Ok(bytes) => parts.extend(bytes),
                Err(Abort::Party(j)) => parts.extend(two(j + 1)),
                Err(_) => {}
            }
            // A part is filled and never cut. By Lemma 1 no reply is too long for it.
            parts.resize(end.max(parts.len()), 0);
        }
        let others = || (0..s.signers()).filter(move |&j| j != me);
        let mut tags = vec![[0; 32]; s.signers()];
        others().for_each(|j| tags[j] = tag(&s.key(me, j), me, j, &node));
        let expected: Vec<Tag> = others().map(|j| tag(&s.key(me, j), j, me, &node)).collect();
        Some(Reply { tags, sealed: s.seal(&node, me, &expected, &parts) })
    }

    fn approval(&self, r: &Request) -> Option<&Vec<u8>> {
        self.approved.iter().find(|a| Some(&a[..]) == r.message())
    }

    fn coins<const N: usize>(&mut self, node: &Node, part: usize) -> [u8; N] {
        if self.keeps(Rule::NodeCoins) {
            return hash("sealed/coins", &[&self.seed, &two(self.place), node, &two(part)]);
        }
        self.drawn += 1;
        hash("source", &[&self.source, &two(self.drawn)])
    }

    /// One round of the engine, or its last delivery. A refusal ends the engine and names nobody.
    fn round(&mut self, named: usize, reply: &[u8], lent: &Crs) -> Result<Vec<u8>, Abort> {
        if self.keeps(Rule::Turns) && named != self.awaited {
            return Err(Abort::Nobody);
        }
        let crs = if self.keeps(Rule::OwnTables) { &self.tables } else { lent };
        let step = self.engine.as_mut().ok_or(Abort::Nobody)?.round(crs, reply);
        self.awaited += 1;
        match step {
            Ok(Step::Send(message)) => return Ok(message),
            Ok(Step::Done(mut coins)) => {
                self.held = Some((coins.pool(), copy_coins(coins.shares_mut())));
                self.signer.take_coins(coins);
            }
            _ => {}
        }
        self.engine = None;
        Err(Abort::Nobody)
    }

    /// The calls of a request in their order, with one result for each part.
    fn calls(&mut self, r: &Request, node: &Node, lent: &Crs) -> Vec<Result<Vec<u8>, Abort>> {
        let s = self.s;
        let one = match r.name {
            Name::Engine(0) => {
                let bytes = self.coins::<64>(node, 0);
                let crs = if self.keeps(Rule::OwnTables) { &self.tables } else { lent };
                let (_, task) = Pool::<Lattice>::coordinator(&s.request).expect("a task");
                match Pool::<Lattice>::party(crs, self.signer.key(), &s.request, &task, &bytes) {
                    Ok((engine, message)) => {
                        (self.engine, self.awaited) = (Some(engine), 1);
                        Ok(message)
                    }
                    Err(_) => Err(Abort::Nobody),
                }
            }
            Name::Engine(round) => self.round(round, &[&r.common[..], &r.private].concat(), lent),
            Name::Pool1 => {
                let _ = self.round(s.last() + 6, &r.private, lent);
                let bytes = self.coins(node, 1);
                self.signer.pool_start(&r.common, &bytes)
            }
            Name::Pool(2) => self.signer.pool_echo(&r.common),
            Name::Pool(3) => self.signer.pool_toss(&r.common),
            Name::Pool(4) => self.signer.pool_link(&r.common),
            Name::Pool(5) => {
                let bytes = self.coins(node, 0);
                self.signer.pool_check(&r.common, &bytes)
            }
            Name::Pool(_) => self.signer.pool_settle(&r.common),
            Name::FirstCommit => {
                let (openings, head) = r.common.split_at(r.common.len() - 34);
                let ready = self.signer.pool_ready(openings);
                if ready.is_ok() {
                    self.ready = true;
                    self.marks.clone().into_iter().for_each(|b| self.signer.retire(b).expect("a block"));
                }
                let bytes = self.coins(node, 1);
                return vec![ready.map(|()| Vec::new()), self.signer.commit(head, &bytes)];
            }
            Name::Commit => {
                let bytes = self.coins(node, 0);
                self.signer.commit(&r.common, &bytes)
            }
            Name::Reveal => {
                let message = r.message().expect("it parses").to_vec();
                let held = self.keeps(Rule::ApprovalsFirst) || self.approval(r).is_some();
                let approved = if held { message } else { [&message[..], b", not approved"].concat() };
                self.signer.reveal(&r.common, &approved)
            }
            Name::Score => {
                let bytes = self.coins(node, 0);
                self.signer.score(&r.common, &bytes)
            }
            Name::Prove => self.signer.prove(&r.common),
            Name::Answer => self.signer.answer(&[&r.common[..], &r.private[48..]].concat()),
        };
        vec![one]
    }
}
