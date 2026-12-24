//! Fix, Call, Open and Answer, which take the place of Prove and Answer in the tossed form.
use super::*;
use crate::relation::tossed::Fixed as FirstPart;
use crate::tossed::{self as strings, OPENING, Positions, SHORT};

/// What Fix keeps until Open: the first part with the committed block, the call secret and the path of the leaf.
pub(super) struct Held {
    called: Called,
    part: FirstPart,
    secret: Zeroizing<Vec<u8>>,
    path: Zeroizing<Vec<u8>>,
}

/// What Call keeps: the view, and what it hashes of each member.
pub(super) struct View {
    digest: Digest,
    links: Vec<[Fp; 4]>,
    strings: Vec<u8>,
}

/// The phase of a block from Fix on. Open keeps the replies to Call, and the positions of the verified members.
pub(super) enum Stage {
    Fixed(Held),
    Called(Held, View),
    Opened(Called, View, Vec<u8>, Vec<Positions>),
}

impl Signer {
    /// Fix. Request: that of Prove. Reply: the share of the link (22) and the string that fixes the first part (48).
    pub fn fix(&mut self, msg: &[u8], fresh: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            match &mut self.pool {
                Some(_) if !self.key.form.tossed() => Err(Abort::Key),
                Some(p) => p.fix(&self.group, &self.key, msg, fresh),
                None => Err(Abort::Coordinator),
            }
        })
    }

    /// Call. Request: the head, all shares of the link and all strings. Reply: the call secret (32) and the half (48).
    pub fn call(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            match &mut self.pool {
                Some(p) => p.call(&self.group, msg),
                None => Err(Abort::Coordinator),
            }
        })
    }

    /// Open. Request: the head and the reply of each member to Call. Reply: the path of the leaf and both parts.
    pub fn open(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            match &mut self.pool {
                Some(p) => p.open(&self.group, msg),
                None => Err(Abort::Coordinator),
            }
        })
    }
}

#[cfg(feature = "lab")]
impl Signer {
    /// For tests alone: the first part of a fixed block.
    pub fn first_part(&self, block: usize) -> Option<Vec<u8>> {
        match &self.pool.as_ref()?.state[block] {
            Block::Tossed(stage) => match &**stage {
                Stage::Fixed(held) => Some(held.part.first()),
                _ => None,
            },
            _ => None,
        }
    }

    /// For tests alone: changes the kept string of a fixed block.
    pub fn move_string(&mut self, block: usize, at: usize) {
        if let Some(Block::Tossed(stage)) = self.pool.as_mut().map(|p| &mut p.state[block])
            && let Stage::Fixed(held) = &mut **stage
        {
            held.part.string[at] ^= 1;
        }
    }

    /// For tests alone: changes the kept view of an opened block.
    pub fn move_view(&mut self, block: usize) {
        if let Some(Block::Tossed(stage)) = self.pool.as_mut().map(|p| &mut p.state[block])
            && let Stage::Opened(_, view, ..) = &mut **stage
        {
            view.digest[0] ^= 1;
        }
    }
}

/// Answer in this form.
pub(super) fn answer(p: &mut Pool, g: &Group, key: &Key, msg: &[u8]) -> Result<Vec<u8>, Abort> {
    p.answer_tossed(g, key, msg)
}

impl Pool {
    /// The number of the stage in which a block stands, from 1 on, or 0.
    fn stage(&self, b: usize) -> usize {
        match &self.state[b] {
            Block::Tossed(stage) => match **stage {
                Stage::Fixed(_) => 1,
                Stage::Called(..) => 2,
                Stage::Opened(..) => 3,
            },
            _ => 0,
        }
    }

    /// Takes the stage, and leaves the block spent.
    fn take_stage(&mut self, b: usize) -> Result<Stage, Abort> {
        match core::mem::replace(&mut self.state[b], Block::Spent) {
            #[cfg(not(lean))]
            Block::Tossed(stage) => Ok(stage.into_inner()),
            #[cfg(lean)]
            Block::Tossed(stage) => Ok(*stage),
            _ => Err(Abort::Coordinator),
        }
    }

    fn fix(&mut self, g: &Group, key: &Key, msg: &[u8], fresh: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        if blank(fresh) {
            return Err(Abort::Bytes);
        }
        let b = self.block(msg)?;
        let call = read_call(g, msg).ok_or(Abort::Malformed)?;
        if call.k >= g.row.core.per_block || !matches!(self.state[b], Block::Scored(..)) {
            return Err(Abort::Coordinator);
        }
        // From here no other leaf of the block opens, whatever follows.
        let (mut committed, bound, scored) = match core::mem::replace(&mut self.state[b], Block::Spent) {
            Block::Scored(c, bound, scored) => (c, bound, scored),
            _ => return Err(Abort::Coordinator),
        };
        let context = toss::context(&self.ready.sid, key.id, b as u32);
        let (k, seed) = (call.k, hedged(key, PROVE, &context, msg, fresh));
        let made = match self.called(g, b, &committed, &bound, &scored, &call) {
            Ok(()) => self.first_part(g, key, b, k, &committed, &bound, &scored, &seed),
            Err(why) => Err(why),
        };
        let secret = Zeroizing::new(strings::call_secret(&context, &self.ready.seeds[b]).to_vec());
        self.wipe(g, b);
        let part = made?;
        let path = blocks::root_and_path(SHORT, &context, &blocks::shorts(SHORT, &self.ready.leaves[b]), k).1;
        let mut out = wire::put_fps(&self.ready.own_links[(b * g.row.core.per_block + k) / 4]);
        out.extend_from_slice(&part.string[..SHORT]);
        let y = Zeroizing::new(core::mem::take(&mut committed.drawn[k].y));
        let (content, c_tilde) = (bound.content, scored.c_tilde[k]);
        let called = Called { y, content, attempt: k, c_tilde, scores: call.scores, seeds: Vec::new() };
        let held = Held { called, part, secret, path: Zeroizing::new(blocks::packed(SHORT, &path)) };
        self.state[b] = Block::Tossed(Wiped::new(Stage::Fixed(held)));
        Ok(out)
    }

    /// The first part of the proof for attempt k of block b.
    #[allow(clippy::too_many_arguments)]
    fn first_part(
        &self,
        g: &Group,
        key: &Key,
        b: usize,
        k: usize,
        committed: &Committed,
        bound: &Bound,
        scored: &Scored,
        seed: &[u8],
    ) -> Result<FirstPart, Abort> {
        let r = &self.ready;
        let attempt = b * g.row.core.per_block + k;
        let claim = Claim {
            party: key.id,
            content: bound.content,
            c_tilde: scored.c_tilde[k],
            score: scored.scores[k],
            link: r.own_links[attempt / 4],
            tie: r.ties[self.place],
        };
        let (st, drawn) = (statement(g, r, b, k, &claim), &committed.drawn[k]);
        let (pre, block) = (blocks::pre(&drawn.fixed, &r.e, &r.mu, attempt), held(&st, r, key, b));
        let gamma = strings::coefficients(&r.early, &st.context);
        relation::tossed::fix(&st, &block, &r.caps[b], &gamma, &pre, drawn.radius, seed)
            .map_err(|_| Abort::Nobody)
    }

    fn call(&mut self, g: &Group, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let (b, t) = (self.block(msg)?, self.ready.set.len());
        if msg.len() != HEAD + t * (LINK + SHORT) {
            return Err(Abort::Malformed);
        }
        if self.stage(b) != 1 {
            return Err(Abort::Coordinator);
        }
        let Stage::Fixed(held) = self.take_stage(b)? else { return Err(Abort::Coordinator) };
        let (r, end, at) = (&self.ready, HEAD + t * LINK, HEAD + t * LINK + SHORT * self.place);
        let links = read_links(&msg[HEAD..end], t).ok_or(Abort::Malformed)?;
        let quartet = (b * g.row.core.per_block + held.called.attempt) / 4;
        if links[self.place] != r.own_links[quartet] || msg[at..at + SHORT] != held.part.string[..SHORT] {
            return Err(Abort::Coordinator);
        }
        let mut sum = [Fp::ZERO; 4];
        for l in 0..t {
            for j in 0..4 {
                sum[j] += links[l][j];
            }
        }
        if sum != r.links[quartet] {
            return Err(Abort::Nobody);
        }
        let c = &held.called;
        let digest = strings::view(&c.content, c.attempt, &c.scores, &msg[HEAD..end], &msg[end..]);
        let mut out = Vec::with_capacity(OPENING);
        out.extend_from_slice(&held.secret[..]);
        out.extend_from_slice(&r.halves[SHORT * b..SHORT * (b + 1)]);
        ct::open_slice(&out);
        let view = View { digest, links, strings: msg[end..].to_vec() };
        self.state[b] = Block::Tossed(Wiped::new(Stage::Called(held, view)));
        Ok(out)
    }

    fn open(&mut self, g: &Group, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let (b, t) = (self.block(msg)?, self.ready.set.len());
        if msg.len() != HEAD + t * OPENING {
            return Err(Abort::Malformed);
        }
        if self.stage(b) != 2 {
            return Err(Abort::Coordinator);
        }
        let Stage::Called(held, view) = self.take_stage(b)? else { return Err(Abort::Coordinator) };
        let (r, mut secrets, mut opens) = (&self.ready, Vec::with_capacity(32 * t), true);
        for l in 0..t {
            let sent = &msg[HEAD + OPENING * l..HEAD + OPENING * (l + 1)];
            let node = strings::node(&toss::context(&r.sid, r.set[l], b as u32), &sent[32..], &sent[..32]);
            opens &= node[..SHORT] == r.nodes[l][SHORT * b..SHORT * (b + 1)];
            secrets.extend_from_slice(&sent[..32]);
        }
        if !opens {
            return Err(Abort::Nobody);
        }
        let (places, mut positions) = (blocks::verified(self.place, t, g.row.core.t), Vec::with_capacity(t));
        for i in 0..places.len() {
            if let Some(theirs) = strings::positions(&r.sid, b, &view.digest, &secrets, r.set[places[i]]) {
                positions.push(theirs);
            }
        }
        if positions.len() < places.len() {
            return Err(Abort::Nobody);
        }
        let own = strings::positions(&r.sid, b, &view.digest, &secrets, r.party).ok_or(Abort::Nobody)?;
        let mut out = held.path.to_vec();
        ct::open_slice(&out);
        out.extend_from_slice(&held.part.open(&own));
        let opened = Stage::Opened(held.called, view, msg[HEAD..].to_vec(), positions);
        self.state[b] = Block::Tossed(Wiped::new(opened));
        Ok(out)
    }

    /// Whether path and proof of the member at place l hold at these positions, fit its string in the view and lead to
    /// its half.
    #[allow(clippy::too_many_arguments)]
    fn fits(
        &self,
        g: &Group,
        b: usize,
        called: &Called,
        view: &View,
        l: usize,
        half: &[u8],
        positions: &Positions,
        reply: &[u8],
    ) -> bool {
        let (r, cut) = (&self.ready, SHORT * blocks::depth(g.row.core.per_block));
        if reply.len() < cut {
            return false;
        }
        let claim = Claim {
            party: r.set[l],
            content: called.content,
            c_tilde: called.c_tilde,
            score: called.scores[l],
            link: view.links[l],
            tie: r.ties[l],
        };
        let public = statement(g, r, b, called.attempt, &claim);
        let root = blocks::shorts(SHORT, &r.roots[l][SHORT * b..SHORT * (b + 1)])[0];
        let gamma = strings::coefficients(&r.early, &public.context);
        match relation::tossed::verify(&public, &root, &gamma, positions, &reply[cut..]) {
            Some((opened, string)) => {
                let path = blocks::shorts(SHORT, &reply[..cut]);
                let over = blocks::climb(SHORT, &public.context, &opened.leaf, called.attempt, &path);
                string[..SHORT] == view.strings[SHORT * l..SHORT * (l + 1)]
                    && strings::half(&public.context, &opened.block, &over)[..SHORT] == *half
            }
            None => false,
        }
    }

    fn answer_tossed(&mut self, g: &Group, key: &Key, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let b = self.block(msg)?;
        if self.stage(b) != 3 {
            return Err(Abort::Coordinator);
        }
        // From here the block is spent, whatever follows.
        let Stage::Opened(called, view, sent, positions) = self.take_stage(b)? else {
            return Err(Abort::Coordinator);
        };
        let places = blocks::verified(self.place, self.ready.set.len(), g.row.core.t);
        let replies = spans(msg, HEAD, places.len()).ok_or(Abort::Malformed)?;
        for i in 0..places.len() {
            let (l, reply) = (places[i], &msg[replies[i].0..replies[i].1]);
            let half = &sent[OPENING * l + 32..OPENING * (l + 1)];
            if !self.fits(g, b, &called, &view, l, half, &positions[i], reply) {
                return Err(Abort::Proof);
            }
        }
        let c = wire::challenge(g, &called.c_tilde[..wire::hash_bytes(g)]);
        Ok(respond(g, key, &strings::label(&view.digest), &c, &called.y))
    }
}
