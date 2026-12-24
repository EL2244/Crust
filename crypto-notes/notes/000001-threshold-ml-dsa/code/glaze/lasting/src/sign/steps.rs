//! The steps of a block.
use super::*;

/// What step 8 has taken, before its tests.
pub(super) struct Taken {
    pub(super) committed: Committed,
    pub(super) bound: Bound,
    pub(super) scored: Scored,
    pub(super) asked: Asked,
    pub(super) seed: Zeroizing<Vec<u8>>,
}

impl Pool {
    /// The block that the head names.
    pub(super) fn block(&self, msg: &[u8]) -> Result<usize, Abort> {
        check(Abort::Form, msg.len() >= HEAD)?;
        let b = u32::from_le_bytes([msg[8], msg[9], msg[10], msg[11]]) as usize;
        check(Abort::State, msg[..8] == self.run.sid()[..8] && b < self.state.len())?;
        Ok(b)
    }

    fn toss(&self) -> Result<Digest, Abort> {
        self.run.toss.ok_or(Abort::State)
    }

    /// Wipes the seed, the cap and the padded shares of a block whose leaves cannot open any more.
    pub(super) fn wipe(&mut self, b: usize) {
        let (per, listed) = (self.run.request.layout.per_block, &mut self.run.listed);
        listed.seeds[b].zeroize();
        listed.mu[b].zeroize();
        if b < listed.caps.len() {
            core::mem::take(&mut listed.caps[b]).zeroize();
        }
        if (b + 1) * per <= listed.e.len() {
            listed.e[b * per..(b + 1) * per].zeroize();
        }
    }

    pub(super) fn commit(
        &mut self,
        g: &Group,
        key: &Key,
        msg: &[u8],
        fresh: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        check(Abort::Bytes, !blank(fresh))?;
        let (seeded, b) = (self.toss()?, self.block(msg)?);
        check(Abort::Form, msg.len() == HEAD)?;
        check(Abort::State, matches!(self.state[b], Block::Fresh))?;
        let (row, context) = (&g.row.core, toss::context(self.run.sid(), key.id, b as u32));
        let mut d =
            Draw::new("glaze-joined/commit", &[&context, &hedged(key, COMMIT, &context, msg, fresh)[..]]);
        let mut seed = Zeroizing::new(vec![0u8; 32]);
        d.fill(&mut seed);
        let (turn, mut drawn) = (rotation::expand(&seeded, key.id, b), Vec::with_capacity(row.per_block));
        let mut cells = Zeroizing::new(Vec::with_capacity(row.per_block * row.format.k()));
        let (rounder, cell) = (nonce::Rounder::new(), g.follows.score.cell);
        for k in 0..row.per_block {
            let attempt = b * row.per_block + k;
            let mut fixed = strings::fixed(&context, &self.run.listed.seeds[b], attempt);
            let shifts = toss::shifts(&seeded, key.id, attempt);
            let shifts = Toss { shift: shifts[0] as usize, shift2: shifts[1] as usize };
            let latent = latent::draw(&mut d, &fixed, &shifts, &turn);
            fixed.direction.zeroize();
            let down = fixed::FRAC - glaze::params::RADIUS_BITS;
            let radius = ((latent.rho + (1 << (down - 1))) >> down) as i64;
            let nonce =
                nonce::build(&mut d, &g.samplers, &rounder, &g.public, cell, &key.tested, &latent.g[..N]);
            cells.extend_from_slice(&nonce.cells);
            drawn.push(Drawn { y: nonce.y[..row.format.l()].to_vec(), latent, radius, fixed });
        }
        let mut out = Vec::with_capacity(64 + row.per_block * wire::cells_bytes(g));
        out.extend_from_slice(&ct::open(wire::pad_commit(&context, &seed)));
        let (count, mask) = (row.format.k() * N, (1u16 << row.cell_bits) - 1);
        for k in 0..row.per_block {
            let pad = Zeroizing::new(wire::cell_pad(&context, &seed, k, count, row.cell_bits));
            let mut vals = Vec::with_capacity(count);
            for x in 0..count {
                vals.push(((cells[(k * count + x) / N][x % N] + pad[x]) & mask) as u32);
            }
            wire::pack_bits(&vals, row.cell_bits, &mut out);
        }
        self.state[b] = Block::Committed(Committed { drawn, seed });
        Ok(out)
    }

    pub(super) fn reveal(&mut self, g: &Group, msg: &[u8], approved: &[u8]) -> Result<Vec<u8>, Abort> {
        let (seeded, b) = (self.toss()?, self.block(msg)?);
        check(Abort::Form, msg.len() == HEAD + 64)?;
        check(Abort::State, matches!(self.state[b], Block::Committed(_)))?;
        let Block::Committed(committed) = core::mem::replace(&mut self.state[b], Block::Spent) else {
            return Err(Abort::State);
        };
        let (digest, mu) = (wire::arrays::<64>(&msg[HEAD..])[0], glaze::fips::mu(&g.public, approved));
        let content = strings::content(self.run.sid(), &seeded, b, &self.run.request.set, &mu, &digest);
        ct::open_slice(&committed.seed);
        let out = committed.seed.to_vec();
        self.state[b] = Block::Bound(committed, Bound { digest, content, mu });
        Ok(out)
    }

    pub(super) fn score(&mut self, g: &Group, key: &Key, msg: &[u8], fresh: &[u8]) -> Result<Vec<u8>, Abort> {
        check(Abort::Bytes, !blank(fresh))?;
        let (b, per, bytes) = (self.block(msg)?, g.row.core.per_block, wire::hash_bytes(g));
        check(Abort::Form, msg.len() == HEAD + per * bytes)?;
        check(Abort::State, matches!(self.state[b], Block::Bound(..)))?;
        // From here the block has met its challenges, whatever follows.
        let Block::Bound(mut committed, bound) = core::mem::replace(&mut self.state[b], Block::Spent) else {
            return Err(Abort::State);
        };
        let context = toss::context(self.run.sid(), key.id, b as u32);
        let mut d =
            Draw::new("glaze-joined/score", &[&context, &hedged(key, SCORE, &context, msg, fresh)[..]]);
        let scores = Zeroizing::new(Vec::with_capacity(per));
        let mut scored = Scored { c_tilde: Vec::with_capacity(per), live: Vec::with_capacity(per), scores };
        let mut fit = true;
        for k in 0..per {
            let mut c_tilde = [0u8; 64];
            c_tilde[..bytes].copy_from_slice(&msg[HEAD + k * bytes..HEAD + (k + 1) * bytes]);
            let c = wire::challenge(g, &c_tilde[..bytes]);
            let live = glaze::steer::admissible(g.row.core.format, &c);
            let mut score = Fp::ZERO;
            if live && fit {
                let e = self.run.listed.e[b * per + k];
                match sent_score(g, key, &c, &committed.drawn[k].latent, e, &mut d) {
                    Some(o) => score = o,
                    None => fit = false,
                }
            }
            committed.drawn[k].latent.g.zeroize();
            committed.drawn[k].latent.rho.zeroize();
            committed.drawn[k].latent.shell.zeroize();
            scored.c_tilde.push(c_tilde);
            scored.live.push(live);
            scored.scores.push(score);
        }
        if !fit {
            self.wipe(b);
            return Err(Abort::Nobody);
        }
        ct::open_slice(&scored.scores);
        let out = wire::put_fps(&scored.scores);
        self.state[b] = Block::Scored(committed, bound, scored);
        Ok(out)
    }

    /// The tests of form of step 8, and then the one act that takes block and group.
    pub(super) fn take(
        &mut self,
        g: &Group,
        key: &Key,
        msg: &[u8],
        fresh: &[u8],
    ) -> Result<(usize, Taken), Abort> {
        check(Abort::Bytes, !blank(fresh))?;
        let b = self.block(msg)?;
        let asked = read_call(g, msg).ok_or(Abort::Form)?;
        let free = asked.group < self.called.len() && !self.called[asked.group];
        let ready = self.run.record.is_some() && asked.k < g.row.core.per_block;
        check(Abort::State, ready && free && matches!(self.state[b], Block::Scored(..)))?;
        self.called[asked.group] = true;
        let Block::Scored(committed, bound, scored) = core::mem::replace(&mut self.state[b], Block::Spent)
        else {
            return Err(Abort::State);
        };
        let seed = hedged(key, PROVE, &toss::context(self.run.sid(), key.id, b as u32), msg, fresh);
        Ok((b, Taken { committed, bound, scored, asked, seed }))
    }

    /// The tests of the joined step, with the last opening in the window, and what the call keeps.
    pub(super) fn called(&self, g: &Group, b: usize, taken: &mut Taken) -> Result<Called, Abort> {
        let (run, call) = (&self.run, &taken.asked);
        let (set, layout, record) = (&run.request.set, &run.request.layout, run.record.as_ref());
        let (record, k, attempt) = (record.ok_or(Abort::State)?, call.k, b * layout.per_block + call.k);
        let mut cms = Vec::with_capacity(set.len());
        for l in 0..set.len() {
            let seed = &call.seeds[32 * l..32 * (l + 1)];
            cms.push(wire::pad_commit(&toss::context(run.sid(), set[l], b as u32), seed));
        }
        let root = wire::sum_root(&wire::sum_leaf(run.sid(), b, k, &call.sum), k, &call.path);
        let mut summed = call.scores.clone();
        summed.push(crate::pool::moved(record.last(layout, attempt)));
        let bound = wire::bound(&cms, &root) == taken.bound.digest;
        let own = call.seeds[32 * run.place..32 * (run.place + 1)] == taken.committed.seed[..];
        let scored = taken.scored.live[k] && call.scores[run.place] == taken.scored.scores[k];
        check(Abort::State, bound && own && scored && wire::in_window(g, &summed))?;
        let cells = wire::open_sum(g, run.sid(), set, b, k, &call.sum, &call.seeds).ok_or(Abort::Form)?;
        let (pick, c_tilde) = (steer::steer(&g.steering, &taken.bound.mu, &cells), taken.scored.c_tilde[k]);
        check(Abort::State, pick.is_some_and(|pick| pick.c_tilde == c_tilde))?;
        let (lambda, mut link) = (strings::lambda(&self.toss()?, attempt), run.listed.mu[b]);
        for j in 0..4 {
            link[j] += lambda[j] * run.listed.e[attempt];
        }
        let content = taken.bound.content;
        let first = strings::first_view(&content, run.last(), k, call.group, &call.scores);
        Ok(Called {
            y: Zeroizing::new(core::mem::take(&mut taken.committed.drawn[k].y)),
            content,
            attempt: k,
            group: call.group,
            c_tilde,
            scores: call.scores.clone(),
            link: ct::open(link),
            first,
            lanes: Lanes::new(layout, run.request.far, record, attempt, call.group, &first),
        })
    }

    /// The statement of the member at place l.
    pub(super) fn statement(
        &self,
        g: &Group,
        b: usize,
        c: &Called,
        l: usize,
        link: [Fp; 4],
    ) -> Option<Statement> {
        let (run, seeded, n) = (&self.run, self.run.toss?, &g.follows.numbers);
        let (party, attempt) = (run.request.set[l], b * g.row.core.per_block + c.attempt);
        let c_tilde = &c.c_tilde[..wire::hash_bytes(g)];
        let values = held!(Zeroizing, wire::put_fps(&[c.scores[l], link[0], link[1], link[2], link[3]]));
        let (number, k) = ((party as u16).to_le_bytes(), (c.attempt as u16).to_le_bytes());
        let parts: [&[u8]; 7] =
            [&c.content, run.last(), &number, &k, c_tilde, &values, &rows::record(&g.row)];
        Some(Statement {
            context: toss::context(run.sid(), party, b as u32),
            binding: wire::digest("glaze-lasting/statement", &parts),
            attempt: attempt as u64,
            numbers: Numbers { m0: n.m0, m1: n.m1, b: n.b, constant: n.constant, slack: n.slack, n1: n.n1 },
            c: wire::challenge(g, c_tilde),
            rotation: rotation::matrix(&seeded, party, b),
            shifts: toss::shifts(&seeded, party, attempt),
            lambda: strings::lambda(&seeded, attempt),
            score: c.scores[l],
            link,
        })
    }

    /// The own block, the own leaf and the path to it.
    pub(super) fn witness(
        &self,
        key: &Key,
        b: usize,
        st: &Statement,
        drawn: &Drawn,
        k: usize,
    ) -> (relation::Block, relation::Pre, Vec<u8>) {
        let listed = &self.run.listed;
        let block = relation::Block { context: st.context, seed: listed.seeds[b], kappa: key.kappa() };
        let pre = strings::pre(&drawn.fixed, listed.e[st.attempt as usize], &listed.mu[b]);
        let path = strings::root_and_path(&st.context, &strings::shorts(&listed.leaves[b]), k).1;
        (block, pre, strings::packed(&path))
    }

    /// The own shares of the differences, under pads on V1.
    pub(super) fn differences(&self, c: &Called) -> Result<Vec<u8>, Abort> {
        let session = self.run.session.as_ref().ok_or(Abort::State)?;
        let mut shares = c.lanes.shares(session.slots());
        session.pairs.add_zero_p("glaze-lasting/difference", &[&c.first], &mut shares);
        ct::open_slice(&shares);
        Ok(write_values(&shares))
    }

    fn open_leaf(&self, g: &Group, key: &Key, b: usize, mut t: Taken) -> Result<(Called, Vec<u8>), Abort> {
        let called = self.called(g, b, &mut t)?;
        let st = self.statement(g, b, &called, self.run.place, called.link).ok_or(Abort::State)?;
        let drawn = &t.committed.drawn[called.attempt];
        let (block, pre, path) = self.witness(key, b, &st, drawn, called.attempt);
        #[cfg(not(lean))]
        let path = Zeroizing::new(path);
        let proof = relation::prove(&st, &block, &self.run.listed.caps[b], &pre, drawn.radius, &t.seed);
        let proof = proof.map_err(|_| Abort::Nobody)?;
        let mut out = wire::put_fps(&called.link);
        out.extend_from_slice(&self.differences(&called)?);
        out.extend_from_slice(&path);
        out.extend_from_slice(&proof);
        ct::open_slice(&out);
        Ok((called, out))
    }

    pub(super) fn prove(&mut self, g: &Group, key: &Key, msg: &[u8], fresh: &[u8]) -> Result<Vec<u8>, Abort> {
        let (b, taken) = self.take(g, key, msg, fresh)?;
        let made = self.open_leaf(g, key, b, taken);
        self.wipe(b);
        let (called, out) = made?;
        self.state[b] = Block::Proved(Wiped::new(called));
        Ok(out)
    }

    /// Bytes of the sums of the differences.
    pub(super) fn sums_bytes(&self) -> usize {
        fp_bytes(Lanes::count(&self.run.request.layout))
    }

    /// The shares of the link, with the own one at the own place, and the sums of the differences.
    pub(super) fn read_sums(
        &self,
        c: &Called,
        links: &[u8],
        sums: &[u8],
    ) -> Result<(Vec<[Fp; 4]>, Vec<moulin_core::field::Fp>), Abort> {
        let (links, mut values) = (read_links(links).ok_or(Abort::Form)?, Vec::new());
        check(Abort::Form, fits(&[Vector::values(Lanes::count(&self.run.request.layout))], sums))?;
        check(Abort::State, links[self.run.place] == c.link)?;
        read_into(sums, &mut values);
        Ok((links, values))
    }

    /// Check on the three kinds of claims.
    pub(super) fn weighed(
        &mut self,
        loaded: &Loaded,
        b: usize,
        c: &Called,
        links: &[[Fp; 4]],
        sums: &[moulin_core::field::Fp],
        vw: &Digest,
    ) -> Result<(Checking, Vec<u8>), Abort> {
        let (seeded, run, mut link) = (self.toss()?, &mut self.run, [Fp::ZERO; 4]);
        for x in 0..4 * links.len() {
            link[x % 4] += links[x / 4][x % 4];
        }
        let (layout, record) = (&run.request.layout, run.record.as_ref().ok_or(Abort::State)?);
        let lambda = back(&strings::lambda(&seeded, b * layout.per_block + c.attempt));
        let claims = c.lanes.claims(layout, record, sums, &lambda, &back(&link));
        match &mut run.session {
            Some(session) => session.check(loaded, c.group, &claims, vw),
            None => Err(Abort::State),
        }
    }

    pub(super) fn weigh(&mut self, loaded: &Loaded, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let b = self.block(msg)?;
        check(Abort::State, matches!(self.state[b], Block::Proved(_)))?;
        let Block::Proved(called) = core::mem::replace(&mut self.state[b], Block::Spent) else {
            return Err(Abort::State);
        };
        let end = HEAD + LINK * self.run.request.set.len();
        check(Abort::Form, msg.len() == end + self.sums_bytes())?;
        let (links, sums) = self.read_sums(&called, &msg[HEAD..end], &msg[end..])?;
        let digest = strings::second_view(&called.first, &msg[HEAD..end], &[], &msg[end..]);
        let (checking, out) = self.weighed(loaded, b, &called, &links, &sums, &digest)?;
        let weighed = Weighed { called: unboxed!(called), view: View { digest, links }, tossed: None };
        self.state[b] = Block::Weighed(Wiped::new(weighed), Wiped::new(checking));
        Ok(out)
    }

    /// The column tests of Check. The caller ends the pool at a refusal.
    pub(super) fn test(&mut self, loaded: &mut Loaded, b: usize, msg: &[u8]) -> Result<Write, Abort> {
        let Block::Weighed(weighed, checking) = core::mem::replace(&mut self.state[b], Block::Spent) else {
            return Err(Abort::State);
        };
        let end = HEAD + (self.run.request.set.len() - 1) * check::bytes(self.run.request.plan.lanes);
        check(Abort::Form, msg.len() >= end)?;
        let (tested, write) = match &mut self.run.session {
            Some(session) => session.test(loaded, unboxed!(checking), &msg[HEAD..end])?,
            None => return Err(Abort::State),
        };
        self.waiting = Some(Waiting::Answer(b, weighed, Wiped::new(tested), msg[end..].to_vec()));
        Ok(write)
    }

    /// Whether path and proof of the member at place l open to the node of its block.
    fn holds(&self, g: &Group, b: usize, w: &Weighed, l: usize, reply: &[u8]) -> bool {
        let cut = SHORT * strings::depth(g.row.core.per_block);
        let Some(public) = self.statement(g, b, &w.called, l, w.view.links[l]) else { return false };
        if reply.len() < cut {
            return false;
        }
        let path = strings::shorts(&reply[..cut]);
        if let Some(opened) = &w.tossed {
            return self.fits(b, &public, opened, l, w.called.attempt, &path, &reply[cut..]);
        }
        let Some(opened) = relation::verify(&public, &reply[cut..]) else { return false };
        let root = strings::climb(&public.context, &opened.leaf, w.called.attempt, &path);
        let node = strings::node(&public.context, &opened.block, &root);
        node[..SHORT] == *self.run.entry_of(&self.run.listed.list, l, b)
    }

    /// The tests of the proofs, once Check has accepted, and the masked response.
    pub(super) fn respond(
        &self,
        g: &Group,
        key: &Key,
        b: usize,
        w: &Weighed,
        proofs: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let places = strings::verified(self.run.place, self.run.request.set.len(), g.row.core.t);
        let replies = spans(proofs, places.len()).ok_or(Abort::Form)?;
        for i in 0..places.len() {
            check(Abort::Proof, self.holds(g, b, w, places[i], &proofs[replies[i].0..replies[i].1]))?;
        }
        let c = wire::challenge(g, &w.called.c_tilde[..wire::hash_bytes(g)]);
        Ok(response(g, key, &strings::label(&w.view.digest), &c, &w.called.y))
    }
}
