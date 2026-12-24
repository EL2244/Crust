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

    /// Wipes the seed and the padded shares of a block whose leaves cannot open any more.
    pub(super) fn wipe(&mut self, b: usize) {
        let (per, listed) = (self.run.request.layout.per_block, &mut self.run.listed);
        listed.seeds[b].zeroize();
        listed.mu[b].zeroize();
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
        let ready = self.run.ready[b].is_some() && asked.k < g.row.core.per_block;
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
        let (set, layout, (record, last)) = (&run.request.set, &run.request.layout, run.of_block(b)?);
        let (k, attempt) = (call.k, b * layout.per_block + call.k);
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
        let first = strings::first_view(&content, last, k, call.group, &call.scores);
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
        let (run, seeded, last) = (&self.run, self.run.toss?, self.run.of_block(b).ok()?.1);
        let (party, attempt) = (run.request.set[l], b * g.row.core.per_block + c.attempt);
        let c_tilde = &c.c_tilde[..wire::hash_bytes(g)];
        let values = held!(Zeroizing, wire::put_fps(&[c.scores[l], link[0], link[1], link[2], link[3]]));
        let (number, k) = ((party as u16).to_le_bytes(), (c.attempt as u16).to_le_bytes());
        let parts: [&[u8]; 7] = [&c.content, last, &number, &k, c_tilde, &values, &rows::record(&g.row)];
        Some(Statement {
            context: toss::context(run.sid(), party, b as u32),
            binding: wire::digest("glaze-samples/statement", &parts),
            attempt: attempt as u64,
            numbers: run.request.numbers,
            c: wire::challenge(g, c_tilde),
            rotation: rotation::matrix(&seeded, party, b),
            toss: seeded,
            shifts: toss::shifts(&seeded, party, attempt),
            lambda: strings::lambda(&seeded, attempt),
            score: c.scores[l],
            link,
        })
    }

    /// The proof on the own leaf toward the T - 1 members after this one, with its tags.
    pub(super) fn proof(
        &self,
        key: &Key,
        loaded: &Loaded,
        b: usize,
        st: &Statement,
        t: &Taken,
        verifiers: usize,
    ) -> Result<Vec<u8>, Abort> {
        let (run, drawn) = (&self.run, &t.committed.drawn[t.asked.k]);
        let (listed, set, session) =
            (&run.listed, &run.request.set, run.session.as_ref().ok_or(Abort::State)?);
        let pre = strings::pre(&drawn.fixed, listed.e[st.attempt as usize], &listed.mu[b]);
        let path = strings::root_and_path(&st.context, &strings::shorts(&listed.leaves[b]), t.asked.k).1;
        let toward = toward(set, run.place, loaded.store.party, verifiers);
        let (places, block, path) =
            (run.places(loaded, key.id, b), run.block(key, b), strings::packed(&path));
        #[cfg(not(lean))]
        let path = Zeroizing::new(path);
        let (own, all) = (&loaded.store.own, &loaded.store.provers);
        let proof =
            relation::prove(st, &places, own, &block, &pre, drawn.radius, &path, &t.seed, &toward, all);
        let proof = proof.map_err(|_| Abort::Nobody)?;
        let mut out = proof.listed;
        add_handed(&mut out, &session.pairs, run.place, set.len(), &proof.context, &proof.handed);
        Ok(out)
    }

    /// The own shares of the differences, under pads on V1.
    pub(super) fn differences(&self, c: &Called) -> Result<Vec<u8>, Abort> {
        let session = self.run.session.as_ref().ok_or(Abort::State)?;
        let mut shares = c.lanes.shares(session.slots());
        session.pairs.add_zero_p("glaze-lasting/difference", &[&c.first], &mut shares);
        ct::open_slice(&shares);
        Ok(write_values(&shares))
    }

    fn open_leaf(
        &self,
        g: &Group,
        key: &Key,
        loaded: &Loaded,
        b: usize,
        mut t: Taken,
    ) -> Result<(Called, Vec<u8>), Abort> {
        let called = self.called(g, b, &mut t)?;
        let st = self.statement(g, b, &called, self.run.place, called.link).ok_or(Abort::State)?;
        let proof = self.proof(key, loaded, b, &st, &t, g.row.core.t - 1)?;
        let mut out = wire::put_fps(&called.link);
        out.extend_from_slice(&self.differences(&called)?);
        out.extend_from_slice(&proof);
        ct::open_slice(&out);
        Ok((called, out))
    }

    pub(super) fn prove(
        &mut self,
        g: &Group,
        key: &Key,
        loaded: &Loaded,
        msg: &[u8],
        fresh: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let (b, taken) = self.take(g, key, msg, fresh)?;
        let made = self.open_leaf(g, key, loaded, b, taken);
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
        let layout = &run.request.layout;
        let lambda = back(&strings::lambda(&seeded, b * layout.per_block + c.attempt));
        let claims = c.lanes.claims(layout, &run.spare, sums, &lambda, &back(&link));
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
        let weighed = Weighed { called: unboxed!(called), view: View { digest, links } };
        self.state[b] = Block::Weighed(Wiped::new(weighed), Wiped::new(checking));
        Ok(out)
    }

    /// The tests on the proof of the member at place l that read no digit.
    fn read(
        &self,
        g: &Group,
        loaded: &Loaded,
        w: &Weighed,
        [b, l]: [usize; 2],
        listed: &[u8],
        handed: &[u8],
    ) -> Result<relation::Read, Abort> {
        let (run, cut) = (&self.run, SHORT * strings::depth(g.row.core.per_block));
        let st = self.statement(g, b, &w.called, l, w.view.links[l]).ok_or(Abort::State)?;
        check(Abort::Form, handed.len() >= TAG)?;
        let (context, places) = (st.context, run.places(loaded, run.request.set[l], b));
        let read = relation::read(st, places, cut, listed, &handed[..handed.len() - TAG]);
        let read = read.ok_or(Abort::Proof)?;
        let root = strings::climb(&context, &read.leaf, w.called.attempt, &strings::shorts(&listed[..cut]));
        check(Abort::Proof, node(&context, &root)[..] == *run.kept(l, b))?;
        let session = run.session.as_ref().ok_or(Abort::State)?;
        check(Abort::Tag, session.pairs.handed(l, PROOF, &read.context, handed).is_some())?;
        Ok(read)
    }

    /// The same on the proofs of the T - 1 members before this one.
    fn read_all(
        &self,
        g: &Group,
        loaded: &Loaded,
        b: usize,
        w: &Weighed,
        listed: &[u8],
        handed: &[u8],
    ) -> Result<Vec<relation::Read>, Abort> {
        let places = strings::verified(self.run.place, self.run.request.set.len(), g.row.core.t);
        let (spans, each) =
            (beside::spans(handed, places.len()).ok_or(Abort::Form)?, self.run.request.listed(g));
        let mut out = Vec::new();
        for i in 0..places.len() {
            let (own, other) = (&listed[each * i..each * (i + 1)], &handed[spans[i].0..spans[i].1]);
            out.push(self.read(g, loaded, w, [b, places[i]], own, other)?);
        }
        Ok(out)
    }

    /// All tests that read no digit, and then the digit tests of all proofs and of Check in one act. The caller ends
    /// the pool at a refusal.
    pub(super) fn test(
        &mut self,
        g: &Group,
        loaded: &mut Loaded,
        b: usize,
        msg: &[u8],
    ) -> Result<Write, Abort> {
        let Block::Weighed(weighed, checking) = core::mem::replace(&mut self.state[b], Block::Spent) else {
            return Err(Abort::State);
        };
        let (place, size) = (self.run.place, self.run.request.set.len());
        let (places, first) =
            (strings::verified(place, size, g.row.core.t), HEAD + (size - 1) * check::BYTES);
        let end = first + places.len() * self.run.request.listed(g);
        check(Abort::Form, msg.len() >= end)?;
        let read = self.read_all(g, loaded, b, &weighed, &msg[first..end], &msg[end..])?;
        let session = self.run.session.as_ref().ok_or(Abort::State)?;
        let checked = session.read_check(loaded, unboxed!(checking), &msg[HEAD..first])?;
        let failed = digit_tests(loaded, &self.run.request.set, place, &places, &read);
        let (tested, write) = session.test(loaded, checked, &failed)?;
        self.waiting = Some(Waiting::Answer(weighed, Wiped::new(tested)));
        Ok(write)
    }
}

/// The members after this place, each with its place among the partners in the store.
fn toward(set: &[usize], place: usize, party: usize, count: usize) -> Vec<[usize; 2]> {
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let h = set[(place + 1 + i) % set.len()];
        out.push([h, h - (h > party) as usize]);
    }
    out
}

/// Appends the handed parts under their tags, each after its length.
fn add_handed(
    out: &mut Vec<u8>,
    pairs: &Pairs,
    place: usize,
    size: usize,
    context: &Digest,
    handed: &[Vec<u8>],
) {
    for i in 0..handed.len() {
        let mut tagged = Vec::new();
        pairs.hand((place + 1 + i) % size, PROOF, context, &handed[i], &mut tagged);
        beside::put(&tagged, out);
    }
}

/// The digit tests of all proofs, by partner. A partner that sent no proof has none.
fn digit_tests(
    loaded: &Loaded,
    set: &[usize],
    place: usize,
    places: &[usize],
    read: &[relation::Read],
) -> Zeroizing<Vec<u64>> {
    let mut failed = Zeroizing::new(vec![0u64; set.len() - 1]);
    for i in 0..places.len() {
        let on = loaded.toward(set[places[i]]).1;
        failed[places[i] - (places[i] > place) as usize] = relation::test(&read[i], set[place], i, on);
    }
    failed
}
