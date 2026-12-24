//! A cheating signer for tests. It adds no step to an honest call.
use super::*;

impl Signer {
    fn run(&mut self) -> &mut Run {
        &mut self.pool.as_mut().expect("a pool").run
    }

    /// Another secret than the one committed: of Toss (0) after List, or of the early toss (1) after Roots.
    pub fn bend_secret(&mut self, which: usize) {
        self.run().bend_secret(which);
    }

    /// After round 1: other pieces of the tosses than those committed.
    pub fn bend_pieces(&mut self) {
        self.run().bend_pieces();
    }

    /// After List: moves the padded share of u of an attempt, or of mu of a block, off its leaf.
    pub fn bend_share(&mut self, attempt: Option<usize>, block: usize) {
        let listed = &mut self.run().listed;
        match attempt {
            Some(a) => listed.e[a] += Fp::ONE,
            None => listed.mu[block][2] += Fp::ONE,
        }
    }

    /// Step 8 on a request that lists another score at the own place. The proof is made for the true score, and all
    /// else follows the request.
    pub fn prove_listed(&mut self, msg: &[u8], fresh: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        let (g, key, pool) = (&self.group, &self.key, self.pool.as_mut().expect("a pool"));
        let (b, mut taken) = pool.take(g, key, msg, fresh)?;
        let listed = taken.asked.scores[pool.run.place];
        let own = core::mem::replace(&mut taken.scored.scores[taken.asked.k], listed);
        let called = pool.called(g, b, &mut taken)?;
        let mut st = pool.statement(g, b, &called, pool.run.place, called.link).ok_or(Abort::State)?;
        st.score = own;
        let drawn = &taken.committed.drawn[called.attempt];
        if key.form.tossed() {
            return pool.fix_on(key, b, called, &st, drawn, &taken.seed);
        }
        let (block, pre, path) = pool.witness(key, b, &st, drawn, called.attempt);
        let proof = relation::prove(&st, &block, &pool.run.listed.caps[b], &pre, drawn.radius, &taken.seed);
        let out =
            [wire::put_fps(&called.link), pool.differences(&called)?, path, proof.expect("a proof")].concat();
        pool.state[b] = Block::Proved(Wiped::new(called));
        Ok(out)
    }

    /// The shares of slots and squares, the digest of the session, and the toss seed and the early seed.
    pub fn seen(&mut self) -> ([Vec<moulin_core::field::Fp>; 2], Digest, [Digest; 2]) {
        let run = self.run();
        let session = run.session.as_ref().expect("a session");
        let shares = [session.slots().to_vec(), session.squares().to_vec()];
        (shares, *run.last(), [run.toss.unwrap_or([0; 64]), run.listed.early])
    }

    /// The seed, the padded shares of u and of mu, and the cap of a block.
    pub fn block_view(&mut self, b: usize) -> ([u8; 32], Vec<Fp>, [Fp; 4], Vec<u8>) {
        let run = self.run();
        let (per, listed) = (run.request.layout.per_block, &run.listed);
        (listed.seeds[b], listed.e[b * per..(b + 1) * per].to_vec(), listed.mu[b], listed.caps[b].clone())
    }

    /// The digests of the leaves by block, and the halves.
    pub fn hashes(&mut self) -> (Vec<Vec<u8>>, Vec<u8>) {
        let listed = &self.run().listed;
        (listed.leaves.clone(), listed.halves.clone())
    }

    /// Puts the name, the toss seed, the seed of block 0 and its shares of another pool in place of the own.
    pub fn take_over(&mut self, sid: &Digest, toss: &Digest, seed: &[u8; 32], e: &[Fp]) {
        let run = self.run();
        run.rename(sid);
        (run.toss, run.listed.seeds[0], run.listed.e) = (Some(*toss), *seed, e.to_vec());
    }

    /// The session of the pool, from round 1 on.
    pub fn session(&mut self) -> &mut crate::session::Session {
        self.run().session.as_mut().expect("a session")
    }

    /// Whether the signer holds a pool.
    pub fn pooled(&self) -> bool {
        self.pool.is_some()
    }

    /// The bytes of each box of state that holds a digest, and of a place in the list of blocks.
    pub fn sizes() -> (Vec<usize>, usize) {
        let steps = [size_of::<Called>(), size_of::<Weighed>(), size_of::<Checking>()];
        (
            [&steps[..], &[size_of::<Pool>(), size_of::<tossed::Held>(), size_of::<tossed::Seen>()]].concat(),
            size_of::<Block>(),
        )
    }
}
