//! A cheating signer for tests. It adds no step to an honest call.
use super::*;

impl Signer {
    fn run(&mut self) -> &mut Run {
        &mut self.pool.as_mut().expect("a pool").run
    }

    /// After round 1: another secret of Toss than the one committed.
    pub fn bend_secret(&mut self) {
        self.run().bend_secret();
    }

    /// After round 1: other pieces of the tosses than those committed.
    pub fn bend_pieces(&mut self) {
        self.run().bend_pieces();
    }

    /// After List: moves the padded share of u of an attempt, or of mu of a block, off its leaf.
    pub fn bend_share(&mut self, attempt: Option<usize>, block: usize, by: u64) {
        let listed = &mut self.run().listed;
        match attempt {
            Some(a) => listed.e[a] += Fp::new(by),
            None => listed.mu[block][2] += Fp::new(by),
        }
    }

    /// Step 8 on a request that lists another score at the own place. The proof is made for the true score, and all
    /// else follows the request.
    pub fn prove_listed(&mut self, loaded: &Loaded, msg: &[u8], fresh: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        let (g, key, pool) = (&self.group, &self.key, self.pool.as_mut().expect("a pool"));
        let (b, mut taken) = pool.take(g, key, msg, fresh)?;
        let listed = taken.asked.scores[pool.run.place];
        let own = core::mem::replace(&mut taken.scored.scores[taken.asked.k], listed);
        let called = pool.called(g, b, &mut taken)?;
        let mut st = pool.statement(g, b, &called, pool.run.place, called.link).ok_or(Abort::State)?;
        st.score = own;
        let proof = pool.proof(key, loaded, b, &st, &taken, g.row.core.t - 1)?;
        let out = [wire::put_fps(&called.link), pool.differences(&called)?, proof].concat();
        pool.state[b] = Block::Proved(Wiped::new(called));
        Ok(out)
    }

    /// The shares of slots and products, the digest of the session, and the toss seed.
    pub fn seen(&mut self) -> ([Vec<moulin_core::field::Fp>; 2], Digest, Digest) {
        let run = self.run();
        let session = run.session.as_ref().expect("a session");
        let shares = [session.slots().to_vec(), session.products().to_vec()];
        (shares, run.digest(), run.toss.unwrap_or([0; 64]))
    }

    /// The seed and the padded shares of u and of mu of a block.
    pub fn block_view(&mut self, b: usize) -> ([u8; 32], Vec<Fp>, [Fp; 4]) {
        let run = self.run();
        let (per, listed) = (run.request.layout.per_block, &run.listed);
        (listed.seeds[b], listed.e[b * per..(b + 1) * per].to_vec(), listed.mu[b])
    }

    /// The digests of the leaves by block.
    pub fn leaves(&mut self) -> Vec<Vec<u8>> {
        self.run().listed.leaves.clone()
    }

    /// The secret of Toss, and the bytes behind List and the draws.
    pub fn early_secrets(&mut self) -> ([u8; 32], [[u8; 64]; 2]) {
        self.run().early_secrets()
    }

    /// Values, tags and keys of the session toward partner k.
    pub fn macs(&self, k: usize) -> [Vec<crate::zq::Zq>; 3] {
        let session = self.pool.as_ref().and_then(|p| p.run.session.as_ref()).expect("a session");
        session.macs(k).map(<[_]>::to_vec)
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
        ([&steps[..], &[size_of::<Pool>()]].concat(), size_of::<Block>())
    }
}
