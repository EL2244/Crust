//! A cheating party for tests. It adds no step to an honest call.
use super::*;

impl Session {
    /// After Upload, moves the value at this place toward all partners with their keys left as they are, as a prover
    /// that claims another value than its sample holds.
    pub fn claim_moved(&mut self, place: usize, by: Zq) {
        self.held.iter_mut().for_each(|values| values[place] += by);
    }

    /// Upload by a prover that commits to another value at this place, toward all partners, and acts on it.
    pub fn upload_moved(
        loaded: &Loaded,
        pairs: Pairs,
        plan: Plan,
        [sid, digest]: [&Digest; 2],
        draws: Draws,
        (place, by): (usize, Zq),
    ) -> Result<Uploaded, Abort> {
        let mut s = Session::begun(loaded, pairs, plan, sid, &draws)?;
        s.claim_moved(place, by);
        Ok(s.sent(loaded, digest, draws))
    }

    /// Moves one tag toward the k-th partner, in one column or joined.
    pub fn tag_moved(&mut self, k: usize, column: Option<usize>, place: usize) {
        match (column, &mut self.tags[k]) {
            (Some(c), Macs { columns: Some(table), .. }) => table.data[c * table.count + place] += Zq::ONE,
            (_, macs) => macs.joined[place] += Zq::ONE,
        }
    }

    /// The values toward the k-th partner, the joined tags on them, and the joined keys on its places.
    pub fn macs(&self, k: usize) -> [&[Zq]; 3] {
        [&self.held[k], &self.tags[k].joined, self.keys.get(k).map_or(&[], |x| &x.joined)]
    }

    /// The pads toward all members.
    pub fn pads(&self) -> &[Zq] {
        &self.pads
    }

    /// Project on a chosen matrix.
    pub fn project_under(&mut self, matrix: Matrix) -> Result<Data, Abort> {
        self.project_on(matrix)
    }

    /// The masks y, before Project.
    pub fn masks_of_z(&mut self) -> &mut [I192] {
        &mut self.y
    }

    /// The coefficients of <a, lambda x>, the rest of ct, pads, tags and keys by column, and then the phase.
    pub fn inner(&self) -> (Vec<&[Zq]>, &[i64]) {
        let columns = self.tags.iter().chain(self.keys.iter()).flat_map(|x| &x.columns).map(|x| &x.data);
        let own = [&self.keyed, &self.rest, &self.pads].into_iter();
        (own.chain(columns).map(|x| &x[..]).collect(), &self.phase)
    }

    /// The bytes of a place in the lists of tags and keys.
    pub fn place() -> usize {
        size_of::<Macs>()
    }
}
