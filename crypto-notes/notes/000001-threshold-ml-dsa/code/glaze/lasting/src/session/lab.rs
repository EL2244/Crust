//! A cheating party for tests. It adds no step to an honest call.
use super::*;

impl Session {
    /// After Upload, moves the fresh value at this place toward all partners, as a prover that committed to another
    /// value. It gives the row and what its differences gain.
    pub fn moved(&mut self, place: usize, by: Zq) -> (usize, Columns) {
        let mut values = vec![Zq::ZERO; WIDTH];
        values[place % WIDTH] = by;
        let (row, gain) = (place / WIDTH, code::encode(&values).row(0));
        for fresh in self.fresh.iter_mut() {
            for c in 0..COLUMNS {
                fresh.values.data[c * fresh.values.rows + row] += gain[c];
            }
        }
        if place >= MASKS {
            for other in self.others() {
                let at = self.plan.pads() * other + 1 + place - MASKS;
                self.pads[at] += by;
            }
        }
        (row, gain)
    }

    /// Whether values, tags and keys are left on a cover of this group.
    pub fn covers_left(&self, group: usize) -> [bool; 3] {
        let left = |t: &Table| (0..2).any(|e| t.row(self.plan.cover(group, e)).iter().any(|x| x.any() != 0));
        let (fresh, keys) = (&self.fresh, &self.keys);
        [
            fresh.iter().any(|f| left(&f.values)),
            fresh.iter().any(|f| left(&f.tags)),
            keys.iter().any(|k| left(&k.keys)),
        ]
    }

    /// Project on a chosen matrix.
    pub fn project_under(&mut self, matrix: Matrix) -> Result<Data, Abort> {
        self.project_on(matrix)
    }

    /// The masks y, before Project.
    pub fn masks_of_z(&mut self) -> &mut [I192] {
        &mut self.y
    }

    /// The coefficients of <a, lambda x>, the rest of ct, masks, pads, fresh values, tags and keys, and then the phase.
    pub fn inner(&self) -> (Vec<&[Zq]>, &[i64]) {
        let fresh = self.fresh.iter().flat_map(|x| [&x.values.data, &x.tags.data]);
        let own = [&self.keyed, &self.rest, &self.masks, &self.pads].into_iter().chain(fresh);
        (own.chain(self.keys.iter().map(|x| &x.keys.data)).map(|x| &x[..]).collect(), &self.phase)
    }
}
