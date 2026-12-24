//! The prover's commitment and sample of an oracle of group 1, the oracles O2 and O3.
//! It follows `Sample(o)` of specs/aggregate-inner-proof.md, section 4, with the columns of section 9.
//! The prover commits the oracle, draws a point on its rows, bits and columns, and sends the value there.
use crate::boolean::commit::*;
use crate::boolean::field::E;
use crate::boolean::linear_check::eval_table;
use crate::boolean::opening;
use crate::boolean::setup::*;
use crate::boolean::transcript::*;

use crate::boolean::commit::Salted;
use crate::boolean::opening::ParamsProve;
/// The prover's commitments of the oracles of group 1, as methods on the trusted `Setup`.
pub trait SecondGroupProve {
    /// Commits oracle `o` of group `k`, writes its commitment, and sends its sample value.
    ///
    /// Returns the committed oracle, the sample claim, and the first column and entries of the claim's table.
    fn commit_oracle(
        &self,
        k: usize,
        o: usize,
        cols: &[&[u64]],
        tr: &mut Prover,
    ) -> (ProverOracle, opening::Claim, (usize, Vec<E>));
}
impl SecondGroupProve for Setup {
    fn commit_oracle(
        &self,
        k: usize,
        o: usize,
        cols: &[&[u64]],
        tr: &mut Prover,
    ) -> (ProverOracle, opening::Claim, (usize, Vec<E>)) {
        let g = &self.params.groups[k];
        // Refuse a kappa for which the half table of 64 << (kappa - 1) values cannot be formed.
        assert!(
            (1..=crate::boolean::setup::KAPPA_MAX).contains(&g.kappa),
            "commit_oracle: group {k}'s kappa must be from 1 to {}",
            crate::boolean::setup::KAPPA_MAX
        );
        let h = 1usize << (g.kappa - 1);
        let salt = tr.salt();
        let or = commit(cols, Salted(g.shape(o), salt, None));
        tr.write_com(&self.params.commitment(&or, g.queries));
        let pt = tr.challenges(g.log_msg + 6 + g.kappa - 1);
        let part = crate::boolean::partial::contract(cols, &[&pt[..g.log_msg]]).pop().unwrap();
        let mut t = vec![E::ZERO; 64 * h];
        for (x, c) in g.oracles[o].iter().enumerate() {
            // Column numbers reduce modulo h, so each column lands in this oracle's half of the table.
            let c = c % h;
            t[64 * c..64 * c + 64].copy_from_slice(&part[64 * x..64 * x + 64]);
        }
        let value = eval_table(&t, &pt[g.log_msg..g.log_msg + 6], &pt[g.log_msg + 6..]);
        tr.write(value);
        (or, self.oracle_point(k, o, value, &pt), (o * h, t))
    }
}
