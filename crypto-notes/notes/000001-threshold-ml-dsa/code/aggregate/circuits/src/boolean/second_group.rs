//! Group 1 of the opening of the inner proof, which holds oracles O2 and O3, and the claims of their samples.
//! Oracle 0 is O2 and oracle 1 is O3, and the column ids of oracle `o` have top bit `o`.
//! The sample of an oracle is a claim of the group whose top column coordinate is that oracle's number.
//! See specs/aggregate-inner-proof.md, sections 4 and 9.
use crate::boolean::field::E;
use crate::boolean::opening;
use crate::boolean::rounds::Prepared;
use crate::boolean::setup::*;
impl Setup {
    /// Builds a setup through `with_schedule` with `side` as group 1.
    ///
    /// Panics unless `side` has one or two oracles and each column id of oracle `o` has top bit `o`.
    pub fn with_second_group(prep: Prepared, n: usize, cfg: Config, side: opening::Group) -> Self {
        let h = 1usize << (side.kappa - 1);
        assert!(
            (side.oracles.len() == 2 || side.oracles.len() == 1)
                && side.oracles.iter().enumerate().all(|(o, ids)| ids.iter().all(|x| x / h == o))
        );
        Self::with_schedule(prep, n, cfg, vec![side])
    }
    /// Returns the claim of the sample of oracle `o` on group `k`, with value `value`.
    ///
    /// The point `pt` lists the row coordinates, then six bit coordinates, then the column coordinates but
    /// the top one. The top column coordinate is 0 for oracle 0 and 1 for any other oracle.
    pub fn oracle_point(&self, k: usize, o: usize, value: E, pt: &[E]) -> opening::Claim {
        let m = self.params.groups[k].log_msg;
        opening::Claim {
            p_row: pt[..m].to_vec(),
            w_bit: opening::Weights::Eq(pt[m..m + 6].to_vec()),
            w_col: opening::Weights::Eq(
                [&pt[m + 6..], &[if o == 0 { E::ZERO } else { E::ONE }][..]].concat(),
            ),
            value,
        }
    }
}
