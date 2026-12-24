//! The program of resharing at the old signers: the masks M = (m, m', m'') of a loading, which are dealt to the new
//! signers, the rows that check the loading, and the conversion rows on s1(m).
use crate::Abort;
use crate::convert;
use crate::keygen::program::open_dealing_sums;
use crate::load::{self, Loading};
use crate::mac::{Placed, Rows, link_keys};
use crate::placement::{CONVERSION, Placement, RESHARED_KEY, SEED};
use crate::program::{Program, Wires};
use crate::toss::Coin;

/// Resharing's program.
pub struct ReshareProgram {
    round: usize,
    pub sets: Vec<Placed>,
    pub loading: Loading,
    sum_masks: Wires,
}

impl ReshareProgram {
    pub fn new(program: &mut Program, placement: &Placement) -> Self {
        let (sum_masks, mt) = (placement.sum_masks(program), placement.mac_masks(program));
        let sets = placement.rows();
        let loading = Loading::new(RESHARED_KEY, sets.len() - 1, mt);
        Self { round: 0, sets, loading, sum_masks }
    }

    /// The masks that the old signers deal: M = (m, m', m'').
    pub fn dealt(&self, program: &mut Program) -> Wires {
        self.loading.masks(program, &self.sets)
    }

    /// Puts the next round of openings into the program, and says whether there was one. The first opens the
    /// six sums of the dealing's test before all else.
    pub fn stage(&mut self, program: &mut Program, toss: &Coin) -> Result<bool, Abort> {
        self.round += 1;
        match self.round {
            1 => {
                let dealt = self.dealt(program);
                open_dealing_sums(program, toss, dealt, self.sum_masks)?;
                link_keys(program, &mut self.sets);
                convert::carry(program, &mut self.sets[CONVERSION], dealt);
                self.loading.first(program, &mut self.sets);
            }
            2 => {
                self.loading.second(program, &mut self.sets);
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    /// What an old signer keeps after the final check.
    pub fn keep(self, program: &Program) -> Kept {
        let loaded = self.loading.keep(program, &self.sets);
        Kept { conversion: self.sets[CONVERSION].keep(program), seed: self.sets[SEED].keep(program), loaded }
    }
}

/// Resharing after the final check, at an old signer.
pub struct Kept {
    pub conversion: Rows,
    pub seed: Rows,
    pub loaded: load::Kept,
}

#[cfg(test)]
mod tests;
