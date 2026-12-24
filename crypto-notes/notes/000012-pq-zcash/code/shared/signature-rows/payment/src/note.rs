//! The note and its commitment.
use base::*;
#[derive(Clone, Copy, Debug, Default, PartialEq)] pub struct Note { pub a: u64, pub v: u64, pub rcm: Dg, pub pk: Dg, /** zero or the spender's policy root (check out.sp); for the privacy proof, wallets use zero */ pub sp: Dg }
impl Note { pub fn cm(&self) -> Dg { hk("cm", &[&[1, self.a, self.v][..], &self.rcm, &self.pk, &self.sp].concat()) } }
