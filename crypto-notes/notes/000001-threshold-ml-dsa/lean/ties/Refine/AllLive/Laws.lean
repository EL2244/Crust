import Rust.AllLiveExt.Funs
/-! # Laws on outside calls, for the crate's own bodies -/
namespace AllLive.Tie.Laws
open Aeneas Aeneas.Std

/-- The constant of ext.rs is the one that `Computes.kem_len` names. -/
theorem kemLen : all_live_ext.ext.KEM.val = 1568 := by unfold all_live_ext.ext.KEM; rfl
end AllLive.Tie.Laws
