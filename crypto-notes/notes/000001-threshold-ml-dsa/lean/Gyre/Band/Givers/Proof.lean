import Gyre.Band.Givers.Statement
import Gyre.Band.Reshare.Proof.Core
import Gyre.Records.Proof.GiversTop
/-! # Wide masks with resharing, honest givers agree: the steps -/
namespace Gyre.Band.Givers
open Common Finset
open Gyre.Band.Engine (band good opens)

theorem realizes_of (hC : Gyre.Reshare.Carries) : Realizes := fun p H E 𝒜 NG N qG a hb =>
  ((Gyre.Reshare.Givers.toMiddle hC good 𝒜 NG N).trans (add_le_add_right (Gyre.Reshare.luckBound p band H E 𝒜 qG a hb) _)).trans_eq
    (by simp only [Reshare.middle_band H E _ N good opens])
theorem unforgeable_of (h : Realizes) : Unforgeable := fun p H E 𝒜 NG N qG a L hb hL => by
  refine (h p H E 𝒜 NG N qG a hb).trans (add_le_add_left ?_ _)
  refine (sum_le_sum fun g _ => (Band.unforgeable H E N L _ (Reshare.starts H E g N 𝒜) hL).1).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
theorem onLinks_of (h : Records.Givers.Hides band) (e : Unforgeable) : OnLinks := fun p π _ enc H E 𝒜 NG N Q a L ok hL => by
  have h₁ := Records.Givers.toIdeal (H := H) (E := E) (NG := NG) (N := N) h ok
  have h₂ := e p H E _ NG N _ a L (h p π enc H E 𝒜 NG N Q a ok).2 hL
  dsimp only at *; rw [Records.luck_eq] at h₂; rw [Records.oracleTerms]; linarith
end Gyre.Band.Givers
