import Ml87.Glaze.SetCounts.Statement.Slots
-- A copy of a part of `Glaze.SetCounts.Statement.Counts` at the constants of ML-DSA-87.
/-! # Glaze with a count for each signer set: the numbers `N_t`

Cut to the numbers `N_t` of proofs/glaze-set-counts.md. -/
noncomputable section
namespace SetCounts
open Finset
variable {n : ℕ} {W R : Type} [AddCommGroup W] [Fintype R] (F : Frame n W)

namespace Frame
abbrev Signers := {S : Finset (Fin F.N) // #S = F.T}
/-- `m`, the count `t` of honest members of a set, and the sizes that the claims ask for. -/
def m : ℕ := F.N - F.T + 1
def honest (S : F.Signers) : ℕ := #(S.1 ∩ F.H)
def Sized : Prop := #F.H = F.m ∧ 1 ≤ F.T ∧ F.T ≤ F.N
end Frame

/-- **The numbers `N_t`.** Each set of `T` has 1 to `m` honest members, and `N_t` sets have `t`. -/
def Sets : Prop := ∀ (n : ℕ) (W : Type) [AddCommGroup W] (F : Frame n W), F.Sized → (∀ S, F.honest S ∈ Icc 1 F.m) ∧ ∀ t, #{S | F.honest S = t} = F.sets t
end SetCounts
