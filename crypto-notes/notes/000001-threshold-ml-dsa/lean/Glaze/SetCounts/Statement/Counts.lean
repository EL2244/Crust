import Glaze.SetCounts.Statement.Slots
/-! # Glaze with a count for each signer set: two counts

Lemma 2 of proofs/glaze-set-counts.md and the numbers `N_t`. The claims read `T`, `N`, `H*` and `p(t)` of a frame, and nothing else of it. A unit charge is any positive semidefinite matrix. -/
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
variable (set : R → F.Signers) (X : R → Square n)
/-- The precisions of all releases `r`, each with its set and its unit charge. -/
def leaked : Square n := ∑ r, F.weight (F.honest (set r)) • X r
/-- Each honest party keeps its charges under `Π` in all. The charges in each one set stay under `Π'`. -/
def ByParty (A : Square n) : Prop := ∀ i ∈ F.H, (A - ∑ r with i ∈ (set r).1, X r).PosSemidef
def BySet (A' : Square n) : Prop := ∀ S, (A' - ∑ r with set r = S, X r).PosSemidef
end Frame

/-- For all frames of these sizes and all finite families of releases. -/
def Released (P : ∀ {n : ℕ} {W R : Type} [AddCommGroup W] [Fintype R] (F : Frame n W), (R → F.Signers) → (R → Square n) → Prop) : Prop :=
  ∀ (n : ℕ) (W R : Type) [AddCommGroup W] [Fintype R] (F : Frame n W) set X, F.Sized → (∀ r, (X r).PosSemidef) → P (R := R) F set X
/-- **The numbers `N_t`.** Each set of `T` has 1 to `m` honest members, and `N_t` sets have `t`. -/
def Sets : Prop := ∀ (n : ℕ) (W : Type) [AddCommGroup W] (F : Frame n W), F.Sized → (∀ S, F.honest S ∈ Icc 1 F.m) ∧ ∀ t, #{S | F.honest S = t} = F.sets t
/-- **Lemma 2**, for each `ν ≥ 0`, then with no total count, and then with no count for sets. -/
def Counts : Prop := Released fun F set X => ∀ A A',
  (∀ ν : ℝ, 0 ≤ ν → F.ByParty set X A → F.BySet set X A' → ((ν * F.m) • A + (∑ t ∈ Icc 1 F.m, F.sets t * (F.weight t - ν * t)⁺) • A' - F.leaked set X).PosSemidef) ∧
  (F.BySet set X A' → ((∑ t ∈ Icc 1 F.m, F.sets t * F.weight t) • A' - F.leaked set X).PosSemidef) ∧
  ∀ υ : ℝ, (∀ t ∈ Icc 1 F.m, |1 / t - F.p t| ≤ υ) → F.ByParty set X A → ((υ ^ 2 * F.m) • A - F.leaked set X).PosSemidef

end SetCounts
