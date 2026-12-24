import Flurry.Proof.PathsBase
import Flurry.Proof.Base.BaseOra
import Common.OracleGames.Proof.Count
import Common.MLDSA
import Common.Oracle
import Common.Prog
import Common.Laws
/-! # Shared lemmas: what holds at every leaf of a program -/
noncomputable section
namespace Flurry.Paths
open Classical Finset Function
open Common hiding map_bind bind_assoc
open scoped ENNReal
variable {Q α : Type} {R : Q → Type}

theorem leaves_pure {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
theorem leaves_mono {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  simpa using leaves_bind (f := fun a => pure a) h fun a ha => leaves_pure (i a ha)
end Flurry.Paths
