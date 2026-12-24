import Aggregate.Half.Statement
import Common.Hops.Proof.Eval
import Common.Ladder.Proof.Law
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Fips204.Proof.Derived.Values
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut

/-! # ExpandA reads its second function alone -/

namespace Aggregate.Half
open Fips204 Common

theorem expand_eq {X b rho A} (hA : A ∈ expandA ml65 X b rho) (k : Fin 6) (m : Fin 5) (i : Fin 256) :
    expandAt X rho k m i = A[k][m][i] := by
  have ex : ∃ b, (expandA ml65 X b rho).isSome := ⟨b, by rw [Option.mem_def.1 hA]; rfl⟩
  let n : Bound := ⟨max b.ball ex.choose.ball, max b.bounded ex.choose.bounded, max b.ntt ex.choose.ntt,
    max b.tries ex.choose.tries⟩
  rw [expandAt, dif_pos ex, Option.some.inj ((expandA_keeps _ _ n ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _,
    le_max_right _ _⟩ _ (Option.some_get _).symm).symm.trans (expandA_keeps _ _ n ⟨le_max_left _ _, le_max_left _ _,
      le_max_left _ _, le_max_left _ _⟩ _ hA))]
theorem expandAt_G (X : Xof) : expandAt X = expandAt ⟨fun _ _ => 0, X.G⟩ := by
  funext rho k m i
  by_cases h : ∃ b, (expandA ml65 X b rho).isSome
  · obtain ⟨b, A, hA⟩ := h.imp fun _ => Option.isSome_iff_exists.1
    rw [expand_eq hA, expand_eq ((Derived.expand_G X rho).symm.trans hA)]
  · rw [expandAt, dif_neg h, expandAt, dif_neg fun ⟨b, e⟩ => h ⟨b, by rwa [Derived.expand_G X rho]⟩]

end Aggregate.Half
