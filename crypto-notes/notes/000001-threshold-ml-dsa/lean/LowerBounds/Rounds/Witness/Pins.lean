import LowerBounds.Rounds.Proof.OneOracleTools
import LowerBounds.Rounds.Statement.OwnCalls
/-! # What the forgers on one oracle cannot win

An attack is worth less if its win is made easier. These controls fix the rules of the win: the coalition's view holds no
honest state, a result of the wrong length loses, the set-up held no session on the target message, and the response comes
from a session. -/
noncomputable section
namespace LowerBounds.Rounds.Witness
open Classical Function Finset LowerBounds.Oracle Fips204
variable {n ℓ nb : ℕ} {Ω St Msg Cl : Type} [Inhabited St] (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound) (c₀ : Chal)
  (T : Move (Pk × (Fin n → St)) Cl) (D : ℕ) (F : Finset (Fin n))

theorem pr_none {α : Type} [Fintype α] {E : α → Prop} (h : ∀ x, ¬E x) : pr E = 0 :=
  le_antisymm ((pr_mono (F := fun _ => False) h).trans (by simp [pr])) (pr_nonneg _)

/-- Two set-ups that differ only in the states of honest hosts give one view. -/
theorem view_hides (s s' : Pk × (Fin n → St)) (hk : s.1 = s'.1) (h : ∀ j, j = S.coord ∨ j ∈ F → s.2 j = s'.2 j) :
    S.view F s = S.view F s' := by
  refine Prod.ext hk (funext fun j => ?_)
  simp only [Signer.view]
  split_ifs with hj
  · rfl
  · exact h j (by unfold Signer.outside at hj; tauto)

variable [Fintype Ω] [Fintype Cl]

/-- A move that returns no bytes never wins, whatever the search finds. -/
theorem empty_move_fails (h : ∀ v x, T.conv v x = []) (m m' : ℕ) : S.success X₀ b c₀ T D F m m' = 0 := by
  refine pr_none ?_
  rintro ⟨Ms, π, ω, O⟩ ⟨i, u, y, σ, -, -, -, -, ha⟩
  obtain ⟨-, h2, -⟩ := (verifyMu_iff ml65 _ b _ _ _).1 ((verify_iff ml65 _ b _ _ _ _).1 ha).2
  rw [h, List.append_nil, y.2] at h2
  exact absurd h2 (by decide)

/-- If the set-up held a session on each message, neither forger wins. -/
theorem held_fails (h : ∀ ω O M, M ∈ ((S.setup ω).run O).2) (m m' t : ℕ) :
    S.success X₀ b c₀ T D F m m' = 0 ∧ S.guess X₀ b D t = 0 :=
  ⟨pr_none fun ⟨_, _, ω, O⟩ ⟨_, _, _, _, _, _, _, hn, _⟩ => hn (h ω O _),
    pr_none fun ⟨_, _, ω, O⟩ ⟨_, _, _, hn, _⟩ => hn (h ω O _)⟩

/-- If the coordinator never puts out a signature, the birthday forger does not win. -/
theorem silent_fails (h : ∀ s, S.out s = none) (m m' : ℕ) : S.success X₀ b c₀ T D F m m' = 0 := by
  refine pr_none ?_
  rintro ⟨Ms, π, ω, O⟩ ⟨i, u, y, σ, -, hs, -⟩
  rw [Signer.session, Tree.run_map, h] at hs
  exact absurd hs (by simp)

end LowerBounds.Rounds.Witness
