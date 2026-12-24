import Glaze.Game.Statement.Complete
/-! # The proof of work with its stop after 2^20 tries -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
variable {Γ : Setting} (g : (z : Ora₃ Γ) → z.Ans) (t : Start Γ) (q : Quotients) (v : Values)

theorem work_step (k n : ℕ) : fixed g (work t q v (k + 1) n) =
    if (g (.finish t q v n)).1 = 0 then PMF.pure (n, (g (.finish t q v n)).2) else fixed g (work t q v k (n + 1)) := by
  rw [work]
  change fixed g (if (g (.finish t q v n)).1 = 0 then pure (n, (g (.finish t q v n)).2) else work t q v k (n + 1)) = _
  split_ifs <;> rfl

/-- If one of the first k nonces from the start does the work, each bound from k on gives the least such nonce and its positions. -/
theorem work_least : ∀ (k j n : ℕ) (h : ∃ i, i < k ∧ (g (.finish t q v (n + i))).1 = 0), k ≤ j →
    fixed g (work t q v j n) = PMF.pure (n + Nat.find h, (g (.finish t q v (n + Nat.find h))).2)
  | 0, _, _, h, _ => by obtain ⟨_, h, -⟩ := h; omega
  | k + 1, 0, _, _, hj => by omega
  | k + 1, j + 1, n, h, hj => by
    rw [work_step]
    split_ifs with c
    · have : Nat.find h = 0 := (Nat.find_eq_zero h).2 ⟨by omega, c⟩
      rw [this]; rfl
    · have h' : ∃ i, i < k ∧ (g (.finish t q v (n + 1 + i))).1 = 0 := by
        obtain ⟨i, hi, e⟩ := h
        cases i with
        | zero => exact (c e).elim
        | succ i => exact ⟨i, by omega, by rwa [show n + 1 + i = n + (i + 1) by omega]⟩
      have e : Nat.find h = Nat.find h' + 1 := by
        rw [Nat.find_eq_iff]
        refine ⟨⟨by have := (Nat.find_spec h').1; omega, by
          have := (Nat.find_spec h').2; rwa [show n + 1 + Nat.find h' = n + (Nat.find h' + 1) by omega] at this⟩, fun m hm x => ?_⟩
        cases m with
        | zero => exact c x.2
        | succ m => exact Nat.find_min h' (m := m) (by omega) ⟨by have := (Nat.find_spec h').1; omega, by
            have := x.2; rwa [show n + (m + 1) = n + 1 + m by omega] at this⟩
      rw [work_least k j (n + 1) h' (by omega), e, show n + 1 + Nat.find h' = n + (Nat.find h' + 1) by omega]

/-- On each table, a prover with a later stop does the same work, unless the first 2^20 nonces from the start all fail. -/
theorem work_later (j n : ℕ) (h : ∃ i, i < 2 ^ 20 ∧ (g (.finish t q v (n + i))).1 = 0) (hj : 2 ^ 20 ≤ j) :
    fixed g (work t q v j n) = fixed g (work t q v (2 ^ 20) n) := by
  rw [work_least g t q v _ j n h hj, work_least g t q v _ _ n h le_rfl]

end Glaze.Game
