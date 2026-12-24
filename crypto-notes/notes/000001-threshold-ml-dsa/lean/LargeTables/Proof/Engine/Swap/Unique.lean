import LargeTables.Proof.Engine.Swap.Early

/-! Equal new points give one base change. -/
noncomputable section
namespace LargeTables.Engine.Swap
open Finset Function Classical Common SeedEngine Setting Program
variable {G : Setting} {C C' : Finset G.H} {Pr : G.Program} {y y' : G.H → G.Pts} {e : G.H → Givens G} {δ : G.H → G.Priv} {h : G.Vals} {v : Option G.Seen}

theorem base_unique (d : Data C C' Pr e δ h v) (same : ∀ l ∉ C, y l = y' l ∨ ∀ ρ x, Ready Pr Pr.depth ρ x →
    after Pr y e (base C C' Pr y e δ h v) l ρ x = after Pr y' e (base C C' Pr y' e δ h v) l ρ x) :
    base C C' Pr y e δ h v = base C C' Pr y' e δ h v := by
  have g := d.good
  set E := early C C' Pr y e δ h with hE
  set E' := early C C' Pr y' e δ h with hE'
  have fix : next C C' Pr y e δ h E = E := early_fix d
  have fix' : next C C' Pr y' e δ h E' = E' := early_fix d
  have same' (l) (hl : l ∉ C) : y l = y' l ∨ ∀ ρ x, Ready Pr Pr.depth ρ x →
      y l ρ x + Pr.moved (E l) (e l) ρ x = y' l ρ x + Pr.moved (E' l) (e l) ρ x :=
    (same l hl).imp id fun a ρ x hx => by simpa only [after, Pi.add_apply, moved_base _ (ready_ne hx)] using a ρ x hx
  have near {r} (le : r ≤ Pr.depth) (a : Agr Pr e r E E') : Near C Pr r y y' := fun j hj ρ x hx => by
    rcases same' j hj with c | c
    · rw [c]
    · have := c ρ x (hx.mono le)
      rwa [a j ρ x hx, add_left_inj] at this
  have sd {r} (a : Agr Pr e r E E') (n : Near C Pr r y y') (ρ) (l : G.Lift ρ) (le : Pr.liftRound l ≤ r + 1) :
      seed C' Pr y e h E ρ l = seed C' Pr y' e h E' ρ l := by
    by_cases z : Pr.liftRound l = 0
    · simp only [seed, z, if_true]
    have m (j) : Pr.moved (E j) (e j) ρ (.seed l) = seed C' Pr y e h E ρ l j := (congrArg (fun B => (B j).1 ρ (.seed l)) fix).symm
    have m' (j) : Pr.moved (E' j) (e j) ρ (.seed l) = seed C' Pr y' e h E' ρ l j := (congrArg (fun B => (B j).1 ρ (.seed l)) fix').symm
    simp only [seed, z, if_false, ← parity_eq (h := h) g d.sub a n le] at m m' ⊢
    refine congrArg _ (roots_unique d.ok g d.card z (epsilon_spec (roots_exist d z _)) (epsilon_spec (roots_exist d z _)) fun j hj => ?_)
    refine (same' j fun c => hj (d.sub c)).imp (fun c => by rw [c]) fun c => ?_
    rw [← m, ← m']; exact c ρ _ ⟨z, g.liftRound_le l⟩
  have agr (r) (le : r ≤ Pr.depth) : Agr Pr e r E E' := by
    induction r with
    | zero => exact agr_zero g _ _
    | succ r ih =>
      have a := ih (by omega); have n := near (by omega) a
      have := agr_next (δ := δ) (h := h) g d.sub a n (sd a n)
      rwa [fix, fix'] at this
  have a := agr _ le_rfl; have n := near le_rfl a
  have := next_eq (δ := δ) (h := h) g d.sub a n fun ρ l => sd a n ρ l ((g.liftRound_le l).trans (Nat.le_succ _))
  rw [fix, fix'] at this
  funext j
  simp only [base, ← hE, ← hE', this]
end LargeTables.Engine.Swap
