import Ogive.Proof.Three.CoreBlocksEasy
/-! # The last game and the core: Commit -/
noncomputable section
namespace Ogive.Three.Proof.CoreTie
open Classical Common Common.Hop Three.Front
open Function hiding eval
open Finset hiding image
variable {Γ : Setting} {α : Type}

theorem quiet_known {S : Seats Γ} {c : Fin 3} (h : ¬ Hidden S c) (pid) (x : Use Γ) : Streams Quiet pid S c x :=
  ⟨trivial, fun _ => by cases x <;> first | exact not_not.1 h | trivial⟩
section
variable (g : Table Γ) (A : Mat) (w : Written Γ) (S : Seats Γ) (pid toss : Hash) (j : ℕ) (c : Fin 3)
/-- What a Commit learns of the draws of a group. -/
def drawnAt : Option Γ.ρ.Value := if Hidden S c then (if g (.fail A (pid, S.group c, toss, j)) = true then none else some 0)
  else eval (view g w) (drawn A pid S toss j c).run
theorem lsem_drawnOf (T : Lazy Γ) : lsem g A (drawnOf (direct 3) A S pid toss j c) w T = .pure ((drawnAt g A w S pid toss j c, w), T) := by
  unfold drawnOf drawnAt
  by_cases h : Hidden S c
  · rw [if_pos ⟨rfl, h⟩, if_pos h, lsem_map, lsem_cell, lz_off g T (p := cell (.fail A (pid, S.group c, toss, j))) (only_call id), PMF.pure_map, PMF.pure_map]; rfl
  · rw [if_neg fun k => h k.2, if_neg h, lsem_run _ _ _ _ (only_drawn (quiet_known h _ _) (quiet_known h _ _))]
theorem rsem_fails (x : Pair) (σ : CoreState Γ) : rsem g A x (if Hidden S c then Front.cell (.fail A pid (S.group c) toss j)
    else Option.isNone <$> Front.run w (drawn A pid S toss j c).run) σ = .pure ((drawnAt g A w S pid toss j c).isNone, σ) := by
  unfold drawnAt
  by_cases h : Hidden S c
  · rw [if_pos h, if_pos h]
    refine (rsem_cell g A x σ (.fail A pid (S.group c) toss j)).trans ?_
    show PMF.pure ((g (.fail A (pid, S.group c, toss, j)) : Bool), σ) = _
    cases (g (.fail A (pid, S.group c, toss, j)) : Bool) <;> rfl
  · rw [if_neg h, if_neg h, rsem_map, rsem_run _ _ _ _ _ (noDraw_drawn A pid S toss j c), PMF.pure_map]
end
theorem tie_commit (i : Γ.Party) (pid b K) : Tie (.commit i pid b K) := by
  intro g a x β e w T σ _ rel al
  obtain ⟨_, -, -, -, small, -⟩ : Pre β e (.commit i pid b K) := al.1 (by decide)
  simp only [step, Front.answer]
  cases hP : β.seat i pid with
  | none => exact Le.pure (.inr ⟨rfl, rel⟩)
  | some P =>
    simp only [Option.elim, commit, Front.commit, show (direct 3).strings = true from rfl, if_true]
    rw [lsem_bind, rsem_bind, lsem_sample, rsem_sample, PMF.bind_map, PMF.bind_map]
    refine Le.both _ fun y _ => ?_
    simp only [Function.comp]
    cases padsOf K y.2 with
    | none => exact Le.pure (.inr ⟨rfl, rel.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩)
    | some pad =>
      let v (t : Fin 64) (c : Fin 3) : Option Γ.ρ.Value := if t.val < K ∧ c ≠ P.p + 1 then drawnAt g a.2 w P.S pid P.toss (b + t) c else some 0
      refine le_then (a := v) (a' := fun t c => (v t c).isNone)
        (lsem_each_pure g a.2 w T fun t => lsem_each_pure g a.2 w T fun c => ?_) (rsem_each_pure g a.2 x σ fun t => rsem_each_pure g a.2 x σ fun c => ?_) ?_
      · simp only [v]; split_ifs
        exacts [lsem_drawnOf .., rfl]
      · simp only [v]
        by_cases h : t.val < K ∧ c ≠ P.p + 1
        · rw [if_pos h, if_pos h]; exact rsem_fails ..
        · rw [if_neg h, if_neg h]; rfl
      · simp only [Option.isNone_iff_eq_none]
        rw [lsem_pure, rsem_pure]
        split_ifs with h
        · exact Le.pure (.inr ⟨rfl, rel.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩)
        · refine Le.pure (.inr ⟨rfl, rel.1, rel.2, rel.3, fun z n => ?_, rel.5, rel.6, fun i' pid' b' K' y' P' hs hP' t ht c hc hh => ?_, rel.8, rel.9, rel.10⟩)
          · have := rel.4 z n; cases z <;> exact this
          · by_cases k : (i', pid', b') = (i, pid, b)
            · cases k
              cases (update_self ..).symm.trans hs
              cases hP.symm.trans hP'
              have n : v ⟨t, by omega⟩ c ≠ none := fun k => h ⟨_, _, k⟩
              simp only [v, drawnAt, if_pos (And.intro ht hc), if_neg hh] at n
              exact Option.isSome_iff_ne_none.2 n
            · exact rel.7 i' pid' b' K' y' P' ((update_of_ne k ..).symm.trans hs) hP' t ht c hc hh
end Ogive.Three.Proof.CoreTie
