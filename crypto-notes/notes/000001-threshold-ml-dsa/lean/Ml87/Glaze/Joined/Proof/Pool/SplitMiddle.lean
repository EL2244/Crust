import Ml87.Glaze.Joined.Proof.Tools
import Ml87.Glaze.Common.Ladder.Proof.Merge
import Ml87.Glaze.Joined.Proof.Pool.SplitLaw
-- A copy of `Glaze.Joined.Proof.Pool.SplitMiddle` at the constants of ML-DSA-87.
/-! # The middle cell -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid.Apart
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Glaze.Game.Hybrid.Apart
open Finset hiding image
variable {Γ : Setting}

/-- What the middle cell keeps: the links before the deal, and the shares that were read after it. -/
abbrev Hid (Γ : Setting) := List (Seen Γ) ⊕ Lot Γ × (Fin 4 → Option (Party Γ.ρ → Score))
def middle (o : (Sid × ℕ) × Act Γ) (y : Hid Γ) : PMF (Four × Hid Γ) := match o.2, y with
  | .link H i lam, .inl h => ((posterior h).map fun m => linking lam (padded H m i)).map fun c => (c, .inl ((H, i, lam, c) :: h))
  | .deal d last _ lam, .inl h => .pure (0, if last ∈ d.crew ∧ ∀ x ∈ h.map (·.2.2.1), x = lam then .inr (d, fun _ => none) else y)
  | .share i q, .inr e => if i ∈ e.1.crew then
      ((e.2 q).elim (e.1.sharing q) .pure).map fun r => (fun _ => r i, .inr (e.1, update e.2 q (some r))) else .pure (0, y)
  | _, _ => .pure (0, y)
/-- The cell with all pads, given the middle cell. -/
def filling (split : Bool) : Hid Γ → PMF (Mem Γ × Pads Γ)
  | .inl h => (posterior h).map ({ lams := h.map (·.2.2.1) }, ·)
  | .inr e => (each 4 fun q => if split then e.1.sharing q else (e.2 q).elim (e.1.sharing q) .pure).map fun r =>
      (⟨[], some (e.1, e.1.built r), if split then e.2 else fun _ => none⟩, 0)
theorem refines_middle (split : Bool) : Refines (filling (Γ := Γ) split) (whole split) middle := by
  have still {o y} (h : middle o y = .pure (0, y)) (h' : ∀ x ∈ (filling split y).support, whole split o x = .pure (0, x)) :
      (filling (Γ := Γ) split y).bind (whole split o) = (middle o y).bind fun a => (filling split a.2).map (a.1, ·) := by
    rw [h, PMF.pure_bind]; exact bind_congr_support _ h'
  rintro ⟨ℓ, ⟨a, b⟩ | ⟨H, i, lam⟩ | ⟨d, last, named, lam⟩ | ⟨i, q⟩⟩ (h | e)
  · exact still rfl fun _ _ => rfl
  · exact still rfl fun _ _ => rfl
  · simp only [filling, middle, whole, PMF.bind_map, comp_def, if_true, PMF.map_comp, posterior, List.map_cons]
    conv_lhs => rw [← Ladder.map_bind_given (posterior h) fun m => linking lam (padded H m i), PMF.bind_bind]
    refine Eq.trans ?_ (PMF.bind_map (posterior h) (fun m => linking lam (padded H m i)) fun c =>
      (given (posterior h) fun m => linking lam (padded H m i) = c).map fun m => (c, ({ lams := lam :: h.map (·.2.2.1) } : Mem Γ), m))
    exact bind_congr_support _ fun c hc => bind_congr_support _ fun m hm => by rw [Ladder.given_spec _ _ hc hm]; rfl
  · refine still rfl fun x hx => ?_
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
    simp only [whole, reduceCtorEq, if_false]
  · by_cases c : last ∈ d.crew ∧ ∀ x ∈ h.map (·.2.2.1), x = lam
    · have := congrArg (PMF.map fun w => ((0 : Four), (⟨[], some (d, w), fun _ => none⟩ : Mem Γ), (0 : Pads Γ)))
        (parts_law c.1 named fun x hx => c.2 _ (List.mem_map_of_mem hx))
      simp only [PMF.map_bind, PMF.map_comp, comp_def] at this
      simp only [filling, middle, whole, PMF.bind_map, comp_def, if_pos c, true_and, this, PMF.pure_bind, PMF.map_comp, Option.elim, ite_self]
    · refine still (by simp only [middle, if_neg c]) fun x hx => ?_
      obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
      exact if_neg fun z => c z.2
  · refine still rfl fun x hx => ?_
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
    simp only [whole, reduceCtorEq, false_and, if_false]
  · refine still rfl fun x hx => ?_
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
    rfl
  · by_cases c : i ∈ e.1.crew
    · cases split <;> simp only [filling, middle, whole, if_pos c, PMF.bind_map, comp_def, PMF.map_comp, Option.elim_some, if_true, if_false,
        Bool.false_eq_true]
      · have fix (r) : (fun q' => (update e.2 q (some r) q').elim (e.1.sharing q') PMF.pure) =
            update (fun q' => (e.2 q').elim (e.1.sharing q') PMF.pure) q (pure r) := by
          funext q'
          by_cases z : q' = q
          · subst z; simp only [update_self]; rfl
          · simp only [update_of_ne z]
        rw [Ladder.each_resample _ q, PMF.bind_bind]
        simp only [fix, Ladder.each_update_pure, PMF.bind_map, PMF.map_comp, comp_def, Lot.built, if_pos c, update_self]
        rfl
      · exact PMF.bind_comm ..
    · refine still (if_neg c) fun x hx => ?_
      obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
      exact if_neg c
/-- **Both settings of a cell give the distribution of the middle cell.** -/
theorem drawn_same {Q α : Type} {R : Q → Type} (split : Bool) (p : Prog (((Sid × ℕ) × Act Γ) ⊕ Q) (Two (fun _ => Four) R) α) :
    (Prod.fst <$> p.serve (Cells.onCells Prod.fst (drawn split)) fun _ => ({}, fun _ => none)).Same
      (Prod.fst <$> p.serve (Cells.onCells Prod.fst middle) fun _ => .inl []) := by
  refine (refines_drawn split).meet (refines_middle split) ?_ p
  simp only [Shares.complete, PMF.map_comp, filling, posterior]; rfl
end Glaze.Game.Joined.Hybrid.Apart
