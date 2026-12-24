import RobustTables.Proof.Run.Cells
import Common.Tools.RingConj

/-! # The run for `u`: the inner game from its steps -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {U : Sets p.Party p.f}

theorem reply_blank (v : Under) : reply (blank v) = reply v := by
  funext a i
  have z (m : ℕ) : cross (0 : Vec m ℤ) 0 = 0 := by
    funext c; simp [cross, Negacyclic.mul, Negacyclic.elt, ringMul]
  simp [reply, blank, product, z]

omit [Fintype X.R.R₁] in
theorem part_idem (k : Option ℕ) (δ : Y.Masks) : part Y k (part Y k δ) = part Y k δ := by
  cases k with
  | none => rfl
  | some n => ext x <;> simp +contextual [part]
omit [Fintype X.R.R₁] in
theorem part_apart (k k' : Option ℕ) (δ : Y.Masks) (h : k ≠ k') : part Y k (part Y k' δ) = 0 := by
  rcases k with _ | n <;> rcases k' with _ | n'
  · exact absurd rfl h
  · rfl
  · ext x <;> simp [part]
  · ext x <;> simp [part]
    rintro rfl e; exact absurd (congrArg some e) h

/-- The game from opened values does not read the values under the masks. -/
theorem bare_same (val val' : Under → Under) {α : Type} (A : Caller Y C α) (φ : α × Pub Y C → ℝ≥0∞) :
    mean (lawWith (bareWorld U val) A ({}, {}, 0, ∅)) (fun r => φ (r.1, r.2.1)) =
      mean (lawWith (bareWorld U val') A ({}, {}, 0, ∅)) fun r => φ (r.1, r.2.1) := by
  have one (val : Under → Under) : mean (lawWith (bareWorld U val) A ({}, {}, 0, ∅)) (fun r => φ (r.1, r.2.1)) =
      mean (lawWith (late (part Y)) ((A.serve front {}).serve (bared U) {}) ()) fun r => φ r.1.1 := by
    have := congrArg (mean · fun r => φ r.1) (cells _ _ _ _ (part Y) (looked val) part_idem part_apart _ ((A.serve front {}).serve (bared U) {}))
    simp only [mean_map] at this
    rw [← this, mean_lawWith_serve, mean_lawWith_serve]
    rfl
  rw [one, one]

theorem inner_of (step : GoodStep Y C U) (fooled : BrokenFooled Y C U) (rare : Rare Y C U) (bared : Bared Y C U) : Inner Y C U := by
  intro fit α A n F calls le
  have good := lawWith_inv (h := world U id) (Inv := fun s => s.1.Clean → Good U id s.1 s.2)
    (fun c s hs r hr clean => ((step fit id).2 c s r hr).2 (hs (((step fit id).2 c s r hr).1 clean)) clean) A (s := ({}, {})) fun _ => (step fit id).1
  calc _ ≤ mean (lawWith (world U id) A ({}, {})) fun r => (if r.2.1.Clean then F r.1 else 0) + ind (¬ r.2.1.Clean ∨ Fooled id r.2.1 r.2.2) := by
        refine mean_mono _ fun r hr => ?_
        by_cases bad : ¬ r.2.1.Clean ∨ Fooled id r.2.1 r.2.2
        · rw [ind_pos bad]
          exact le_add_left (by split_ifs; exacts [le_rfl, le _])
        · have clean : r.2.1.Clean := by_contra fun h => bad (.inl h)
          rw [if_pos clean, if_neg fun h => h.elim (good r hr clean).fair fun b => bad (.inr (fooled fit _ _ (good r hr clean) b))]
          exact le_self_add
    _ ≤ _ := by
        rw [mean_add]
        refine add_le_add ?_ (rare fit id α A n calls)
        rw [bared fit id (fun _ => rfl), bare_same id blank A fun r => if r.2.Clean then F r.1 else 0, ← bared fit blank reply_blank]
        exact mean_mono _ fun r _ => by split_ifs; exacts [le_rfl, zero_le]

end RobustTables.Run
