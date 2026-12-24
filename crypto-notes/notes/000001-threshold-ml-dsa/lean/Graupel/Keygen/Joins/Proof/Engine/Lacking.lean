import Graupel.Keygen.Joins.Proof.Engine.Front
import Graupel.Keygen.Joins.Proof.Engine.Link
/-! # Over ideal channels each store finds the shares of all honest parties in the record -/
noncomputable section
namespace Graupel.Keygen.Whole.Joins
open Classical Finset Function Common _root_.Graupel.Keygen.Joins _root_.Graupel.Keygen.Whole.Order
open Bridge (Good fixed_later fixed_call fixed_honest)
variable (N : ℕ) (C : Finset Party) {D α : Type} (F : After D α)
/-- The later game that is won if the record of a store lacks an honest share. Its moves are those of F, and they change nothing. -/
@[reducible] def lacking : After D α := { F with
  S := Prop
  init := False
  answer x s := (fun r => (r.1, s)) <$> F.answer x F.init
  store y s := s ∨ ∃ i ∈ honest N C, y.formed i = none
  last _ s := pure s }
variable {N C F} {T : ℕ} {loads : Table → Prop}
theorem lacking_step (hf : Fit T N C) {w K} (x) (a : Stage (lacking N C F) × Answers)
    (h : Good T N C loads (lacking N C F) w K 0 a ∧ ¬ a.1.2.2.2.2) :
    ∀ r ∈ (under (ro dist) (fixed T N C loads (lacking N C F) w 0) x a).support,
      Good T N C loads (lacking N C F) w K 0 r.2 ∧ ¬ r.2.1.2.2.2.2 := fun r hr => by
  have good := h.1.step orders hf r hr
  refine ⟨good, ?_⟩
  have shares := good.shares orders hf
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨⟨n, s, f, o, g⟩, t⟩ := a
  rcases x with (m | z | ⟨i, x, d⟩) | σ
  · obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 (fixed_later s n _ m ▸ hy)
    have : Leaves (fun r => r.2 = g) (onOracle ((lacking N C F).answer m g)) := by
      show Leaves _ (Prog.via _ (_ <$> _))
      rw [via_map]; exact Hop.leaves_map _ fun _ => rfl
    have e : u.1.2 = g := lawWith_leaves this _ u hu
    exact fun c => h.2 (cast e c)
  · obtain ⟨u, -, rfl⟩ := mem_lawWith_map.1 (fixed_call s n _ z ▸ hy); exact h.2
  · by_cases hi : i ∈ honest N C
    · obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 (fixed_honest s n _ hi x d ▸ hy)
      have st := (stepped hu).1
      dsimp only at shares ⊢
      generalize u.1 = v at st shares
      cases st with
      | ignored => exact h.2
      | failed => exact h.2
      | stored =>
        rintro (c | ⟨j, hj, c⟩)
        · exact h.2 c
        · have := congrFun (shares rfl) j
          rw [if_pos hj] at this
          exact nomatch c.symm.trans this
      | sent => simp only [raisedNote]; split_ifs <;> exact h.2
    · rw [fixed_step, if_pos hi] at hy
      rw [mem_lawWith_pure.1 hy]; exact h.2
  · rw [fixed_name] at hy
    rw [mem_lawWith_pure.1 hy]
    cases n <;> exact h.2
theorem forge_lacking (hf : Fit T N C) (A : Adversary T N C loads (lacking N C F)) : forge T N C loads (lacking N C F) A = 0 := by
  refine le_antisymm (ENNReal.ofReal_eq_zero.1 ((Runs.front T N C loads D α _ A hf).trans (le_antisymm ?_ zero_le))) (Env.pr_nonneg ..)
  refine mean_le _ fun κ _ => mean_le _ fun f _ => mean_le _ fun ω _ => mean_le _ fun R _ => ?_
  rw [outcome, mean_map, program, mean_lawWith_seq]
  erw [mean_lawWith_serve]
  refine mean_le _ fun r hr => ?_
  have start : Good T N C loads (lacking N C F) ((real κ f).whole ω R) ((real κ f).start N C R).keys 0
      ((none, (real κ f).start N C R, firstRest _), fun _ => none) :=
    ⟨(orders T N C loads D α F hf).1 .., fun _ _ => rfl, rfl, fun _ c => absurd c (show 21 ≠ 32 by decide), rfl⟩
  have := (lawWith_inv (lacking_step hf) _ ⟨start, id⟩ r hr).2
  refine mean_le _ fun z hz => (ind_neg fun c => this ?_).le
  obtain ⟨y, hy, hz⟩ := mem_lawWith_seq.1 hz
  rw [mem_lawWith_pure.1 hz] at c
  obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy
  have e : u = (r.2.1.2.2.2.2, r.2.2) := mem_lawWith_pure.1 hu
  exact cast (congrArg Prod.fst e) c.2
end Graupel.Keygen.Whole.Joins
