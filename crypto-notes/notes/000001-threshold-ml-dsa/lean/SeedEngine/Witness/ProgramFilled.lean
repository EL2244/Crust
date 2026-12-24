import SeedEngine.Main
import SeedEngine.Witness.ProgramPasses

/-! # An honest batch at the sizes in use, with own lists that are not sent back

The first plain program, with a link, folds and a test that can fail. -/
noncomputable section
namespace SeedEngine.Witness.Pair
open Finset Function Classical Common Setting Sizes
open scoped ENNReal

theorem own_keep {G : Setting} {P : G.Program} {y : G.Spot} {r j} (hy : P.when y = r + 1) (ho : P.owner y = some j) (m : G.Msg) :
    P.keep (r + 1) m y = m y := by
  refine if_pos ⟨hy, Nat.succ_ne_zero r, ?_, ?_⟩
  · rintro ⟨b, rfl⟩
    cases ho
  · rintro p rfl
    unfold Program.owner at ho
    unfold Program.target
    split <;> simp_all

variable (Z : Sizes)

/-- The rule that sets the own lists of `j` in round `r` from `z`. -/
def setOwn (z : (G Z).Msg → (G Z).Msg) : (G Z).Fill := fun P j r sent e =>
  if h : e < Fintype.card (G Z).Msg then
    (Fintype.equivFin (G Z).Msg fun x => if P.when x = r ∧ P.owner x = some j then z sent x else (Fintype.equivFin (G Z).Msg).symm ⟨e, h⟩ x).val
  else e

/-- **The batch passes with lists that are not sent back.** The coordinator sets all own lists to zero (inputs, notes and the lists of
the dealer), each party writes them back, and the rule puts lists in place. -/
theorem filled_passes (h0 : 0 ∉ Z.corrupt) (known x) :
    (plan Z known x).Restores (setOwn Z id) (setOwn Z fun _ => 0) ∧ (setOwn Z id).Puts (profile (parse Z) (Z.N + 1)) ∧
    mean ((realStripped (profile (parse Z) (Z.N + 1)) (setOwn Z id) (setOwn Z fun _ => 0)).law
      ((plan Z known x).run (profile (parse Z) (Z.N + 1))))
      (fun r => ind (¬ ∀ j, (plan Z known x).Honest j → (r.2.2 j).isSome)) ≤ .ofReal (1 / 2 ^ 243) + 2 ^ 13 / q := by
  have res : (plan Z known x).Restores (setOwn Z id) (setOwn Z fun _ => 0) := fun j r m sent _ _ _ own => by
    show setOwn Z id _ j r sent (setOwn Z (fun _ => 0) _ j r sent (Fintype.equivFin (G Z).Msg m).val) = (Fintype.equivFin (G Z).Msg m).val
    unfold setOwn
    rw [dif_pos (Fintype.equivFin (G Z).Msg m).2, dif_pos (Fintype.equivFin (G Z).Msg _).2]
    congr 2
    funext y
    simp only [Fin.eta, Equiv.symm_apply_apply, id]
    split_ifs with c
    exacts [(own y c.1 c.2).symm, rfl]
  refine ⟨res, fun P j r sent e m hm y hy ho => ?_, ?_⟩
  · by_cases h : e < Fintype.card (G Z).Msg
    · have : setOwn Z id P j (r + 1) sent e = _ := dif_pos h
      rw [this] at hm
      have := (dif_pos (Fintype.equivFin (G Z).Msg _).2).symm.trans hm
      simp only [Fin.eta, Equiv.symm_apply_apply, Option.some.injEq] at this
      subst this
      exact (own_keep hy ho _).trans (if_pos ⟨hy, ho⟩)
    · have : setOwn Z id P j (r + 1) sent e = e := dif_neg h
      rw [this] at hm
      exact absurd ((dif_neg h).symm.trans hm) nofun
  · exact (passesFilled _ (plain_ok Z).1 _ _ (plan Z known x) (first_good Z _) (plan_fits ..) _ _ (mem_univ _) res).2.trans
      (add_le_add node_le (plan_refusal h0 known x _))

/-- **The bound from the streams alone gives nothing here,** since the test reads a note on a padded term. -/
theorem refusal_void (known x) (δ : ℝ≥0∞) (h : ∀ rid, mean (unif (G Z).Stream) (fun a => ind (∃ e, (plan Z known x).Refused
    (pick a ((plan Z known x).known.src rid)) e)) ≤ δ) : 1 ≤ δ :=
  le_trans (le_mean _ fun _ _ => (ind_pos (plan_refused known x _)).ge) (h (Classical.arbitrary _))

end SeedEngine.Witness.Pair
