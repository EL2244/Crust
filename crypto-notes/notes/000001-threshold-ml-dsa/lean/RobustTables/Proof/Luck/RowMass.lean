import RobustTables.Proof.Luck.Base

/-! # Errors that are not zero pass uniform weights with a small chance -/
noncomputable section
namespace RobustTables.Luck.Row
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal
variable {p : Profile} {X : Firm p}

/-- An event that holds at most once on each line of one direction. -/
theorem mean_line {G F : Type} [Fintype G] [AddCommGroup G] [Fintype F] [Nonempty F] (E : G → Prop) (ℓ : F → G)
    (h : ∀ w c c', E (w + ℓ c) → E (w + ℓ c') → c = c') : mean (unif G) (fun w => ind (E w)) ≤ 1 / Fintype.card F := by
  have e (c : F) : mean (unif G) (fun w => ind (E w)) = mean (unif G) fun w => ind (E (w + ℓ c)) :=
    (mean_unif_equiv (Equiv.addRight (ℓ c)) fun w => ind (E w)).symm
  calc mean (unif G) (fun w => ind (E w)) = mean (unif F) fun _ => mean (unif G) fun w => ind (E w) := (mean_const _ _).symm
    _ = mean (unif F) fun c => mean (unif G) fun w => ind (E (w + ℓ c)) := congrArg _ (funext e)
    _ = mean (unif G) fun w => mean (unif F) fun c => ind (E (w + ℓ c)) := mean_comm _ _ _
    _ ≤ 1 / Fintype.card F := mean_le _ fun w _ => by
      have := mean_unif_set {c | E (w + ℓ c)} 1 (by
        rw [Nat.cast_one, Set.encard_le_one_iff]; exact fun a b ha hb => h w a b ha hb)
      simpa using this
theorem dot_add (w w' : X.Weights) (e : X.Opens) : dot (w + w') e = dot w e + dot w' e := by
  ext <;> simp only [dot, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib] <;> ring
theorem line_le {F : Type} [Field F] [Fintype F] {ε : ℝ} (hF : 1 / (Fintype.card F : ℝ) ≤ ε) (e : X.Opens) (ℓ : F → X.Weights) (π : X.Both → F) {δ : F}
    (hδ : δ ≠ 0) (h : ∀ c, π (dot (ℓ c) e) = c * δ) : mean (unif X.Weights) (fun w => ind (dot w e = 0)) ≤ .ofReal ε := by
  refine (mean_line (fun w => dot w e = 0) ℓ fun w c c' a b => ?_).trans ?_
  · rw [dot_add] at a b
    have : dot (ℓ c) e = dot (ℓ c') e := add_left_cancel (a.trans b.symm)
    exact mul_right_cancel₀ hδ (by rw [← h, ← h, this])
  · refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hF)
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_one, ENNReal.ofReal_natCast]
theorem mass {ε : ℝ} (ok : X.R.Ok ε) {e : X.Opens} (he : e ≠ 0) : mean (unif X.Weights) (fun w => ind (dot w e = 0)) ≤ .ofReal ε := by
  obtain ⟨hK, hL⟩ := ok.large
  by_cases h1 : e.1.1 = 0; swap
  · exact line_le hK e (fun c => ((c, 0), 0)) Prod.fst h1 fun c => by simp [dot]
  by_cases h2 : e.1.2 = 0; swap
  · exact line_le hK e (fun c => ((0, c), 0)) Prod.fst h2 fun c => by simp [dot]
  by_cases h3 : ∀ l, e.2.1 l = 0; swap
  · obtain ⟨l, h3⟩ := not_forall.1 h3
    exact line_le hK e (fun c => (0, Pi.single l c, 0)) Prod.fst h3 fun c => by simp [dot, Pi.single_apply]
  by_cases h4 : ∀ i, e.2.2.1 i = 0; swap
  · obtain ⟨i, h4⟩ := not_forall.1 h4
    have : X.R.up (e.2.2.1 i) ≠ 0 := fun z => h4 (by rw [← ok.back (e.2.2.1 i), z, map_zero])
    exact line_le hL e (fun c => (0, 0, Pi.single i c, 0)) Prod.snd this fun c => by simp [dot, Pi.single_apply]
  by_cases h5 : ∀ i l, e.2.2.2.1 i l = 0; swap
  · obtain ⟨i, h5⟩ := not_forall.1 h5; obtain ⟨l, h5⟩ := not_forall.1 h5
    exact line_le hL e (fun c => (0, 0, 0, Pi.single i (Pi.single l c), 0)) Prod.snd h5 fun c => by
      simp [dot, Pi.single_apply, ite_apply]
  by_cases h6 : ∀ i l, e.2.2.2.2 i l = 0; swap
  · obtain ⟨i, h6⟩ := not_forall.1 h6; obtain ⟨l, h6⟩ := not_forall.1 h6
    exact line_le hK e (fun c => (0, 0, 0, 0, Pi.single i (Pi.single l c))) Prod.fst h6 fun c => by
      simp [dot, Pi.single_apply, ite_apply]
  exact absurd (Prod.ext (Prod.ext h1 h2) (Prod.ext (funext h3) (Prod.ext (funext h4)
    (Prod.ext (funext fun i => funext (h5 i)) (funext fun i => funext (h6 i)))))) he

end RobustTables.Luck.Row
