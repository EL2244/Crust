import Orc.GenHideA
/-! The law of the seeds on names: the chance that a seed is guessed and the chance that two names share a seed. -/
namespace MlDsa.Cover.Hid
open Skel Skel.Prog Skel.Dist MlDsa.Orc Classical
attribute [local instance high] Classical.propDecidable
variable {X Y L I : Type} {uY : List Y} {p : Rat} {u : List I} {y₀ : Y}

def Inj (σ : I → Y) : Prop := ∀ i j, σ i = σ j → i = j
/-- The law of the seeds. -/
noncomputable abbrev seeds (uY : List Y) (y₀ : Y) (u : List I) : Dist (I → Y) := prodF (fun _ => unif uY) (fun _ => y₀) u

theorem ind_le_lsum {ι : Type} {v : List ι} {f : ι → Rat} (hf : ∀ i, 0 ≤ f i) {q : Prop} (h : q → ∃ i ∈ v, f i = 1) :
    (if q then 1 else 0 : Rat) ≤ lsum v f := by
  split
  · next c =>
    obtain ⟨i, hi, e⟩ := h c
    exact e ▸ le_lsum_of_mem (fun i _ => hf i) hi
  · exact lsum_nonneg fun i _ => hf i

section
variable (hY : uY ≠ []) (hn : u.Nodup) (hu : ∀ i, i ∈ u) (hp : ∀ y, (unif uY).Pr (fun y' => decide (y' = y)) ≤ p)
include hY hn hu hp
theorem guess_le (s : Y) : (seeds uY y₀ u).E (fun σ => if ∃ i, σ i = s then 1 else 0) ≤ u.length * p := by
  refine Rat.le_trans (E_le_lsum_of_cover _ u (h := fun i σ => ind (decide (σ i = s))) fun σ _ =>
    ind_le_lsum (fun _ => ind_nonneg _) fun ⟨i, e⟩ => ⟨i, hu i, by simp [e]⟩) ?_
  rw [← lsum_const]
  refine lsum_le fun i hi => ?_
  rw [resample (mass_unif hY) _ hn hi]
  refine Rat.le_trans (E_mono _ fun s' => ?_) (hp s)
  simp only [setAt_self]
  exact E_le_const _ (ind_nonneg _) fun _ _ => Rat.le_refl
theorem clash_le : (seeds uY y₀ u).E (fun σ => if Inj σ then 0 else 1) ≤ u.length * (u.length * p) := by
  have p0 : 0 ≤ p := Rat.le_trans (E_nonneg _ fun _ => ind_nonneg _) (hp y₀)
  refine Rat.le_trans (E_le_lsum_of_cover _ u (h := fun i σ => lsum u fun j => ind (decide (j ≠ i ∧ σ i = σ j))) fun σ _ => ?_) ?_
  · have := ind_le_lsum (v := u) (f := fun i => if ∃ j, j ≠ i ∧ σ i = σ j then (1 : Rat) else 0) (q := ¬ Inj σ)
      (fun i => by split <;> first | exact zero_le_one' | exact Rat.le_refl) fun c => by
        obtain ⟨i, c⟩ := Classical.not_forall.1 c
        obtain ⟨j, c⟩ := Classical.not_forall.1 c
        obtain ⟨c1, c2⟩ := Classical.not_imp.1 c
        exact ⟨i, hu i, if_pos ⟨j, fun e => c2 e.symm, c1⟩⟩
    refine Rat.le_trans (le_of_eq' (by by_cases c : Inj σ <;> simp [c])) (Rat.le_trans this (lsum_le fun i _ => ?_))
    exact ind_le_lsum (fun _ => ind_nonneg _) fun ⟨j, e⟩ => ⟨j, hu j, by rw [decide_eq_true e]; rfl⟩
  · rw [← lsum_const]
    refine lsum_le fun i hi => ?_
    rw [E_lsum, ← lsum_const]
    refine lsum_le fun j _ => ?_
    rw [resample (mass_unif hY) _ hn hi, E_comm]
    refine E_le_const _ p0 fun σ _ => Rat.le_trans (E_mono _ fun s => ?_) (hp (σ j))
    by_cases c : j = i
    · simp only [c, ne_eq, not_true_eq_false, false_and, decide_false, ind_false]; exact ind_nonneg _
    · simp only [setAt_self, setAt_ne _ _ c, ne_eq, c, not_false_eq_true, true_and]; exact Rat.le_refl

end
end MlDsa.Cover.Hid
