import RobustTables.Proof.Luck.Within

/-! # Two leaves or roots of cheaters seldom have one value -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal
namespace Leaf
variable {p : Profile} {X : Firm p} (C : Finset p.Party)

local instance (priority := high) : DecidableEq (Cell X) := fun a b => propDecidable (a = b)
/-- The value that the table holds for a leaf or a root. -/
def val (T : Tabs X) : Cell X → Option Dig
  | .inr (.inl (.leaf a j s m)) => T (fore (.leaf a j s m))
  | .inr (.inl (.root b j l)) => T (fore (.root b j l))
  | _ => none
theorem val_update {T : Tabs X} {z z' : Cell X} (h : z' ≠ z) (v) : val (update T z v) z' = val T z' := by
  unfold val; split <;> first | exact update_of_ne h _ _ | rfl
theorem val_some {T : Tabs X} {z : Cell X} {d} (h : val T z = some d) : T z ≠ none := by
  unfold val at h; split at h <;> simp_all
/-- Two cells of cheaters have one value. -/
def Twin (T : Tabs X) : Prop := ∃ z z', z ≠ z' ∧ MineCell C z ∧ MineCell C z' ∧ ∃ d, val T z = some d ∧ val T z' = some d
/-- The values of the cells of cheaters. -/
def vals (T : Tabs X) : Set Dig := {d | ∃ z, MineCell C z ∧ val T z = some d}
theorem vals_le (T : Tabs X) : (vals C T).encard ≤ filled (MineCell C) T := by
  refine le_trans (Set.encard_le_encard (t := (fun z => (val T z).getD 0) '' {z | MineCell C z ∧ T z ≠ none}) ?_) (Set.encard_image_le _ _)
  rintro d ⟨z, hz, e⟩
  exact ⟨z, ⟨hz, val_some e⟩, by simp [e]⟩
theorem twin_update {T : Tabs X} {z : Cell X} {v} (h : Twin C (update T z v)) :
    Twin C T ∨ (MineCell C z ∧ ∃ d ∈ vals C T, val (update T z v) z = some d) := by
  obtain ⟨a, b, ne, ha, hb, d, ea, eb⟩ := h
  by_cases e : a = z
  · subst e; exact .inr ⟨ha, d, ⟨b, hb, val_update ne.symm v ▸ eb⟩, ea⟩
  by_cases e' : b = z
  · subst e'; exact .inr ⟨hb, d, ⟨a, ha, val_update e v ▸ ea⟩, eb⟩
  exact .inl ⟨a, b, ne, ha, hb, d, val_update e v ▸ ea, val_update e' v ▸ eb⟩
theorem hit_le (H ν) {T : Tabs X} {z : Cell X} (hz : MineCell C z) (S : Set Dig) {k : ℕ} (hS : S.encard ≤ k) :
    mean (cellLaw H ν z) (fun v => ind (∃ d ∈ S, val (update T z (some v)) z = some d)) ≤ k / 2 ^ 512 := by
  obtain ⟨e, rfl, he⟩ := hz
  have := mean_unif_set S k hS
  rw [card_Dig] at this
  cases e with
  | leaf a j s m => exact le_trans (mean_mono _ fun v _ => ind_mono (by simp [val])) this
  | root b j l => exact le_trans (mean_mono _ fun v _ => ind_mono (by simp [val])) this
  | _ => exact he.elim
theorem filled_update {Z : Type} {V : Z → Type} {K : Z → Prop} {T : Tab V} {z : Z} (e : T z = none) (v : V z) :
    filled K (update T z (some v)) = filled K T + if K z then 1 else 0 := by
  unfold filled
  split
  · next h =>
    rw [← Set.encard_insert_of_notMem (a := z) (by simp [e])]
    congr 1; ext y; by_cases a : y = z
    · subst a; simp [h]
    · simp [a]
  · next h =>
    rw [add_zero]; congr 1; ext y; by_cases a : y = z
    · subst a; simp [h]
    · simp [a]

/-- What is left of the chance of a twin, with at most `n` cells. -/
def cost (n : ℕ) (T : Tabs X) : ℝ≥0∞ :=
  if (n : ℕ∞) < filled (MineCell C) T then 0 else ind (Twin C T) + n / 2 ^ 512 * (n - (filled (MineCell C) T : ℝ≥0∞))
theorem cost_step (H ν) (P : Cell X → Prop) (g : X.Fixed) (n : ℕ) (z : Cell X) (T : Tabs X) :
    mean (mixed (cellLaw H ν) P g z T) (fun r => cost C n r.2) ≤ cost C n T := by
  by_cases hP : P z
  · rw [mixed_fixed _ _ _ hP, mean_pure]
  rcases e : T z with _ | v
  swap
  · rw [mixed_some _ _ _ hP e, mean_pure]
  rw [mixed_none _ _ _ hP e, mean_map]
  by_cases hz : MineCell C z
  swap
  · refine mean_le _ fun v _ => ?_
    simp only [cost, filled_update e, if_neg hz, add_zero]
    split
    · exact le_rfl
    · exact add_le_add (ind_mono fun h => (twin_update C h).resolve_right fun a => hz a.1) le_rfl
  by_cases hn : (n : ℕ∞) < filled (MineCell C) T + 1
  · refine (mean_le _ fun v _ => ?_).trans (zero_le)
    simp only [cost, filled_update e, if_pos hz, if_pos hn, le_refl]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, filled (MineCell C) T = k :=
    ⟨_, (ENat.coe_toNat fun t => hn (by rw [t]; simp)).symm⟩
  have kn : k + 1 ≤ n := by rw [hk] at hn; exact_mod_cast not_lt.1 hn
  have hn' : ¬ (n : ℕ∞) < filled (MineCell C) T := by rw [hk]; exact_mod_cast by omega
  have a : mean (cellLaw H ν z) (fun v => cost C n (update T z (some v))) ≤ mean (cellLaw H ν z) fun v =>
      ind (∃ d ∈ vals C T, val (update T z (some v)) z = some d) + (ind (Twin C T) + n / 2 ^ 512 * (n - (k + 1 : ℕ))) := by
    refine mean_mono _ fun v _ => ?_
    simp only [cost, filled_update e, if_pos hz, if_neg hn]
    rw [hk, ← add_assoc]
    refine add_le_add ((ind_mono fun h => ?_).trans (ind_or_le _ _)) (le_of_eq (by norm_cast))
    exact (twin_update C h).symm.imp_left And.right
  refine a.trans ?_
  rw [mean_add_const, cost, if_neg hn', hk, add_left_comm]
  refine add_le_add le_rfl ?_
  have b : (n : ℝ≥0∞) - ((k : ℕ∞) : ℝ≥0∞) = 1 + (n - (k + 1 : ℕ)) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le kn
    rw [ENat.toENNReal_coe, ← ENNReal.natCast_sub, ← ENNReal.natCast_sub]
    norm_cast; omega
  rw [b, mul_add, mul_one]
  refine add_le_add ((hit_le C H ν hz _ ((vals_le C T).trans hk.le)).trans ?_) le_rfl
  exact ENNReal.div_le_div_right (by exact_mod_cast by omega) _
theorem cost_run (H ν) (P : Cell X → Prop) (g : X.Fixed) (n : ℕ) {α : Type} (c : X.Whole α) :
    mean (lawWith (mixed (cellLaw H ν) P g) c fun _ => none) (fun r => cost C n r.2) ≤ n / 2 ^ 512 * n := by
  refine (mean_lawWith_le_potential (cost_step C H ν P g n) c _).trans ?_
  unfold cost
  split
  · exact zero_le
  · rw [ind_neg, zero_add]
    · exact mul_le_mul_right tsub_le_self _
    · rintro ⟨z, -, -, -, -, d, e, -⟩; exact val_some e rfl
end Leaf
end RobustTables.Luck
