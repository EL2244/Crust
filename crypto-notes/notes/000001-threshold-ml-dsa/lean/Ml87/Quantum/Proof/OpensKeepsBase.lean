import Ml87.Quantum.Proof.OpensParts
-- A copy of `Quantum.Proof.OpensKeepsBase` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The mean over one key: algebra -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Opened.Keeping
open Classical Finset Function
variable {Y J K C B B' ι : Type} [Fintype Y] [Fintype J] [Fintype K] [Fintype B] [Fintype B']

theorem E_add (j : J) (f g : Vc J K Y B) : E j (f + g) = E j f + E j g := by
  funext w b; simp [E, sum_add_distrib, add_div]
theorem E_sub (j : J) (f g : Vc J K Y B) : E j (f - g) = E j f - E j g := by
  funext w b; simp [E, sum_sub_distrib, sub_div]
theorem E_zero (j : J) : E j (0 : Vc J K Y B) = 0 := by funext w b; simp [E]
theorem E_smul (j : J) (a : ℂ) (f : Vc J K Y B) : E j (a • f) = a • E j f := by
  funext w b; simp [E, ← mul_sum, mul_div_assoc]
theorem E_sum (j : J) (s : Finset ι) (f : ι → Vc J K Y B) : E j (∑ i ∈ s, f i) = ∑ i ∈ s, E j (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [E_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, E_add, ih]
theorem E_E [Nonempty K] (j : J) (f : Vc J K Y B) : E j (E j f) = E j f := by
  funext w b
  have : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [E, update_idem, sum_const, card_univ, nsmul_eq_mul]
  field_simp
theorem E_comm (j j' : J) (f : Vc J K Y B) : E j (E j' f) = E j' (E j f) := by
  by_cases h : j = j'
  · rw [h]
  funext w b
  simp only [E, ← sum_div]
  rw [sum_comm]
  simp only [update_comm h]
/-- The mean as one vector. -/
theorem E_vec (j : J) (f : Vc J K Y B) (w) : E j f w = (Fintype.card K : ℂ)⁻¹ • ∑ κ, f (update w.1 j κ, w.2) := by
  funext b; simp [E, Finset.sum_apply, div_eq_inv_mul]
/-- Maps that do not read the key of j pass the mean. -/
theorem E_app {j : J} {O : Maps J K Y B B'} (hO : ∀ w κ, O (update w.1 j κ, w.2) = O w) (Φ : Fam J K Y B) (T) :
    E j (app O Φ T) = fun w => O w (E j (Φ T) w) := by
  funext w
  rw [E_vec, E_vec, map_smul, map_sum]
  simp only [app, hO]
theorem split_app {j : J} {O : Maps J K Y B B'} (hO : ∀ w κ, O (update w.1 j κ, w.2) = O w) {Φ : Fam J K Y B} {T}
    {p : Prop} [Decidable p] (h : E j (Φ T) = if p then 0 else Φ T) : E j (app O Φ T) = if p then 0 else app O Φ T := by
  rw [E_app hO, h]
  split_ifs
  · funext w; simp
  · rfl
theorem app_zero (O : Maps J K Y B B') {Φ : Fam J K Y B} {T} (h : Φ T = 0) : app O Φ T = 0 := by
  funext w; simp [app, h]
theorem app_zero_at (O : Maps J K Y B B') {Φ : Fam J K Y B} {T w} (h : Φ T w = 0) : app O Φ T w = 0 := by
  simp [app, h]
theorem reads_other {c : Ctx J K Y C} {j j' : J} {n} {O : Maps J K Y B B'} {O₀} (h : Reads c j n O O₀) (hj : j' ≠ j) :
    ∀ w κ, O (update w.1 j' κ, w.2) = O w := fun _ _ => h.2.2.2 _ _ (update_of_ne hj.symm ..) rfl
theorem cnd_zero (c : Ctx J K Y C) (Θ : Set J) : c.cnd Θ (0 : Vc J K Y B) = 0 := by
  funext w b; simp [Ctx.cnd]
/-- The mean over an unshown key passes the mean over secrets. -/
theorem E_cnd {c : Ctx J K Y C} (hc : c.Ok) {j : J} (hj : j ∉ c.shown) (Θ : Set J) (f : Vc J K Y B) :
    E j (c.cnd Θ f) = c.cnd Θ (E j f) := by
  funext w b
  have e (κ : K) (y : Y) : c.fit (update w.1 j κ, y) ↔ c.fit (w.1, y) := hc.2 j hj (w.1, y) κ
  simp only [E, Ctx.cnd, e]
  split_ifs
  · rw [← sum_div, ← sum_div, sum_comm, div_div, div_div, mul_comm]
  · simp
theorem E_at_zero {j : J} {f : Vc J K Y B} {w} (h : ∀ κ, f (update w.1 j κ, w.2) = 0) : E j f w = 0 := by
  funext b; simp [E, h]
theorem E_congr {j : J} {f g : Vc J K Y B} {k : J → K} {y y' : Y}
    (h : ∀ κ, f (update k j κ, y) = g (update k j κ, y')) : E j f (k, y) = E j g (k, y') := by
  funext b; simp [E, h]
/-- A sum over sets, by the pairs T and T with j. -/
theorem sum_pairs {M : Type} [AddCommMonoid M] (j : J) (F : Finset J → M) :
    ∑ T, F T = ∑ T ∈ univ.filter (j ∉ ·), (F T + F (insert j T)) := by
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not univ (j ∉ ·) F]
  congr 1
  refine (sum_nbij' (insert j) (·.erase j) ?_ ?_ ?_ ?_ ?_).symm
  · intro T _; simp
  · intro T _; simp
  · intro T hT; exact erase_insert (by simpa using hT)
  · intro T hT; exact insert_erase (by simpa using hT)
  · intro T _; rfl
theorem same_mono {c : Ctx J K Y C} {Θ Θ' : Set J} (h : Θ' ⊆ Θ) {y y' : Y} (s : c.same Θ y y') : c.same Θ' y y' :=
  fun j hj => s j (h hj)
end Quantum.Opened.Keeping
