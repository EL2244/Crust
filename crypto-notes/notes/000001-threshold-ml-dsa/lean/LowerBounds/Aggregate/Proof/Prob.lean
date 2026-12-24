import LowerBounds.Aggregate.Statement
/-! # Probability by counting

Tools for events under a uniform choice from a finite type: monotonicity, union bounds, conditioning on a part of the
coins (a *lens*), and independence of coordinates. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset

section Basic
variable {Z : Type} [Fintype Z]

theorem Pr_eq_pr (E : Z → Prop) : Pr E = LowerBounds.Oracle.pr E := rfl

theorem Pr_nonneg (E : Z → Prop) : 0 ≤ Pr E := by unfold Pr; positivity

theorem Pr_le_one (E : Z → Prop) : Pr E ≤ 1 := by
  unfold Pr
  rcases Nat.eq_zero_or_pos (Fintype.card Z) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast card_filter_le _ _

theorem Pr_mono {E F : Z → Prop} (h : ∀ z, E z → F z) : Pr E ≤ Pr F := by
  unfold Pr
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (monotone_filter_right _ fun z _ hz => h z hz)

theorem Pr_congr {E F : Z → Prop} (h : ∀ z, E z ↔ F z) : Pr E = Pr F := by
  unfold Pr; rw [filter_congr fun z _ => h z]



theorem Pr_false : Pr (fun _ : Z => False) = 0 := by simp [Pr]

theorem Pr_true [Nonempty Z] : Pr (fun _ : Z => True) = 1 := by
  unfold Pr; rw [filter_true, card_univ, div_self]; exact_mod_cast Fintype.card_ne_zero

/-- The mean of a function under a uniform choice. -/
def Ex (g : Z → ℝ) : ℝ := (∑ z, g z) / Fintype.card Z

theorem Pr_eq_Ex (E : Z → Prop) : Pr E = Ex fun z => if E z then 1 else 0 := by
  unfold Pr Ex; congr 1; rw [sum_boole]

theorem Ex_mono {g h : Z → ℝ} (hgh : ∀ z, g z ≤ h z) : Ex g ≤ Ex h := by
  unfold Ex; exact div_le_div_of_nonneg_right (sum_le_sum fun z _ => hgh z) (by positivity)

theorem Ex_const [Nonempty Z] (c : ℝ) : Ex (fun _ : Z => c) = c := by
  have : (Fintype.card Z : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold Ex; rw [sum_const, card_univ, nsmul_eq_mul]; field_simp

theorem Ex_le_of_le [Nonempty Z] {g : Z → ℝ} {c : ℝ} (h : ∀ z, g z ≤ c) : Ex g ≤ c :=
  (Ex_mono h).trans (Ex_const c).le

theorem Ex_add (g h : Z → ℝ) : Ex (fun z => g z + h z) = Ex g + Ex h := by
  unfold Ex; rw [sum_add_distrib, add_div]

theorem Pr_or (E F : Z → Prop) : Pr (fun z => E z ∨ F z) ≤ Pr E + Pr F := by
  rw [Pr_eq_Ex, Pr_eq_Ex E, Pr_eq_Ex F, ← Ex_add]
  apply Ex_mono; intro z
  by_cases hE : E z <;> by_cases hF : F z <;> simp [hE, hF]

theorem Pr_exists {ι : Type} (s : Finset ι) (E : ι → Z → Prop) :
    Pr (fun z => ∃ i ∈ s, E i z) ≤ ∑ i ∈ s, Pr (E i) := by
  induction s using Finset.induction_on with
  | empty => simp [Pr]
  | insert a s ha ih =>
    rw [sum_insert ha]
    calc Pr (fun z => ∃ i ∈ insert a s, E i z) ≤ Pr (fun z => E a z ∨ ∃ i ∈ s, E i z) :=
          Pr_mono fun z ⟨i, hi, h⟩ => by
            rcases mem_insert.1 hi with rfl | hi
            · exact Or.inl h
            · exact Or.inr ⟨i, hi, h⟩
      _ ≤ _ := (Pr_or _ _).trans (by linarith)

theorem Pr_exists_fin {n : ℕ} (E : Fin n → Z → Prop) : Pr (fun z => ∃ i, E i z) ≤ ∑ i, Pr (E i) :=
  (Pr_mono fun z ⟨i, h⟩ => ⟨i, mem_univ i, h⟩).trans (Pr_exists univ E)

theorem Pr_not [Nonempty Z] (E : Z → Prop) : Pr (fun z => ¬ E z) = 1 - Pr E := by
  rw [Pr_eq_Ex, Pr_eq_Ex E, eq_sub_iff_add_eq, ← Ex_add]
  refine Eq.trans ?_ (Ex_const (Z := Z) 1)
  congr 1; funext z; by_cases h : E z <;> simp [h]

theorem Ex_mul_const (g : Z → ℝ) (c : ℝ) : Ex (fun z => g z * c) = Ex g * c := by
  unfold Ex; rw [← sum_mul]; try ring

/-- A bijection of the coins keeps the probability of each event. -/
theorem Pr_bij {Φ : Z → Z} (hΦ : Bijective Φ) (E : Z → Prop) : Pr (fun z => E (Φ z)) = Pr E := by
  unfold Pr; congr 1; exact_mod_cast LowerBounds.Oracle.count_bij hΦ E

/-- An event is no likelier than the event that it maps into by an injective map. -/
theorem Pr_le_of_inj {Φ : Z → Z} (hΦ : Injective Φ) {E F : Z → Prop} (h : ∀ z, E z → F (Φ z)) : Pr E ≤ Pr F := by
  have hb : Bijective Φ := hΦ.bijective_of_finite
  calc Pr E ≤ Pr (fun z => F (Φ z)) := Pr_mono h
    _ = Pr F := Pr_bij hb F
end Basic

/-! ## Lenses: one part of the coins, drawn afresh -/

/-- A part `B` of the coins `Z`: read it with `get`, and replace it with `set`. -/
structure Lens (Z B : Type) where
  get : Z → B
  set : Z → B → Z
  get_set : ∀ z b, get (set z b) = b
  set_get : ∀ z, set z (get z) = z
  set_set : ∀ z b b', set (set z b) b' = set z b'

namespace Lens
variable {Z B : Type} [Fintype Z] [Fintype B] (l : Lens Z B)

theorem sum_set (g : Z → ℝ) : (∑ z, g z) * Fintype.card B = ∑ z, ∑ b, g (l.set z b) := by
  let Φ : Z × B → Z × B := fun p => (l.set p.1 p.2, l.get p.1)
  have hΦ : Involutive Φ := by
    rintro ⟨z, b⟩; simp only [Φ, l.set_set, l.set_get, l.get_set]
  have h1 : (∑ z, g z) * Fintype.card B = ∑ p : Z × B, g p.1 := by
    rw [Fintype.sum_prod_type, sum_mul]; simp [mul_comm]
  have h2 : (∑ z, ∑ b, g (l.set z b)) = ∑ p : Z × B, g (Φ p).1 := by
    rw [Fintype.sum_prod_type]
  rw [h1, h2]; exact (Equiv.sum_comp hΦ.toPerm (fun p : Z × B => g p.1)).symm

/-- The mean over all coins is the mean, over the coins, of the mean over a fresh draw of the part. -/
theorem Ex_set [Nonempty B] (g : Z → ℝ) : Ex g = Ex fun z => Ex fun b => g (l.set z b) := by
  unfold Ex
  have hB : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← sum_div, ← l.sum_set]
  field_simp

theorem Pr_set [Nonempty B] (E : Z → Prop) : Pr E = Ex fun z => Pr fun b => E (l.set z b) := by
  rw [Pr_eq_Ex, l.Ex_set]; simp only [Pr_eq_Ex]

/-- If a fresh draw of the part makes the event unlikely whatever the rest, the event is unlikely. -/
theorem Pr_le [Nonempty Z] [Nonempty B] {E : Z → Prop} {c : ℝ} (h : ∀ z, Pr (fun b => E (l.set z b)) ≤ c) :
    Pr E ≤ c := by
  rw [l.Pr_set]; exact Ex_le_of_le h

/-- An event of the part alone has its own probability. -/
theorem Pr_get [Nonempty Z] [Nonempty B] (E : B → Prop) : Pr (fun z => E (l.get z)) = Pr E := by
  rw [l.Pr_set]; simp only [l.get_set]; exact Ex_const _
end Lens

/-! ## Independent coordinates -/
theorem Pr_eq_card {Z : Type} [Fintype Z] (E : Z → Prop) : Pr E = (Fintype.card {z // E z} : ℝ) / Fintype.card Z := by
  unfold Pr; congr 2; rw [Fintype.card_subtype]

theorem Pr_pi {ι U : Type} [Fintype ι] [Fintype U] (E : ι → U → Prop) :
    Pr (fun u : ι → U => ∀ i, E i (u i)) = ∏ i, Pr (E i) := by
  simp only [Pr_eq_card]
  rw [prod_div_distrib]
  congr 1
  · have h := Fintype.card_congr (Equiv.subtypePiEquivPi (β := fun _ : ι => U) (p := fun i x => E i x))
    rw [Fintype.card_pi] at h
    have h' : ((Fintype.card {z : ι → U // ∀ i, E i (z i)} : ℕ) : ℝ) = ∏ i, ((Fintype.card {x // E i x} : ℕ) : ℝ) := by
      rw [← Nat.cast_prod]; exact_mod_cast h
    convert h' using 3
  · rw [Fintype.card_fun]; push_cast; simp [prod_const]
end LowerBounds.Aggregate
