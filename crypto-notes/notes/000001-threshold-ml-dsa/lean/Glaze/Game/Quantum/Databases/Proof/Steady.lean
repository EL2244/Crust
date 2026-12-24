import Glaze.Game.Quantum.Databases.Statement
import Quantum.Hybrid.Proof.Binding
/-! # Sets of databases that a new entry seldom changes

The set need not be monotone. A gate on one cell moves little weight into it, from either side: the databases whose
membership turns on that cell have a small share of its values. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Glaze.Game.Quantum.Databases.Proof
open Classical Common Matrix Function _root_.Quantum _root_.Quantum.Extract Induct
variable {C T Q Y ι : Type} {R : Q → Type} {S : Regs}

theorem roots_sum (s : Finset ι) (x a b : ι → ℝ) {K : ℝ} (hK : 0 ≤ K) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i ∈ s, √(x i) ≤ √(a i) + K * √(b i)) : √(∑ i ∈ s, x i) ≤ √(∑ i ∈ s, a i) + K * √(∑ i ∈ s, b i) := by
  have e (y : ℝ) : √(K ^ 2 * y) = K * √y := by rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK]
  have := sqrt_sum_le_of_sqrt_le s x a (fun i => K ^ 2 * b i) (fun i _ => ha i) (fun i _ => mul_nonneg (sq_nonneg K) (hb i))
    fun i hi => by rw [e]; exact h i hi
  rwa [← Finset.mul_sum, e] at this
variable [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
/-- A new entry of a database with at most `n` entries changes `Z` for a share of at most `ρ` of its values. -/
def Steady (Z : DB C Y → Prop) (n : ℕ) (ρ : ℝ) : Prop :=
  ∀ c (D : DB C Y), D c = none → size D ≤ n → share (fun y => ¬ (Z (update D c (some y)) ↔ Z D)) ≤ ρ
/-- Membership turns on the cell `c`, and the rest is small. -/
def Flips (Z : DB C Y → Prop) (n : ℕ) (c : C) (D : DB C Y) : Prop :=
  ¬ (Z D ↔ Z (update D c none)) ∧ size (update D c none) ≤ n
variable {Z : DB C Y → Prop} {n m : ℕ} {ρ : ℝ} {φ : (regs S C Y).Basis → ℂ} {c : C} (L : Finset C)
theorem Steady.small (h : Steady Z n ρ) (hρ : 0 ≤ ρ) (c : C) : Small c (Flips Z n c) ρ := fun D hD => by
  have e : update D c none = D := by rw [← hD, update_eq_self]
  refine ⟨fun k => k.1 (by rw [e]), ?_⟩
  by_cases g : size D ≤ n
  · exact (Extract.share_mono fun y k => by have := k.1; rwa [update_idem, e] at this).trans (h c D hD g)
  · rw [share_false fun y k => g (by have := k.2; rwa [update_idem, e] at this)]; exact hρ
theorem flips_eq (r : Rest c (fun E => ¬ Z E ∧ size E ≤ n) φ) : pj Z φ = pj (Flips Z n c) φ := funext fun z => by
  simp only [pj_apply]
  by_cases e : φ z = 0
  · simp [e]
  · exact if_congr ⟨fun k => ⟨fun i => (r z e).1 (i.1 k), (r z e).2⟩,
      fun k => by_contra fun x => k.1 ⟨fun y => (x y).elim, fun y => ((r z e).1 y).elim⟩⟩ rfl rfl
theorem pj_ne {P : DB C Y → Prop} {z} (h : pj P φ z ≠ 0) : P (db z) ∧ φ z ≠ 0 := by
  rw [pj_apply] at h
  split_ifs at h with k
  exacts [⟨k, h⟩, (h rfl).elim]
theorem mass_pj_le (P : DB C Y → Prop) (φ : (regs S C Y).Basis → ℂ) : mass (pj P φ) ≤ mass φ := mass_part_le φ P
theorem gate_gain (h : Steady Z n ρ) (hρ : 0 ≤ ρ) (r : Rest c (size · ≤ n) φ) :
    √(mass (pj Z (G S Y L c *ᵥ φ))) ≤ √(mass (pj Z φ)) + 2 * √(2 * ρ) * √(mass φ) := by
  let I (D : DB C Y) := Z (update D c none)
  set ψ := pj (¬ Z ·) φ
  set ψ₁ := pj I ψ
  set ψ₀ := pj (¬ I ·) ψ
  have sm := h.small hρ c
  have r₀ : Rest c (fun E => ¬ Z E ∧ size E ≤ n) ψ₀ := fun z hz => ⟨(pj_ne hz).1, r z (pj_ne (pj_ne hz).2).2⟩
  have z₁ : pj Z ψ₁ = 0 := part_zero fun z k => by_contra fun x => (pj_ne (pj_ne x).2).1 k
  have z₀ : pj Z ψ₀ = 0 := part_zero fun z k => by_contra fun x => (pj_ne (pj_ne x).2).1 k
  have e : pj Z (G S Y L c *ᵥ φ) = pj Z (G S Y L c *ᵥ pj Z φ) +
      (pj Z (G S Y L c *ᵥ ψ₁ - ψ₁) + pj (Flips Z n c) (G S Y L c *ᵥ ψ₀ - ψ₀)) := by
    rw [pj_sub, pj_sub, z₁, ← flips_eq r₀, z₀, ← flips_eq (r₀.cell _), sub_zero, sub_zero, ← pj_add, ← pj_add, ← mulVec_add, ← mulVec_add]
    exact congrArg (fun χ => pj Z (G S Y L c *ᵥ χ)) ((part_split Z φ).trans (congrArg _ (part_split I ψ)))
  have a₀ := Real.sqrt_le_sqrt ((mass_pj_le Z _).trans_eq (mass_G (c := c) L (pj Z φ)))
  have a₁ := root_le (by linarith) ((mass_pj_le Z _).trans (right_le L ψ₁ sm fun z k => by_contra fun x =>
    k ⟨fun i => (pj_ne (pj_ne x).2).1 (i.2 (pj_ne x).1), r z (pj_ne (pj_ne x).2).2⟩))
  have a₂ := root_le (by linarith) (left_le L ψ₀ sm)
  have b₁ : √(mass ψ₁) ≤ √(mass φ) := Real.sqrt_le_sqrt ((mass_pj_le _ _).trans (mass_pj_le _ _))
  have b₀ : √(mass ψ₀) ≤ √(mass φ) := Real.sqrt_le_sqrt ((mass_pj_le _ _).trans (mass_pj_le _ _))
  have b₁ := mul_le_mul_of_nonneg_left b₁ (Real.sqrt_nonneg (2 * ρ))
  have b₀ := mul_le_mul_of_nonneg_left b₀ (Real.sqrt_nonneg (2 * ρ))
  rw [e]
  refine (sqrt_mass_add_le (S := regs S C Y) _ _).trans (add_le_add a₀ ((sqrt_mass_add_le (S := regs S C Y) _ _).trans ?_))
  unfold pj at *; linarith
theorem root_two (ρ : ℝ) : 2 * √(2 * ρ) ≤ 3 * √ρ := by
  have : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [Real.sqrt_mul zero_le_two]; nlinarith [Real.sqrt_nonneg ρ]
theorem steady_slot (h : Steady Z n ρ) (hρ : 0 ≤ ρ) (u : Within m φ) (hm : m ≤ n) (i : Fin S.K) (f : S.X → Code C T Y R S.V) :
    √(mass (pj Z (query L {i} f *ᵥ φ))) ≤ √(mass (pj Z φ)) + 6 * √ρ * √(mass φ) := by
  rw [mass_at, mass_at (pj Z φ), mass_at φ]
  refine roots_sum _ _ _ _ (by positivity) (fun _ => mass_nonneg _) (fun _ => mass_nonneg _) fun x _ => ?_
  rw [pj, pj, at_onDB, at_onDB, at_query]
  rcases slot_cases L f x i with k | ⟨c, g, k⟩ <;> rw [k]
  · exact le_add_of_nonneg_right (by positivity)
  · have r := ((u.mono hm).at x).rest c
    have g₁ := gate_gain L h hρ r
    have g₂ := gate_gain L h hρ ((r.cell (gate L c)).adds {i} fun _ => g)
    rw [pj_adds, mass_adds, mass_adds, mass_G] at g₂
    have := mul_le_mul_of_nonneg_right (root_two ρ) (Real.sqrt_nonneg (mass (at_ x φ)))
    unfold pj at g₁ g₂; linarith
theorem steady_query (h : Steady Z n ρ) (hρ : 0 ≤ ρ) (u : Within m φ) (l : Finset (Fin S.K)) (f : S.X → Code C T Y R S.V)
    (hm : m + l.card ≤ n) : √(mass (pj Z (query L l f *ᵥ φ))) ≤ √(mass (pj Z φ)) + l.card * (6 * √ρ) * √(mass φ) := by
  induction l using Finset.induction_on with
  | empty => rw [query_empty]; simp
  | insert i l hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hm ⊢
    have a := steady_slot L h hρ (u.query L l f) (by omega) i f
    rw [mass_query] at a
    rw [query_insert L l f φ hi]
    have := ih (by omega)
    push_cast; linarith
theorem settle_gain (h : Steady Z n ρ) (hρ : 0 ≤ ρ) (r : Rest c (size · ≤ n) φ) :
    √(∑ v, mass (pj Z (J S c v *ᵥ φ))) ≤ √(mass (pj Z φ)) + √ρ * √(mass φ) := by
  set ψ := pj (¬ Z ·) φ
  have a : ∑ v, mass (pj Z (J S c v *ᵥ ψ)) ≤ ρ * mass φ := by
    have e₁ (y) : pj Z (J S c (.inl y) *ᵥ ψ) = 0 := part_zero fun z k => by
      rw [J_inl, show ψ z = 0 from not_out Z φ z k, ite_self]
    have e₂ (y) : pj Z (J S c (.inr y) *ᵥ ψ) = pj (Flips Z n c) (J S c (.inr y) *ᵥ ψ) := flips_eq fun z hz => by
      have x : ψ (put z c none) ≠ 0 := fun x => hz (by rw [J_inr, x, zero_div, ite_self])
      exact ⟨(pj_ne x).1, by simpa using r _ (pj_ne x).2⟩
    simp only [Fintype.sum_sum_type, e₁, e₂, mass_zero, Finset.sum_const_zero, zero_add]
    exact (fill_le ψ (h.small hρ c)).trans (mul_le_mul_of_nonneg_left (mass_pj_le _ _) hρ)
  have d : ∑ v, mass (pj Z (J S c v *ᵥ pj Z φ)) ≤ mass (pj Z φ) :=
    (Finset.sum_le_sum fun v _ => mass_pj_le Z _).trans (mass_J _).le
  conv_lhs => rw [part_split Z φ]; simp only [mulVec_add, pj_add]
  exact (sqrt_sum_mass_add_le (S := regs S C Y) _ _ _).trans (add_le_add (Real.sqrt_le_sqrt d) (root_le hρ a))
theorem steady_look (h : Steady Z n ρ) (hρ : 0 ≤ ρ) (u : Within m φ) (hm : m ≤ n) (c : C) :
    √(∑ v, mass (pj Z (look L c v *ᵥ φ))) ≤ √(mass (pj Z φ)) + 6 * √ρ * √(mass φ) := by
  have r := (u.mono hm).rest c
  have g₁ := gate_gain L h hρ r
  have g₂ := settle_gain h hρ (r.cell (gate L c))
  rw [mass_G] at g₂
  have := mul_le_mul_of_nonneg_right (root_two ρ) (Real.sqrt_nonneg (mass φ))
  have : 0 ≤ √ρ * √(mass φ) := by positivity
  simp only [look_eq, ← mulVec_mulVec]; linarith
/-- A measured label adds no weight to sets that, at the true label, lie inside `Z`. -/
theorem label_le [Fintype ι] (lab : DB C Y → ι) (Z' : ι → DB C Y → Prop) (h : ∀ D, Z' (lab D) D → Z D) (φ : (regs S C Y).Basis → ℂ) :
    ∑ v, mass (pj (Z' v) (pj (lab · = v) φ)) ≤ mass (pj Z φ) := by
  rw [← sum_mass_pj lab (pj Z φ)]
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun z _ => ?_
  simp only [pj_apply]
  by_cases e : lab (db z) = v
  · subst e
    by_cases bad : Z' (lab (db z)) (db z)
    · simp [bad, h _ bad]
    · simp [bad]
  · simp [e]
end Glaze.Game.Quantum.Databases.Proof
