import Graupel.Keygen.Quantum.Proof.Ideal.Plan
/-! # Streams that are drawn whole, and the best item on a table -/
noncomputable section
namespace Graupel.Keygen.Quantum.Ideal
open Classical Finset Function Common Whole
open Checks (P')
open scoped ENNReal

/-- A finite class of points may be drawn before a run. -/
theorem fill {Z C Y : Type} {V : Z → Type} {_ : DecidableEq Z} [Fintype C] [DecidableEq C] [Fintype Y] [Nonempty Y] {e : C → Z} (inj : Injective e)
    (m : (c : C) → Y → V (e c)) (t : Tab V) (free : ∀ c, t (e c) = none) :
    ∃ T : (C → Y) → Tab V, (∀ g c, T g (e c) = some (m c (g c))) ∧ (∀ g z, (∀ c, e c ≠ z) → T g z = t z) ∧
      ∀ f : Tab V → ℝ≥0∞, (∀ t c, t (e c) = none → f t = mean (unif Y) fun a => f (update t (e c) (some (m c a)))) →
        f t = mean (unif (C → Y)) fun g => f (T g) := by
  let put (s : Finset C) (g : C → Y) : Tab V := fun z =>
    if h : ∃ c ∈ s, e c = z then some (h.choose_spec.2 ▸ m h.choose (g h.choose)) else t z
  have full (s g c) (hc : c ∈ s) : put s g (e c) = some (m c (g c)) := by
    have key : ∀ c' (h : e c' = e c), (h ▸ m c' (g c') : V (e c)) = m c (g c) := fun c' h => by cases inj h; rfl
    exact (dif_pos ⟨c, hc, rfl⟩).trans (congrArg some (key _ _))
  have off (s g z) (h : ∀ c ∈ s, e c ≠ z) : put s g z = t z := dif_neg fun ⟨c, hc, e⟩ => h c hc e
  refine ⟨put univ, fun g c => full _ g c (mem_univ c), fun g z h => off _ g z fun c _ => h c, fun f early => ?_⟩
  suffices ∀ s : Finset C, f t = mean (unif (C → Y)) fun g => f (put s g) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have nil (g) : put ∅ g = t := funext fun z => off _ g z (by simp)
    simp only [nil, mean_const]
  | insert c s hc ih =>
    rw [ih, Whole.Items.mean_redraw c fun g => f (put (insert c s) g)]
    refine mean_congr _ fun g _ => ?_
    have none : put s g (e c) = none := (off s g _ fun c' h' e' => hc (by rw [← inj e']; exact h')).trans (free c)
    rw [early _ c none]
    refine mean_congr _ fun a _ => congrArg f (funext fun z => ?_)
    by_cases hz : z = e c
    · subst hz
      rw [update_self, full _ _ c (mem_insert_self ..), update_self]
    · rw [update_of_ne hz]
      by_cases h : ∃ c' ∈ s, e c' = z
      · obtain ⟨c', h', rfl⟩ := h
        rw [full _ _ c' h', full _ _ c' (mem_insert_of_mem h'), update_of_ne fun e' : c' = c => hc (e' ▸ h')]
      · rw [off _ _ z fun c' h' e' => h ⟨c', h', e'⟩, off _ _ z fun c' h' e' =>
          (mem_insert.1 h').elim (fun e'' : c' = c => hz (by rw [← e', e''])) fun h'' => h ⟨c', h'', e'⟩]

set_option exponentiation.threshold 600 in
theorem many_coins : 2 ^ 512 ≤ Fintype.card Coin := by
  have card (p : ℕ) [NeZero p] : Fintype.card (Fin 4 → Fin 3 → ZMod p) = p ^ 12 := by simp [← pow_mul]
  have : Fintype.card Coin = P' ^ 12 := card Moulin.P
  rw [this]
  calc 2 ^ 512 ≤ 2 ^ (43 * 12) := Nat.pow_le_pow_right two_pos (by norm_num)
    _ = (2 ^ 43) ^ 12 := pow_mul ..
    _ ≤ _ := Nat.pow_le_pow_left (by norm_num [P']) 12
theorem mean_rows {C V : Type} {_ : Fintype (C → V)} {_ : Nonempty (C → V)} {_ : Fintype (Unit × C → V)} {_ : Nonempty (Unit × C → V)}
    (f : (C → V) → ℝ≥0∞) : mean (unif (Unit × C → V)) (fun g => f fun c => g ((), c)) = mean (unif (C → V)) f := by
  let e : (Unit × C → V) ≃ (C → V) := ⟨fun g c => g ((), c), fun g x => g x.2, fun _ => rfl, fun _ => rfl⟩
  unfold mean; simp only [unif, PMF.uniformOfFintype_apply, Fintype.card_congr e]
  exact e.tsum_eq fun a => (Fintype.card (C → V) : ℝ≥0∞)⁻¹ * f a
set_option exponentiation.threshold 600 in
/-- On almost all tables no item meets many more bad coins than its share. -/
theorem Items.best {V : Type} [Fintype V] [Nonempty V] {s : ℝ≥0∞} (I : Items V s) : ∃ β : (Coin → V) → ℝ≥0∞,
    (∀ g y, mean (unif Coin) (fun c => ind (I.bad y (g c))) ≤ β g) ∧ mean (unif (Coin → V)) β ≤ s + .ofReal (1 / 2 ^ 230) := by
  let := I.fin; let := I.some
  choose top most using fun g : Coin → V => Whole.Items.exists_best (unif Coin) fun y c => I.bad y (g c)
  refine ⟨_, most, ?_⟩
  let row (g : Unit × Coin → V) (c : Coin) := g ((), c)
  have use := Coins.use Unit Coin V I.Y I.bad (fun g => .pure ((), top (row g))) (Fintype.card_unique.trans_le Nat.one_le_two_pow) I.few many_coins
  rw [← mean_rows]
  refine le_trans (le_of_eq ?_) (use.trans (add_le_add_left ?_ _))
  · simp only [Coins.luck, mean_pure]; rfl
  · simp only [Coins.fair, mean_pure]
    exact mean_le _ fun g _ => I.rare _

/-! ## Sizes of types -/
/-- The type is finite and has at most 2 ^ n members. -/
def Few (Y : Type) (n : ℕ) : Prop := Finite Y ∧ Nat.card Y ≤ 2 ^ n
namespace Few
variable {A B : Type} {a b : ℕ}
theorem mono (h : Few A a) (l : a ≤ b) : Few A b := ⟨h.1, h.2.trans (Nat.pow_le_pow_right two_pos l)⟩
theorem equiv (e : A ≃ B) (h : Few A a) : Few B a := ⟨e.finite_iff.1 h.1, Nat.card_congr e ▸ h.2⟩
theorem fin {n : ℕ} (h : n ≤ 2 ^ a) : Few (Fin n) a := ⟨inferInstance, (Nat.card_fin n).trans_le h⟩
theorem zmod {M : ℕ} [NeZero M] (h : M ≤ 2 ^ a) : Few (ZMod M) a := ⟨inferInstance, (Nat.card_zmod M).trans_le h⟩
theorem fn (h : Few A a) (h' : Few B b) : Few (A → B) (b * 2 ^ a) := by
  have := h.1; have := h'.1
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_fun, pow_mul]
  exact (Nat.pow_le_pow_left h'.2 _).trans (Nat.pow_le_pow_right (by positivity) h.2)
theorem pair (h : Few A a) (h' : Few B b) : Few (A × B) (a + b) := by
  have := h.1; have := h'.1
  exact ⟨inferInstance, by rw [Nat.card_prod, pow_add]; exact Nat.mul_le_mul h.2 h'.2⟩
theorem either (h : Few A a) (h' : Few B a) : Few (A ⊕ B) (a + 1) := by
  have := h.1; have := h'.1; have := h.2; have := h'.2
  exact ⟨inferInstance, by rw [Nat.card_sum, pow_succ]; omega⟩
theorem cases {C : A → Type} (h : Few A a) (h' : ∀ i, Few (C i) b) : Few ((i : A) × C i) (a + b) := by
  have := h.1; have : ∀ i, Finite (C i) := fun i => (h' i).1; let := Fintype.ofFinite A
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_sigma, pow_add]
  refine (sum_le_card_nsmul _ _ _ fun i _ => (h' i).2).trans ?_
  rw [card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  exact Nat.mul_le_mul_right _ h.2
theorem real {_ : Fintype A} (h : Few A a) (l : a ≤ 2 ^ 47) : (Fintype.card A : ℝ) ≤ 2 ^ (2 ^ 47 : ℝ) := by
  calc (Fintype.card A : ℝ) ≤ 2 ^ a := by rw [← Nat.card_eq_fintype_card]; exact_mod_cast h.2
    _ = 2 ^ (a : ℝ) := (Real.rpow_natCast ..).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast l)
end Few
attribute [irreducible] Few
theorem prime_le : ∀ l, Checks.prime l ≤ 2 ^ 30 := by decide +kernel
end Graupel.Keygen.Quantum.Ideal
