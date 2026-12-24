import Gyre.Unfiltered.Proof.Base2
open Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Mass
open Classical Finset
open scoped ENNReal

variable {α β X Y ι : Type}

theorem count_inj [Finite Y] {p : X → Prop} {r : Y → Prop} (f : X → Y) (hf : ∀ x, p x → r (f x))
    (hi : ∀ x x', p x → p x' → f x = f x' → x = x') : Nat.card {x // p x} ≤ Nat.card {y // r y} :=
  Nat.card_le_card_of_injective (fun x : {x // p x} => (⟨f x.1, hf x.1 x.2⟩ : {y // r y})) fun x x' h =>
    Subtype.ext (hi x.1 x'.1 x.2 x'.2 (congrArg Subtype.val h))

theorem count_lt {p : X → Prop} {m : ℕ} (f : X → ℕ) (hf : ∀ x, p x → f x < m)
    (hi : ∀ x x', p x → p x' → f x = f x' → x = x') : Nat.card {x // p x} ≤ m := by
  have h := Nat.card_le_card_of_injective (fun x : {x // p x} => (⟨f x.1, hf x.1 x.2⟩ : Fin m)) fun x x' h =>
    Subtype.ext (hi x.1 x'.1 x.2 x'.2 (congrArg Fin.val h))
  rwa [Nat.card_fin] at h

theorem count_eq [Fintype X] (p : X → Prop) : Nat.card {x // p x} = (univ.filter p).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem count_fibres [Finite X] [Finite Y] {p : X → Prop} {r : Y → Prop} {m : ℕ} (f : X → Y)
    (hf : ∀ x, p x → r (f x)) (hm : ∀ y, Nat.card {x // f x = y} ≤ m) :
    Nat.card {x // p x} ≤ m * Nat.card {y // r y} := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  rw [count_eq, count_eq]
  refine card_le_mul_card_image_of_maps_to (f := f) (fun x hx => ?_) m fun y _ => ?_
  · exact mem_filter.2 ⟨mem_univ _, hf x (mem_filter.1 hx).2⟩
  · refine le_trans (card_le_card fun x hx => ?_) ((count_eq fun x => f x = y) ▸ hm y)
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩

theorem count_pi {n m : ℕ} {p : Fin n → X → Prop} (h : ∀ i, Nat.card {x // p i x} ≤ m) :
    Nat.card {v : Fin n → X // ∀ i, p i (v i)} ≤ m ^ n := by
  rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := p)), Nat.card_pi]
  simpa using prod_le_pow_card univ (fun i => Nat.card {x // p i x}) m fun i _ => h i

theorem count_kernel [AddGroup X] [Finite X] [AddGroup Y] (f : X → Y) (hf : ∀ x x', f (x - x') = f x - f x') (y : Y) :
    Nat.card {x // f x = y} ≤ Nat.card {x // f x = 0} := by
  by_cases h : ∃ x₀, f x₀ = y
  · obtain ⟨x₀, h₀⟩ := h
    exact count_inj (· - x₀) (fun x hx => by rw [hf, hx, h₀, sub_self]) fun x x' _ _ h => sub_left_injective h
  · have : IsEmpty {x // f x = y} := ⟨fun x => h ⟨x.1, x.2⟩⟩
    simp

theorem prob_pure (b : Bool) (T : Table) : prob (pure b) T = if b then 1 else 0 := by
  cases b <;> simp [prob, law, PMF.pure_apply]

theorem prob_bind_le_const {p : P α} {f : α → P Bool} {m : ℝ≥0∞} (h : ∀ a T, prob (f a) T ≤ m) (T : Table) :
    prob (p >>= f) T ≤ m := by
  rw [prob_bind]
  calc ∑' r, run p T r * prob (f r.1) r.2 ≤ ∑' r, run p T r * m :=
        ENNReal.tsum_le_tsum fun r => by gcongr; exact h _ _
    _ = m := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem prob_count [Fintype β] [Nonempty β] (f : β → Bool) (T : Table) :
    prob (unif β >>= fun b => pure (f b)) T = (Nat.card {b // f b = true} : ℝ≥0∞) * (Nat.card β : ℝ≥0∞)⁻¹ := by
  rw [prob_unif_bind, count_eq, Nat.card_eq_fintype_card, tsum_fintype]
  simp only [prob_pure, PMF.uniformOfFintype_apply]
  rw [← mul_sum, sum_boole, mul_comm]
  congr!

end Gyre.Unfiltered.Mass
