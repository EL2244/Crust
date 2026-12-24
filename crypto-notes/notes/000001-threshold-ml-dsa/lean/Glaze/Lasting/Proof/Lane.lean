import Glaze.Lasting.Proof.LanePlace
import Moulin.Statement.Field

/-! # The chance that a lane misses an error -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Lasting

open Finset
open scoped Classical

/-- If at most `c` values of one part meet an event, whatever the other parts are, its chance is at most `c` over the
number of values. -/
theorem chance_le_of_update {α Y : Type} [Fintype α] [Fintype Y] [Nonempty α] [Nonempty Y] (put : α → Y → α) (get : α → Y)
    (h1 : ∀ a y, put (put a y) (get a) = a) (h2 : ∀ a y, get (put a y) = y) (E : α → Prop) (c : ℕ)
    (h : ∀ a, ∃ t : Finset Y, t.card ≤ c ∧ ∀ y, E (put a y) → y ∈ t) : chance E ≤ c / Fintype.card Y := by
  let Ψ : α × Y → α × Y := fun x => (put x.1 x.2, get x.1)
  have hΨ : Function.Involutive Ψ := fun x => Prod.ext (h1 _ _) (h2 _ _)
  have e := (hΨ.bijective.sum_comp fun x : α × Y => if E x.1 then 1 else 0 : _ = (_ : ℕ))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  have e1 : ∑ a : α, ∑ _y : Y, (if E a then 1 else 0) = (univ.filter E).card * Fintype.card Y := by
    simp only [sum_const, card_univ, smul_eq_mul, ← mul_sum, card_filter, mul_comm]
  have e2 : ∑ a : α, ∑ y : Y, (if E (put a y) then 1 else 0) ≤ c * Fintype.card α := by
    refine (sum_le_card_nsmul _ _ c fun a _ => ?_).trans (by simp [mul_comm])
    obtain ⟨t, ht, h'⟩ := h a
    rw [← card_filter]
    exact (card_le_card fun y hy => h' y (mem_filter.1 hy).2).trans ht
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  unfold chance
  rw [div_le_div_iff₀ hα hY]
  exact_mod_cast (e1.symm.trans e.symm).trans_le e2

theorem chance_mono {α : Type} [Fintype α] {E E' : α → Prop} (h : ∀ a, E a → E' a) : chance E ≤ chance E' := by
  unfold chance
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun a ha => mem_filter.2 ⟨mem_univ _, h a (mem_filter.1 ha).2⟩

theorem chance_forall {α : Type} [Fintype α] {L : ℕ} (E : Fin L → α → Prop) :
    chance (fun x : Fin L → α => ∀ l, E l (x l)) = ∏ l, chance (E l) := by
  unfold chance
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    ← Nat.cast_prod, ← Fintype.card_piFinset]
  congr 3
  ext x
  simp

theorem lane_chance {p ns nm np no : ℕ} [Fact p.Prime] (κ : Coin p ns nm np no) {ν : ZMod p} (hν : ¬ IsSquare ν)
    (e : Fin ns ⊕ Fin no → ZMod p) (δ : ZMod p) (he : e ≠ 0) :
    chance (fun ρ : Draw p ns no => ∑ j, κ.ψ ν ρ j * e j = δ) ≤ 2 / ((p : ℝ) - 1) := by
  have hp := (Fact.out : p.Prime).two_le
  have hν0 := ne_zero_of_not_isSquare hν
  by_cases hs : ∃ i, e (.inl i) ≠ 0
  · obtain ⟨i, hi⟩ := hs
    have := chance_le_of_update (α := Draw p ns no) (fun ρ y => (ρ.1, Function.update ρ.2 i y)) (fun ρ => ρ.2 i)
      (fun ρ y => by simp) (fun ρ y => by simp) (fun ρ => ∑ j, κ.ψ ν ρ j * e j = δ) 2 fun ρ => ?_
    · rwa [ZMod.card_units, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_ofNat] at this
    have hw : κ.w ν ρ (.inl i) ≠ 0 := by
      unfold Coin.w spareWeight
      split_ifs
      · exact hν0
      · exact one_ne_zero
    have split : ∀ y : (ZMod p)ˣ, ∑ j, κ.ψ ν (ρ.1, Function.update ρ.2 i y) j * e j =
        κ.w ν ρ (.inl i) * (y : ZMod p) ^ 2 * e (.inl i) + ∑ j ∈ univ.erase (.inl i), κ.ψ ν ρ j * e j := fun y => by
      rw [← add_sum_erase _ _ (mem_univ (Sum.inl i))]
      congr 1
      · change κ.w ν ρ (.inl i) * ((Function.update ρ.2 i y i : (ZMod p)ˣ) : ZMod p) ^ 2 * _ = _
        rw [Function.update_self]
      · refine sum_congr rfl fun j hj => ?_
        rcases j with i' | o
        · change κ.w ν ρ (.inl i') * ((Function.update ρ.2 i y i' : (ZMod p)ˣ) : ZMod p) ^ 2 * _ = _
          rw [Function.update_of_ne fun h => (mem_erase.1 hj).1 (congrArg _ h)]
          rfl
        · rfl
    by_cases h0 : ∃ y₀ : (ZMod p)ˣ, ∑ j, κ.ψ ν (ρ.1, Function.update ρ.2 i y₀) j * e j = δ
    swap
    · exact ⟨∅, Nat.zero_le _, fun y hy => absurd ⟨y, hy⟩ h0⟩
    obtain ⟨y₀, h0⟩ := h0
    refine ⟨{y₀, -y₀}, card_le_two, fun y hy => ?_⟩
    have e1 := hy.trans h0.symm
    rw [split, split, add_left_inj, mul_left_inj' hi, mul_right_inj' hw, sq_eq_sq_iff_eq_or_eq_neg] at e1
    rw [mem_insert, mem_singleton]
    exact e1.imp Units.ext fun h => Units.ext (by rw [h, Units.val_neg])
  · push Not at hs
    obtain ⟨o, ho⟩ : ∃ o, e (.inr o) ≠ 0 := by
      by_contra hn
      push Not at hn
      exact he (funext fun j => by rcases j with i | o; exacts [hs i, hn o])
    have h1 := chance_le_of_update (α := Draw p ns no) (fun ρ y => (Function.update ρ.1 o y, ρ.2)) (fun ρ => ρ.1 o)
      (fun ρ y => by simp) (fun ρ y => by simp)
      (fun ρ => ∑ o, ρ.1 o * e (.inr o) = δ ∨ ∑ o, ρ.1 o * e (.inr o) = δ / ν) 2 fun ρ => ?_
    · refine (chance_mono fun ρ hρ => ?_).trans (h1.trans ?_)
      · rw [Fintype.sum_sum_type, sum_eq_zero fun i _ => by rw [hs i, mul_zero], zero_add] at hρ
        simp only [Coin.ψ, mul_assoc, ← mul_sum] at hρ
        unfold Coin.scale at hρ
        split_ifs at hρ
        · exact .inr (by rw [← hρ, mul_div_cancel_left₀ _ hν0])
        · exact .inl (by rwa [one_mul] at hρ)
      · have : (2 : ℝ) ≤ p := by exact_mod_cast hp
        rw [ZMod.card, Nat.cast_ofNat]
        exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    have split : ∀ y : ZMod p, ∑ o', Function.update ρ.1 o y o' * e (.inr o') =
        y * e (.inr o) + ∑ o' ∈ univ.erase o, ρ.1 o' * e (.inr o') := fun y => by
      rw [← add_sum_erase _ _ (mem_univ o), Function.update_self]
      exact congrArg _ (sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.1 hj).1])
    refine ⟨{(δ - ∑ o' ∈ univ.erase o, ρ.1 o' * e (.inr o')) / e (.inr o),
      (δ / ν - ∑ o' ∈ univ.erase o, ρ.1 o' * e (.inr o')) / e (.inr o)}, card_le_two, fun y this => ?_⟩
    simp only [split] at this
    rw [mem_insert, mem_singleton, eq_div_iff ho, eq_div_iff ho, eq_sub_iff_add_eq, eq_sub_iff_add_eq]
    exact this

theorem laneClaim : LaneClaim := fun _ _ _ _ _ _ κ _ hν hn =>
  ⟨fun ρ => ⟨κ.place_injective ρ hν, κ.place_lt ρ hν hn, κ.w_mul_sc ρ hν⟩,
    fun ρ a b sp u ss t => κ.gap ρ hν hn a b sp u ss t, fun e δ he => lane_chance κ hν e δ he⟩

theorem seven_no_square : ¬ IsSquare (7 : Moulin.Fp) := by
  rw [ZMod.euler_criterion _ (by decide)]
  show ¬ (7 : ZMod 16476570255361) ^ 8238285127680 = 1
  reduce_mod_char
  decide

set_option exponentiation.threshold 500 in
theorem lanesClaim : LanesClaim := by
  refine ⟨fun p ns nm np no L _ κ ν hν e δ he => ?_, Moulin.prime_P, seven_no_square, ?_⟩
  · rw [chance_forall fun l (ρ : Draw p ns no) => ∑ j, κ.ψ ν ρ j * e j = δ l]
    refine (prod_le_prod₀ (fun l _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      fun l _ => lane_chance κ hν e (δ l) he).trans (by rw [prod_const, card_univ, Fintype.card_fin])
  · refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-214.5 : ℝ)), ← Real.rpow_mul (by norm_num),
      show (-214.5 : ℝ) * (2 : ℕ) = -(429 : ℕ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num

end Glaze.Lasting

end
