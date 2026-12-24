import Aggregate.Circuit.Proof.Chi.Ring
import Aggregate.Inner.Statement.Count
import Aggregate.Outer.Proof.Opening.Frame
open Aggregate.Circuit Compressed

open Finset Polynomial

namespace Aggregate.Iop.Inner

section Switch
variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E]

theorem xi_eq (ch : E × E) : ∀ i < 64,
    xi ch i = ch.1 ^ (2 ^ min i 32 - 1) * (ch.2 ^ 2 ^ 32) ^ (2 ^ (i - 32) - 1)
  | 0, _ => by simp [xi]
  | i + 1, h => by
    rw [xi, xi_eq ch i (by omega)]
    rcases Nat.lt_or_ge i 32 with hi | hi
    · have hp : 0 < 2 ^ i := by positivity
      rw [if_pos (Nat.div_eq_of_lt hi), min_eq_left hi.le, min_eq_left (by omega : i + 1 ≤ 32),
        show i - 32 = 0 by omega, show i + 1 - 32 = 0 by omega,
        show 2 ^ (i + 1) - 1 = (2 ^ i - 1) + 2 ^ i by rw [pow_succ]; omega, pow_add]
      ring
    · have hp : 0 < 2 ^ (i - 32) := by positivity
      rw [if_neg (by omega), min_eq_right hi, min_eq_right (by omega : 32 ≤ i + 1),
        show i + 1 - 32 = (i - 32) + 1 by omega,
        show 2 ^ (i - 32 + 1) - 1 = (2 ^ (i - 32) - 1) + 2 ^ (i - 32) by rw [pow_succ]; omega,
        pow_add, ← pow_mul ch.2 (2 ^ 32) (2 ^ (i - 32)), ← pow_add 2 32 (i - 32),
        show 32 + (i - 32) = i by omega, mul_assoc]

variable [CharP E 2]

theorem prod_bitsOf (mu : ℕ) (a : ℕ → E) (y : ℕ) :
    ∏ k ∈ range mu, (1 + a k + bitsOf y k) = eqv mu a y := by
  refine prod_congr rfl fun k _ => ?_
  rw [bitsOf]
  split_ifs
  · rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  · rw [add_zero]

theorem eqv_frob (mu : ℕ) (a : ℕ → E) (y i : ℕ) :
    eqv mu (fun k => a k ^ 2 ^ i) y = eqv mu a y ^ 2 ^ i := by
  rw [eqv, eqv, ← prod_pow]
  refine prod_congr rfl fun k _ => ?_
  split_ifs
  · rfl
  · rw [add_pow_char_pow, one_pow]

variable (β : Module.Basis (Fin 64) (ZMod 2) K)

noncomputable def trueSlice (mu : ℕ) (W : ℕ → K) (rp : ℕ → E) (z : Fin 64) : E :=
  ∑ y ∈ range (2 ^ mu), eqv mu rp y * if bit β (W y) z = 1 then 1 else 0

omit [CharP E 2] in
theorem map_word_bits (w : K) : algebraMap K E w =
    ∑ z : Fin 64, algebraMap K E (β z) * if bit β w z = 1 then 1 else 0 := by
  conv_lhs => rw [← β.sum_repr w, map_sum]
  refine sum_congr rfl fun z _ => ?_
  have : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases this (β.repr w z) with h | h <;> simp [bit, h]

theorem value_eq_target (mu : ℕ) (W : ℕ → K) (rp : ℕ → E) (ch : E × E) :
    ∑ y ∈ range (2 ^ mu), switchWeight mu ch rp (bitsOf y) * algebraMap K E (W y) =
      switchTarget β ch (trueSlice β mu W rp) := by
  simp only [switchWeight, switchTarget, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [trueSlice, sum_pow_char_pow, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_bitsOf mu (fun k => rp k ^ 2 ^ i) y, eqv_frob, map_word_bits β (W y), mul_sum]
  refine sum_congr rfl fun z _ => ?_
  split_ifs <;> simp [mul_comm, mul_left_comm, mul_assoc]

end Switch

theorem switchTarget_collide {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E]
    [Fintype E] [CharP E 2] (β : Module.Basis (Fin 64) (ZMod 2) K) {s s' : Fin 64 → E}
    (h : s ≠ s') : chance {ch : E × E | switchTarget β ch s = switchTarget β ch s'} ≤
      (2 ^ 32 + 2 ^ 31 - 2) / Fintype.card E := by
  classical
  let _ : Algebra (ZMod 2) E := ZMod.algebra E 2
  have : IsScalarTower (ZMod 2) K E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hind : LinearIndependent (ZMod 2) fun z => algebraMap K E (β z) :=
    β.linearIndependent.map' (IsScalarTower.toAlgHom (ZMod 2) K E).toLinearMap
      (LinearMap.ker_eq_bot.2 (algebraMap K E).injective)
  have hne : (fun z => s z + s' z) ≠ 0 := fun h0 =>
    h (funext fun z => CharTwo.add_eq_zero.1 (congrFun h0 z))
  obtain ⟨i0, hi0⟩ := RingSwitch.exists_twisted_sum_ne_zero _ hind _ hne
  have hcard := RingSwitch.card_pairs_le 32 64 (by norm_num)
    (fun i : Fin 64 => ∑ z, algebraMap K E (β z) * (s z + s' z) ^ 2 ^ (i : ℕ)) i0 hi0
  have hle : {ch : E × E | switchTarget β ch s = switchTarget β ch s'}.ncard ≤
      (2 ^ 32 + 2 ^ (32 - 1) - 2) * Fintype.card E := by
    refine le_trans ?_ hcard
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun ch hch => ?_)
    have h1 : switchTarget β ch s + switchTarget β ch s' = 0 := CharTwo.add_eq_zero.2 hch
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    rw [← h1, switchTarget, switchTarget, ← sum_add_distrib, sum_range]
    refine sum_congr rfl fun i _ => ?_
    rw [← xi_eq ch i i.2, ← mul_add, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun z _ => by rw [add_pow_char_pow, mul_add]
  refine (chance_pairs _ hle).trans (le_of_eq ?_)
  have hq : (Fintype.card E : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  field_simp
  norm_num

theorem chance_le_of_lines {E : Type} [Fintype E] [Nonempty E] {m : ℕ} (t₀ : Fin m)
    (S : Set (Fin m → E)) {a : ℚ} (ha : 0 ≤ a)
    (h : ∀ η : Fin m → E, chance {x : E | Function.update η t₀ x ∈ S} ≤ a) : chance S ≤ a := by
  classical
  let e := Equiv.piSplitAt t₀ fun _ : Fin m => E
  have h1 := OpFrame.chance_fst_le (A := E) (B := {j // j ≠ t₀} → E)
    (fun r => {x | e.symm (x, r) ∈ S}) ha fun r => by
      have := h (e.symm (Classical.arbitrary E, r))
      refine le_trans (chance_mono fun x hx => ?_) this
      have hx' : e.symm (x, r) ∈ S := hx
      have : Function.update (e.symm (Classical.arbitrary E, r)) t₀ x = e.symm (x, r) := by
        funext j
        by_cases hj : j = t₀
        · subst hj; simp [e, Equiv.piSplitAt]
        · simp [e, Equiv.piSplitAt, hj]
      simpa [this] using hx'
  refine le_trans (OpFrame.chance_le_of_injOn e (fun η hη => ?_) e.injective.injOn
    (Fintype.card_congr e)) h1
  simpa using hη

theorem chance_roots {E : Type} [Field E] [Fintype E] (p : E[X]) (hp : p ≠ 0) {d : ℕ}
    (hd : p.natDegree ≤ d) : chance {x : E | p.eval x = 0} ≤ d / Fintype.card E := by
  classical
  have h : {x : E | p.eval x = 0}.ncard ≤ d := by
    rw [show {x : E | p.eval x = 0} = ↑p.roots.toFinset by ext x; simp [hp], Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' p).trans hd)
  rw [OpFrame.chance_eq]
  gcongr

theorem exponent_units {E : Type} [Field E] [Fintype E] {m w : ℕ} (Δ : Fin m → ℤ) (hΔ : Δ ≠ 0)
    (hw : ∀ t, |Δ t| < w) :
    chance {η : Fin m → E | (∀ t, η t ≠ 0) ∧ ∏ t, η t ^ Δ t = 1} ≤ w / Fintype.card E := by
  classical
  obtain ⟨t₀, ht₀⟩ := Function.ne_iff.1 hΔ
  have ht₀' : Δ t₀ ≠ 0 := ht₀
  refine chance_le_of_lines t₀ _ (by positivity) fun η => ?_
  set c : E := ∏ t ∈ univ.erase t₀, η t ^ Δ t with hc
  have hpos : 0 < (Δ t₀).natAbs := Int.natAbs_pos.2 ht₀'
  have hlt : (Δ t₀).natAbs ≤ w := by have := hw t₀; rw [Int.abs_eq_natAbs] at this; omega
  let v : E := if 0 ≤ Δ t₀ then c⁻¹ else c
  refine le_trans (chance_mono fun x hx => ?_)
    (chance_roots (X ^ (Δ t₀).natAbs - C v) (X_pow_sub_C_ne_zero hpos v)
      (natDegree_X_pow_sub_C.le.trans hlt))
  obtain ⟨h0, h1⟩ := hx
  have hx0 : x ≠ 0 := by simpa using h0 t₀
  rw [← mul_prod_erase univ _ (mem_univ t₀), Function.update_self,
    prod_congr rfl (g := fun t => η t ^ Δ t) fun t ht => by
      rw [Function.update_of_ne (ne_of_mem_erase ht)], ← hc] at h1
  simp only [Set.mem_ofPred_eq, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero, v]
  split_ifs with hs
  · rw [← zpow_natCast, Int.natAbs_of_nonneg hs]
    exact eq_inv_of_mul_eq_one_left h1
  · rw [← zpow_natCast, Int.ofNat_natAbs_of_nonpos (by omega), zpow_neg]
    exact (eq_inv_of_mul_eq_one_right h1).symm

theorem exponent_sound : ExponentStmt := by
  intro E _ _ m w
  classical
  refine ⟨fun Δ h hw => exponent_units Δ h hw, fun A B hAB hw => ?_⟩
  have hΔ : (fun t => (A t : ℤ) - B t) ≠ 0 := by
    intro h
    exact hAB (funext fun t => by have := congrFun h t; simp only [Pi.zero_apply] at this; omega)
  have h1 := exponent_units (E := E) _ hΔ hw
  have h2 : chance {η : Fin m → E | ∃ t, η t = 0} ≤ m / Fintype.card E := by
    have := chance_le_card_mul (univ : Finset (Fin m)) (fun t => {η : Fin m → E | η t = 0})
      (B := {η : Fin m → E | ∃ t, η t = 0}) (p := (1 : ℕ) / Fintype.card E)
      (fun η ⟨t, ht⟩ => ⟨t, mem_univ t, ht⟩) fun t _ =>
        chance_le_of_lines t _ (by positivity) fun η => by
          simpa using chance_roots (X : E[X]) X_ne_zero natDegree_X_le
    simpa [div_eq_mul_inv] using this
  refine le_trans (chance_mono fun η hη => ?_)
    ((chance_union_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (add_div _ _ _).symm)))
  by_cases h0 : ∃ t, η t = 0
  · exact Or.inr h0
  · push Not at h0
    refine Or.inl ⟨h0, ?_⟩
    have hη' : ∏ t, η t ^ A t = ∏ t, η t ^ B t := hη
    simp only [zpow_sub₀ (h0 _), zpow_natCast, prod_div_distrib]
    rw [hη', div_self (prod_ne_zero_iff.2 fun t _ => pow_ne_zero _ (h0 t))]

end Aggregate.Iop.Inner
