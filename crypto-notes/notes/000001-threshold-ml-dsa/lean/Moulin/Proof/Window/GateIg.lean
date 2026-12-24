import Moulin.Proof.Window.GateA
import Moulin.Proof.Window.GateSum

open scoped ENNReal BigOperators Classical
open Finset

namespace Moulin.Proof.Window

variable {τ : Ty} (P : Par τ) (k : Cst)

noncomputable def Ig (l : ZMod τ.Pm) (Y : ℤ) : ℝ :=
  (∑ w : Fin 4 → Fin (2 ^ 31), ∑ d : Fin 11 → Fin 2, ∑ t : Fin 3,
    piI k d t * (if P.Adm l ((Y + 2 ^ 31 * eDT d t + nOf w : ℤ) : ZMod τ.Pm) then 1 else 0)) / hU ^ 4

noncomputable def Qz (z : ℤ) : ℝ :=
  (∑ w : Fin 4 → Fin (2 ^ 31), if (2 : ℤ) ^ 31 ∣ z - nOf w ∧ 0 ≤ z - nOf w ∧ z - nOf w < 3 * 2 ^ 42 then
    Real.exp (k.lam * (nOf w : ℝ)) else 0) / hU ^ 4

lemma nOf_nn (w : Fin 4 → Fin (2 ^ 31)) : 0 ≤ nOf w := sum_nonneg fun a _ => by positivity
lemma nOf_le (w : Fin 4 → Fin (2 ^ 31)) : nOf w ≤ 4 * (2 ^ 31 - 1) := by
  unfold nOf
  calc ∑ a, ((w a).val : ℤ) ≤ ∑ _a : Fin 4, ((2 : ℤ) ^ 31 - 1) :=
        sum_le_sum fun a _ => by have := (w a).isLt; omega
    _ = 4 * (2 ^ 31 - 1) := by simp

lemma nOf_real (w : Fin 4 → Fin (2 ^ 31)) : ((nOf w : ℤ) : ℝ) = ∑ a, ((w a).val : ℝ) := by
  unfold nOf; push_cast; rfl

lemma Qz_le_Psi (z : ℤ) : Qz k z ≤ Psi k z := by
  unfold Qz Psi
  apply div_le_div_of_nonneg_right _ (by unfold hU; positivity)
  apply sum_le_sum
  intro w _
  split_ifs with h1 h2 h2
  · rw [nOf_real]
  · exact absurd (Int.modEq_iff_dvd.mpr h1.1) h2
  · positivity
  · exact le_refl _

lemma Qz_eq_Psi (z : ℤ) (h1 : 4 * 2 ^ 31 ≤ z) (h2 : z < 3 * 2 ^ 42) : Qz k z = Psi k z := by
  unfold Qz Psi
  rw [div_left_inj' (by unfold hU; positivity)]
  refine sum_congr rfl fun w _ => ?_
  have a := nOf_nn w
  have b := nOf_le w
  by_cases hm : (∑ a, ((w a : ℕ) : ℤ)) ≡ z [ZMOD 2 ^ 31]
  · have hd : (2 : ℤ) ^ 31 ∣ z - nOf w := Int.modEq_iff_dvd.mp hm
    rw [if_pos ⟨hd, by omega, by omega⟩, if_pos hm, nOf_real]
  · rw [if_neg hm, if_neg]
    intro h
    exact hm (Int.modEq_iff_dvd.mpr h.1)

variable {P k}

lemma piR_le (G : GateNum P k) (d : Fin 11 → Fin 2) (t : Fin 3) :
    piR P d t ≤ (1 + G.δ) * piI k d t := by
  have hb : ∀ i, 0 ≤ (if d i = 1 then pI k i else 1 - pI k i) := fun i => by
    split_ifs; exacts [(pI_pos k i).le, sub_nonneg.2 (pI_lt k i).le]
  have ha : ∀ i, 0 ≤ (if d i = 1 then pR P i else 1 - pR P i) := fun i => by
    have := G.dig_le i
    split_ifs
    · unfold pR; positivity
    · unfold pR; rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast this
  have hab : ∀ i, (if d i = 1 then pR P i else 1 - pR P i) ≤
      (1 + G.δb i) * (if d i = 1 then pI k i else 1 - pI k i) := fun i => by
    split_ifs
    · have := (abs_le.1 (G.dig1 i)).2; linarith
    · have := (abs_le.1 (G.dig0 i)).2; linarith
  have htR : 0 ≤ tR P t := by
    obtain ⟨h21, h1⟩ := G.top_le
    fin_cases t <;> simp [tR]
    · rw [div_le_one (by positivity)]; exact_mod_cast h1
    · apply div_nonneg _ (by positivity); rw [sub_nonneg]; exact_mod_cast h21
    · positivity
  have ht : tR P t ≤ (1 + G.δt) * tI k t := by have := (abs_le.1 (G.top t)).2; linarith
  have hpiI : 0 ≤ piI k d t := mul_nonneg (prod_nonneg fun i _ => hb i) (tI_pos k t).le
  unfold piR
  calc (∏ i, if d i = 1 then pR P i else 1 - pR P i) * tR P t
      ≤ (∏ i, (1 + G.δb i) * (if d i = 1 then pI k i else 1 - pI k i)) * ((1 + G.δt) * tI k t) :=
        mul_le_mul (prod_le_prod₀ (fun i _ => ha i) fun i _ => hab i) ht htR
          (prod_nonneg fun i _ => mul_nonneg (by linarith [G.δb_nn i]) (hb i))
    _ = ((∏ i, (1 + G.δb i)) * (1 + G.δt)) * piI k d t := by
        rw [prod_mul_distrib]; unfold piI; ring
    _ ≤ (1 + G.δ) * piI k d t := mul_le_mul_of_nonneg_right G.δ_hi hpiI

lemma piR_ge (G : GateNum P k) (d : Fin 11 → Fin 2) (t : Fin 3) :
    (1 - G.δ) * piI k d t ≤ piR P d t := by
  have hb : ∀ i, 0 ≤ (if d i = 1 then pI k i else 1 - pI k i) := fun i => by
    split_ifs; exacts [(pI_pos k i).le, sub_nonneg.2 (pI_lt k i).le]
  have hab : ∀ i, (1 - G.δb i) * (if d i = 1 then pI k i else 1 - pI k i) ≤
      (if d i = 1 then pR P i else 1 - pR P i) := fun i => by
    split_ifs
    · have := (abs_le.1 (G.dig1 i)).1; linarith
    · have := (abs_le.1 (G.dig0 i)).1; linarith
  have ht : (1 - G.δt) * tI k t ≤ tR P t := by have := (abs_le.1 (G.top t)).1; linarith
  have hpiI : 0 ≤ piI k d t := mul_nonneg (prod_nonneg fun i _ => hb i) (tI_pos k t).le
  have hlo : ∀ i, 0 ≤ (1 - G.δb i) * (if d i = 1 then pI k i else 1 - pI k i) := fun i =>
    mul_nonneg (by linarith [G.δb_le i]) (hb i)
  unfold piR
  calc (1 - G.δ) * piI k d t ≤ ((∏ i, (1 - G.δb i)) * (1 - G.δt)) * piI k d t :=
        mul_le_mul_of_nonneg_right G.δ_lo hpiI
    _ = (∏ i, (1 - G.δb i) * (if d i = 1 then pI k i else 1 - pI k i)) * ((1 - G.δt) * tI k t) := by
        rw [prod_mul_distrib]; unfold piI; ring
    _ ≤ (∏ i, if d i = 1 then pR P i else 1 - pR P i) * tR P t :=
        mul_le_mul (prod_le_prod₀ (fun i _ => hlo i) fun i _ => hab i) ht
          (mul_nonneg (by linarith [G.δt_le]) (tI_pos k t).le)
          (prod_nonneg fun i _ => le_trans (hlo i) (hab i))

lemma gate_Ig (G : GateNum P k) (l : ZMod τ.Pm) (Y : ℤ) :
    (1 - G.δ) * Ig P k l Y ≤ P.gate l Y ∧ P.gate l Y ≤ (1 + G.δ) * Ig P k l Y := by
  rw [gate_dig P G.dig_le G.top_le]
  unfold Ig
  have hh : (0 : ℝ) < hU ^ 4 := by unfold hU; positivity
  constructor
  · rw [← mul_div_assoc, div_le_div_iff_of_pos_right hh, mul_sum]
    refine sum_le_sum fun w _ => ?_
    rw [mul_sum]; refine sum_le_sum fun d _ => ?_
    rw [mul_sum]; refine sum_le_sum fun t _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (piR_ge G d t) (by split_ifs <;> norm_num)
  · rw [← mul_div_assoc, div_le_div_iff_of_pos_right hh, mul_sum]
    refine sum_le_sum fun w _ => ?_
    rw [mul_sum]; refine sum_le_sum fun d _ => ?_
    rw [mul_sum]; refine sum_le_sum fun t _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (piR_le G d t) (by split_ifs <;> norm_num)

lemma val_cast_int (z : ℤ) (h1 : -(τ.Pm : ℤ) ≤ z) (h2 : z < 2 * τ.Pm) :
    (((z : ZMod τ.Pm).val : ℕ) : ℤ) = if z < 0 then z + τ.Pm else if z < τ.Pm then z else z - τ.Pm := by
  rw [ZMod.val_intCast]
  have hP : (0 : ℤ) < τ.Pm := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne τ.Pm)
  split_ifs with a b
  · rw [← Int.add_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
  · exact Int.emod_eq_of_lt (by omega) b
  · rw [← Int.sub_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)

lemma ind_eq (hD : 0 < P.Dc) (hP : P.ThM ≤ τ.Pm) (l : ZMod τ.Pm) (z : ℤ) (h1 : (P.ThM : ℤ) - τ.Pm < z)
    (h2 : z < τ.Pm + P.Th) :
    (if P.Adm l (z : ZMod τ.Pm) then (1 : ℝ) else 0) = ∑ v ∈ P.A l, if z = ((v.val : ℕ) : ℤ) then 1 else 0 := by
  have hPpos : (0 : ℤ) < τ.Pm := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne τ.Pm)
  by_cases hA : P.Adm l (z : ZMod τ.Pm)
  · have hm : (z : ZMod τ.Pm) ∈ P.A l := by unfold Par.A; rw [mem_filter]; exact ⟨mem_univ _, hA⟩
    obtain ⟨a1, a2⟩ := A_val P hD hm
    have hvz := val_cast_int (τ := τ) z (by omega) (by omega)
    have hz : (((z : ZMod τ.Pm).val : ℕ) : ℤ) = z := by
      split_ifs at hvz with b c
      · omega
      · exact hvz
      · omega
    rw [if_pos hA, sum_eq_single (z : ZMod τ.Pm)]
    · rw [if_pos hz.symm]
    · intro v _ hne
      rw [if_neg]
      intro hzv
      apply hne
      rw [hzv]; simp
    · intro h; exact absurd hm h
  · rw [if_neg hA]; symm
    refine sum_eq_zero fun v hv => ?_
    rw [if_neg]
    intro hzv
    apply hA
    have : (z : ZMod τ.Pm) = v := by rw [hzv]; simp
    rw [this]; unfold Par.A at hv; exact (mem_filter.1 hv).2

lemma sum_e_exp (n z : ℤ) : (∑ e : Fin (3 * 2 ^ 11), Real.exp (-(k.lam * 2 ^ 31 * (((e : ℕ) : ℤ) : ℝ))) *
      (if 2 ^ 31 * ((e : ℕ) : ℤ) + n = z then (1 : ℝ) else 0)) =
    if (2 : ℤ) ^ 31 ∣ z - n ∧ 0 ≤ z - n ∧ z - n < 3 * 2 ^ 42 then
      Real.exp (-(k.lam * ((z - n : ℤ) : ℝ))) else 0 := by
  by_cases h : (2 : ℤ) ^ 31 ∣ z - n ∧ 0 ≤ z - n ∧ z - n < 3 * 2 ^ 42
  · obtain ⟨⟨q, hq⟩, h0, h1⟩ := h
    have hq0 : 0 ≤ q := by omega
    have hq' : ((q.toNat : ℕ) : ℤ) = q := Int.toNat_of_nonneg hq0
    rw [if_pos ⟨⟨q, hq⟩, h0, h1⟩, sum_eq_single ⟨q.toNat, by omega⟩]
    · rw [if_pos (by simp only [hq']; omega), mul_one]
      congr 1
      simp only [hq', hq]
      push_cast; ring
    · intro b _ hb
      rw [if_neg, mul_zero]
      intro hb'
      apply hb
      ext
      simp only
      omega
    · simp
  · rw [if_neg h]
    refine sum_eq_zero fun e _ => ?_
    rw [if_neg, mul_zero]
    intro he
    exact h ⟨⟨e, by omega⟩, by omega, by omega⟩

lemma Ig_eq (hD : 0 < P.Dc) (hP : P.ThM ≤ τ.Pm) (l : ZMod τ.Pm) (Y : ℤ)
    (hY1 : (P.ThM : ℤ) - τ.Pm < Y) (hY2 : Y + 3 * 2 ^ 42 + 3 * 2 ^ 31 ≤ τ.Pm + P.Th) :
    Ig P k l Y = Cdig k * ∑ v ∈ P.A l,
      Real.exp (-(k.lam * ((((v.val : ℕ) : ℤ) - Y : ℤ) : ℝ))) * Qz k (((v.val : ℕ) : ℤ) - Y) := by
  have hh : (0 : ℝ) < hU ^ 4 := by unfold hU; positivity
  have s1 : ∀ w : Fin 4 → Fin (2 ^ 31), (∑ d : Fin 11 → Fin 2, ∑ t : Fin 3,
      piI k d t * (if P.Adm l ((Y + 2 ^ 31 * eDT d t + nOf w : ℤ) : ZMod τ.Pm) then (1 : ℝ) else 0)) =
      ∑ e : Fin (3 * 2 ^ 11), Cdig k * Real.exp (-(k.lam * 2 ^ 31 * (((e : ℕ) : ℤ) : ℝ))) *
        (if P.Adm l ((Y + 2 ^ 31 * ((e : ℕ) : ℤ) + nOf w : ℤ) : ZMod τ.Pm) then (1 : ℝ) else 0) := by
    intro w
    simp only [piI_eq]
    exact sum_eDT (fun e : ℤ => Cdig k * Real.exp (-(k.lam * 2 ^ 31 * (e : ℝ))) *
        (if P.Adm l ((Y + 2 ^ 31 * e + nOf w : ℤ) : ZMod τ.Pm) then (1 : ℝ) else 0))
  have s2 : ∀ (w : Fin 4 → Fin (2 ^ 31)) (e : Fin (3 * 2 ^ 11)),
      (if P.Adm l ((Y + 2 ^ 31 * ((e : ℕ) : ℤ) + nOf w : ℤ) : ZMod τ.Pm) then (1 : ℝ) else 0) =
      ∑ v ∈ P.A l, if 2 ^ 31 * ((e : ℕ) : ℤ) + nOf w = ((v.val : ℕ) : ℤ) - Y then 1 else 0 := by
    intro w e
    have he := e.isLt
    have hn0 := nOf_nn w
    have hn1 := nOf_le w
    rw [ind_eq hD hP l _ (by omega) (by omega)]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : Y + 2 ^ 31 * ((e : ℕ) : ℤ) + nOf w = ((v.val : ℕ) : ℤ)
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  have s4 : ∀ z : ℤ, (∑ w : Fin 4 → Fin (2 ^ 31),
      (if (2 : ℤ) ^ 31 ∣ z - nOf w ∧ 0 ≤ z - nOf w ∧ z - nOf w < 3 * 2 ^ 42 then
        Real.exp (-(k.lam * ((z - nOf w : ℤ) : ℝ))) else 0)) =
      Real.exp (-(k.lam * (z : ℝ))) * (hU ^ 4 * Qz k z) := by
    intro z
    have hQ : hU ^ 4 * Qz k z = ∑ w : Fin 4 → Fin (2 ^ 31),
        (if (2 : ℤ) ^ 31 ∣ z - nOf w ∧ 0 ≤ z - nOf w ∧ z - nOf w < 3 * 2 ^ 42 then
          Real.exp (k.lam * (nOf w : ℝ)) else 0) := by
      unfold Qz; exact mul_div_cancel₀ _ hh.ne'
    rw [hQ, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    split_ifs
    · rw [← Real.exp_add]; exact congrArg Real.exp (by push_cast; ring)
    · simp
  have e3 : ∀ F : (Fin 4 → Fin (2 ^ 31)) → Fin (3 * 2 ^ 11) → ZMod τ.Pm → ℝ,
      ∑ w, ∑ e, ∑ v ∈ P.A l, F w e v = ∑ v ∈ P.A l, ∑ w, ∑ e, F w e v := by
    intro F
    calc ∑ w, ∑ e, ∑ v ∈ P.A l, F w e v = ∑ w, ∑ v ∈ P.A l, ∑ e, F w e v :=
          sum_congr rfl fun w _ => sum_comm
      _ = ∑ v ∈ P.A l, ∑ w, ∑ e, F w e v := sum_comm
  unfold Ig
  rw [div_eq_iff hh.ne']
  calc (∑ w : Fin 4 → Fin (2 ^ 31), ∑ d : Fin 11 → Fin 2, ∑ t : Fin 3,
          piI k d t * (if P.Adm l ((Y + 2 ^ 31 * eDT d t + nOf w : ℤ) : ZMod τ.Pm) then (1 : ℝ) else 0))
      = ∑ w : Fin 4 → Fin (2 ^ 31), ∑ e : Fin (3 * 2 ^ 11), ∑ v ∈ P.A l,
          Cdig k * (Real.exp (-(k.lam * 2 ^ 31 * (((e : ℕ) : ℤ) : ℝ))) *
            (if 2 ^ 31 * ((e : ℕ) : ℤ) + nOf w = ((v.val : ℕ) : ℤ) - Y then (1 : ℝ) else 0)) := by
        refine sum_congr rfl fun w _ => ?_
        rw [s1 w]
        refine sum_congr rfl fun e _ => ?_
        rw [s2 w e, mul_sum]
        refine sum_congr rfl fun v _ => ?_
        ring
    _ = Cdig k * ∑ v ∈ P.A l, ∑ w : Fin 4 → Fin (2 ^ 31), ∑ e : Fin (3 * 2 ^ 11),
          Real.exp (-(k.lam * 2 ^ 31 * (((e : ℕ) : ℤ) : ℝ))) *
            (if 2 ^ 31 * ((e : ℕ) : ℤ) + nOf w = ((v.val : ℕ) : ℤ) - Y then (1 : ℝ) else 0) := by
        rw [e3, mul_sum]
        refine sum_congr rfl fun v _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun w _ => ?_
        rw [mul_sum]
    _ = Cdig k * ∑ v ∈ P.A l, Real.exp (-(k.lam * ((((v.val : ℕ) : ℤ) - Y : ℤ) : ℝ))) *
          (hU ^ 4 * Qz k (((v.val : ℕ) : ℤ) - Y)) := by
        refine congrArg (fun x => Cdig k * x) (sum_congr rfl fun v _ => ?_)
        rw [← s4]
        refine sum_congr rfl fun w _ => ?_
        rw [sum_e_exp]
    _ = _ := by
        rw [mul_sum, mul_sum, sum_mul]
        refine sum_congr rfl fun v _ => ?_
        ring

end Moulin.Proof.Window
