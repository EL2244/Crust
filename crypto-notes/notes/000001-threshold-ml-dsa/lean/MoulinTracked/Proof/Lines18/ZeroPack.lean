import MoulinTracked.Proof.Lines18.ZeroMeh
import Moulin.Proof.Renyi.HTabAsm2
import Moulin.Proof.Renyi.HTabAsm4
import Moulin.Proof.Renyi.HTabAsm5
import Moulin.Proof.Renyi.HTabPack

open Finset

namespace MoulinTracked.Proof.Lines18.Zero

open Moulin.Proof.Renyi Moulin.Proof.Renyi.H Moulin.Proof.Renyi.H.Htab

lemma digit_sum {τ : Type} (s : Finset τ) (c f : τ → ℕ) {x : ℕ} (h : ∑ a ∈ s, c a < x) (n : ℕ) :
    (∑ a ∈ s, c a * x ^ f a) / x ^ n % x = ∑ a ∈ s with f a = n, c a := by
  have e : ∑ a ∈ s, c a * x ^ f a = ∑ k ∈ range (s.sup f + n + 1), (∑ a ∈ s with f a = k, c a) * x ^ k := by
    rw [← sum_fiberwise_of_maps_to (t := range (s.sup f + n + 1)) (g := f) fun a ha =>
      mem_range.2 (by have := le_sup (f := f) ha; omega)]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2]
  rw [e]
  exact (Hpack.digit_of_lt x (by omega) _ (fun k => lt_of_le_of_lt (sum_le_sum_of_subset (filter_subset _ _)) h) _).2 n
    (by omega)

lemma list_sum (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

lemma half_le (t : ℕ) : half t ≤ 400 := by
  rcases t with _ | _ | _ | t <;> simp [half]

lemma cnts_len (t : ℕ) : (cnts t).length = 2 * half t + 1 := by simp [cnts]
lemma AL_len (t i : ℕ) : (AL t i).length = 2 * half t + 1 := by
  rw [AL, List.length_zipWith, cnts_len, (specSym.2 _ _ _ _).1, min_self]
lemma AL_get (t i : ℕ) {j : ℕ} (hj : j < 2 * half t + 1) :
    (AL t i).getD j 0 = (cnts t).getD j 0 * (Glist 64 (qq i) (rr i) (half t)).getD j 0 := by
  have hN : j < (cnts t).length := by rw [cnts_len]; exact hj
  have hE : j < (Glist 64 (qq i) (rr i) (half t)).length := by rw [(specSym.2 _ _ _ _).1]; exact hj
  simp only [AL, List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem hN,
    List.getElem?_eq_getElem hE, Option.getD_some]

def idx (t : ℕ) : Finset (ℕ × ℕ) := range 5 ×ˢ range (2 * half t + 1)
def aE (t : ℕ) (p : ℕ × ℕ) : ℕ := c1 p.1 * (AL t p.1).getD p.2 0
def eA (t : ℕ) (p : ℕ × ℕ) : ℕ := (18 + p.1) * p.2 + (8800 - (18 + p.1) * half t)
def eB (t : ℕ) (p : ℕ × ℕ) : ℕ := (18 + p.1) * (2 * half t - p.2) + (8800 - (18 + p.1) * half t)

lemma pk_eq (t i : ℕ) (l : List ℕ) (hl : l.length = 2 * half t + 1) : pk t i l =
    ∑ j ∈ range (2 * half t + 1), c1 i * l.getD j 0 * (2 ^ 400) ^ ((18 + i) * j + (8800 - (18 + i) * half t)) := by
  rw [pk, Nat.shiftLeft_eq, Hpack.packR_eq _ _ _ (by have := half_le t; omega), hl, sum_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← pow_mul, mul_add 400 ((18 + i) * j), pow_add, mul_assoc 400, mul_assoc, mul_assoc]

lemma XA_eq (t : ℕ) : XA t = ∑ p ∈ idx t, aE t p * (2 ^ 400) ^ eA t p := by
  rw [XA, list_sum, idx, sum_product]
  exact sum_congr rfl fun i _ => pk_eq t i _ (AL_len t i)

lemma XB_eq (t : ℕ) : XB t = ∑ p ∈ idx t, aE t p * (2 ^ 400) ^ eB t p := by
  rw [XB, list_sum, idx, sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [pk_eq t i _ (by rw [List.length_reverse, AL_len]), ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  rw [Asm.getD_rev _ _ (by rw [AL_len]; omega), AL_len, show 2 * half t + 1 - 1 - (2 * half t + 1 - 1 - j) = j by omega]
  rfl

lemma SA_eq (t : ℕ) : SA t = ∑ p ∈ idx t, aE t p := by
  rw [SA, list_sum, idx, sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [Hpack.sum_eq_range, AL_len, mul_sum]
  rfl

lemma gL_len : gL.length = 1521 := (specSym.2 _ _ _ _).1

lemma mid_eq (t : ℕ) (h : SA t ^ 2 * gL.sum < 2 ^ 400) : mid t = ∑ p ∈ idx t, ∑ q ∈ idx t, aE t p * aE t q *
    ∑ j ∈ range 1521, if eA t p + j + eB t q = 2 * 8800 + 760 then gL.getD j 0 else 0 := by
  have d := digit_sum (idx t ×ˢ idx t ×ˢ range 1521) (fun a => aE t a.1 * aE t a.2.1 * gL.getD a.2.2 0)
    (fun a => eA t a.1 + a.2.2 + eB t a.2.1) (x := 2 ^ 400) (by
      refine lt_of_eq_of_lt ?_ h
      simp only [sum_product, ← mul_sum, ← sum_mul]
      rw [SA_eq, Hpack.sum_eq_range gL, gL_len, pow_two]) (2 * 8800 + 760)
  have e : XA t * packR 400 11 gL * XB t = ∑ a ∈ idx t ×ˢ idx t ×ˢ range 1521,
      aE t a.1 * aE t a.2.1 * gL.getD a.2.2 0 * (2 ^ 400) ^ (eA t a.1 + a.2.2 + eB t a.2.1) := by
    rw [XA_eq, XB_eq, Hpack.packR_eq _ _ _ (by rw [gL_len]; norm_num), gL_len, mul_right_comm, sum_mul_sum, sum_mul,
      sum_product]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_mul, sum_product]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_mul, pow_add, pow_add]
    generalize (2 ^ 400 : ℕ) = x
    ring
  rw [mid, Nat.shiftRight_eq_div_pow, pow_mul, e, d, sum_filter, sum_product]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

def uu (t : ℕ) (p : ℕ × ℕ) : ℤ := (18 + p.1) * (p.2 - half t)

def alq : ℚ := 165 / 166 / (2 * (1 + 165 / 166)) * 4 / 2847902
def gq0 : ℚ := 165 / 166 / (2 * (1 - (165 / 166) ^ 2)) * 4 / 2847902

lemma c_const : (∀ i : ℕ, i < 5 → alq * (18 + i) ^ 2 * 2 ≤ 1 ∧ Asm.up (alq * (18 + i) ^ 2) * 2 ^ 64 ≤ rr i ∧
    Asm.up (alq * (18 + i) ^ 2 * 2) * 2 ^ 64 ≤ qq i) ∧ Asm.dn gq0 * 2 ^ 64 ≤ s0 ∧ Asm.dn (gq0 * 2) * 2 ^ 64 ≤ qg := by
  decide +kernel

lemma E_ge (t : ℕ) {p : ℕ × ℕ} (hp : p ∈ idx t) :
    Real.exp (alq * (uu t p : ℝ) ^ 2) * 2 ^ 64 ≤ ((Glist 64 (qq p.1) (rr p.1) (half t)).getD p.2 0 : ℝ) := by
  obtain ⟨h1, h2⟩ := mem_product.1 hp
  obtain ⟨c0, c1, c2⟩ := c_const.1 p.1 (mem_range.1 h1)
  have a0 : (0 : ℚ) ≤ alq * (18 + p.1) ^ 2 := by unfold alq; positivity
  have r1 := Asm.exp_up a0 (by linarith) c1
  have r2 := Asm.exp_up (by linarith) c0 c2
  push_cast at r1 r2
  have := Asm.Glist_ge 64 (qq p.1) (rr p.1) (half t) (-(alq * (18 + p.1) ^ 2)) (by rw [neg_neg]; exact r1)
    (by rw [show -(2 * -((alq : ℝ) * (18 + p.1) ^ 2)) = alq * (18 + p.1) ^ 2 * 2 by ring]; exact r2) p.2
    (by have := mem_range.1 h2; omega)
  refine le_trans (le_of_eq ?_) this
  congr 2
  unfold uu; push_cast; ring

lemma G_ge (t : ℕ) {p q : ℕ × ℕ} (hp : p ∈ idx t) (hq : q ∈ idx t) :
    Real.exp (-(gq0 * ((uu t p : ℝ) - uu t q) ^ 2)) * 2 ^ 64 ≤
      ((∑ j ∈ range 1521, if eA t p + j + eB t q = 2 * 8800 + 760 then gL.getD j 0 else 0 : ℕ) : ℝ) + gL.headD 0 := by
  have g0 : (0 : ℚ) ≤ gq0 := by unfold gq0; norm_num
  have r1 := Asm.exp_dn g0 (by unfold gq0; norm_num) c_const.2.1
  have r2 := Asm.exp_dn (x := gq0 * 2) (by linarith) (by unfold gq0; norm_num) c_const.2.2
  rw [show ((gq0 * 2 : ℚ) : ℝ) = 2 * gq0 by push_cast; ring] at r2
  obtain ⟨p1, p2⟩ := mem_product.1 hp
  obtain ⟨q1, q2⟩ := mem_product.1 hq
  have p1 := mem_range.1 p1; have p2 := mem_range.1 p2; have q1 := mem_range.1 q1; have q2 := mem_range.1 q2
  have hh := half_le t
  have b1 : (18 + p.1) * half t ≤ 8800 := (Nat.mul_le_mul (show 18 + p.1 ≤ 22 by omega) hh).trans (by norm_num)
  have b2 : (18 + q.1) * half t ≤ 8800 := (Nat.mul_le_mul (show 18 + q.1 ≤ 22 by omega) hh).trans (by norm_num)
  have ea : (eA t p : ℤ) = 8800 + uu t p := by unfold eA uu; push_cast [b1]; ring
  have eb : (eB t q : ℤ) = 8800 - uu t q := by
    unfold eB uu; push_cast [b2, show q.2 ≤ 2 * half t by omega]; ring
  by_cases hd : |uu t p - uu t q| ≤ 760
  · obtain ⟨d1, d2⟩ := abs_le.1 hd
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = 760 + uu t q - uu t p := ⟨(760 + uu t q - uu t p).toNat, by omega⟩
    have := Asm.Glist_ge 64 qg s0 760 gq0 r1 r2 j (by omega)
    have hj' : (j : ℝ) = 760 + uu t q - uu t p := by exact_mod_cast hj
    have s1 : gL.getD j 0 ≤ ∑ j ∈ range 1521, if eA t p + j + eB t q = 2 * 8800 + 760 then gL.getD j 0 else 0 := by
      refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (show j < 1521 by omega)))
      rw [if_pos (by omega)]
    rw [hj', show (760 + (uu t q : ℝ) - uu t p - (760 : ℕ)) ^ 2 = ((uu t p : ℝ) - uu t q) ^ 2 by push_cast; ring] at this
    exact this.trans ((Nat.cast_le.2 s1).trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  · refine le_trans ?_ ((Asm.GD_ge 64 qg s0 760 gq0 r1 r2).trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    have h1 : (760 : ℝ) ≤ |(uu t p : ℝ) - uu t q| := by exact_mod_cast (not_le.1 hd).le
    have h2 : ((760 : ℕ) : ℝ) ^ 2 ≤ ((uu t p : ℝ) - uu t q) ^ 2 := by
      rw [← sq_abs ((uu t p : ℝ) - uu t q)]; exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h1) 2
    have g1 : (0 : ℝ) ≤ gq0 := by exact_mod_cast g0
    gcongr

def nn (t : ℕ) (p : ℕ × ℕ) : ℕ := c1 p.1 * (cnts t).getD p.2 0
noncomputable def tv (t : ℕ) (p : ℕ × ℕ) : ℝ := 2 * uu t p / √2847902

lemma term_abs {n1 n2 c0 c x1 x2 x3 e1 e2 g a b P : ℝ} (h1 : 0 ≤ n1) (h2 : 0 ≤ n2) (ha : 0 < a) (hb : 0 < b) (hP : 0 < P)
    (hc : 0 ≤ c) (y1 : 0 ≤ x1) (y2 : 0 ≤ x2) (y3 : 0 ≤ x3) (k0 : c0 ≤ c / a) (k1 : x1 * P ≤ e1) (k2 : x2 * P ≤ e2)
    (k3 : x3 * P ≤ g) : n1 * n2 / b * (c0 * (x1 * x2 * x3)) ≤ c / (a * b * P ^ 3) * (n1 * e1 * (n2 * e2) * g) := by
  have p1 := mul_nonneg y1 hP.le; have p2 := mul_nonneg y2 hP.le; have p3 := mul_nonneg y3 hP.le
  have m := mul_le_mul (mul_le_mul k1 k2 p2 (p1.trans k1)) k3 p3 (mul_nonneg (p1.trans k1) (p2.trans k2))
  calc _ ≤ n1 * n2 / b * (c / a * (x1 * x2 * x3)) := by gcongr
    _ = c / (a * b * P ^ 3) * (n1 * n2 * (x1 * P * (x2 * P) * (x3 * P))) := by field_simp
    _ ≤ c / (a * b * P ^ 3) * (n1 * n2 * (e1 * e2 * g)) := by gcongr
    _ = _ := by ring

theorem mehler_le {t m : ℕ} (hc : chk t m = true) :
    ∑ p ∈ idx t, ∑ q ∈ idx t, (nn t p * nn t q : ℝ) / 2 ^ 196 * mehler (165 / 166) (tv t p) (tv t q) ≤
      1 + (m : ℝ) / 2 ^ 40 := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hc
  have h2 : ((cnum * (mid t + gL.headD 0 * SA t ^ 2) * 2 ^ 40 : ℕ) : ℝ) ≤
      (((2 ^ 40 + m) * 2 ^ (120 + 196 + 192) : ℕ) : ℝ) :=
    Nat.cast_le.2 (Nat.le_of_ble_eq_true h2)
  have hC := Asm.c_le (z := 165 / 166) (cnum := cnum) (by norm_num) (by norm_num) (by norm_num [cnum])
  have key : ∀ p ∈ idx t, ∀ q ∈ idx t, (nn t p * nn t q : ℝ) / 2 ^ 196 * mehler (165 / 166) (tv t p) (tv t q) ≤
      cnum / 2 ^ (120 + 196 + 192) * (aE t p * aE t q *
        (((∑ j ∈ range 1521, if eA t p + j + eB t q = 2 * 8800 + 760 then gL.getD j 0 else 0 : ℕ) : ℝ) + gL.headD 0)) := by
    intro p hp q hq
    have e : (165 / 166 : ℝ) / (2 * (1 + 165 / 166)) * (tv t p ^ 2 + tv t q ^ 2) -
        165 / 166 / (2 * (1 - (165 / 166) ^ 2)) * (tv t p - tv t q) ^ 2 =
        alq * (uu t p : ℝ) ^ 2 + alq * (uu t q : ℝ) ^ 2 + -(gq0 * ((uu t p : ℝ) - uu t q) ^ 2) := by
      simp only [tv, ← sub_div, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2847902 by norm_num), alq, gq0]
      push_cast; ring
    rw [Asm.mehler_eq _ _ _ (by norm_num) (by norm_num), e, Real.exp_add, Real.exp_add, aE, aE,
      AL_get t _ (mem_range.1 (mem_product.1 hp).2), AL_get t _ (mem_range.1 (mem_product.1 hq).2), nn, nn]
    rw [show (2 : ℝ) ^ (120 + 196 + 192) = 2 ^ 120 * 2 ^ 196 * (2 ^ 64) ^ 3 by rw [pow_add, pow_add, ← pow_mul]]
    refine (term_abs (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by norm_num) (by norm_num) (by norm_num) (Nat.cast_nonneg _)
      (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _).le hC (E_ge t hp) (E_ge t hq) (G_ge t hp hq)).trans_eq ?_
    simp only [Nat.cast_mul, mul_assoc]
  refine (sum_le_sum fun p hp => sum_le_sum fun q hq => key p hp q hq).trans ?_
  have e2 : ((mid t + gL.headD 0 * SA t ^ 2 : ℕ) : ℝ) = ∑ p ∈ idx t, ∑ q ∈ idx t, (aE t p * aE t q *
      (((∑ j ∈ range 1521, if eA t p + j + eB t q = 2 * 8800 + 760 then gL.getD j 0 else 0 : ℕ) : ℝ) + gL.headD 0)) := by
    rw [mid_eq t (by simpa using h1), SA_eq, pow_two, sum_mul_sum, mul_sum, ← sum_add_distrib, Nat.cast_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum, ← sum_add_distrib, Nat.cast_sum]
    exact sum_congr rfl fun q _ => by rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]; ring
  simp only [← mul_sum]
  rw [← e2, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add (2 ^ 40), Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h2
  generalize (2 : ℝ) ^ (120 + 196 + 192) = B at h2 ⊢
  generalize ((mid t + gL.headD 0 * SA t ^ 2 : ℕ) : ℝ) = S at h2 ⊢
  have : (1 + (m : ℝ) / 2 ^ 40) * B = (2 ^ 40 + m) * B / 2 ^ 40 := by ring
  rw [this, le_div_iff₀ (by positivity)]
  exact h2

end MoulinTracked.Proof.Lines18.Zero
