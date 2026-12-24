import AllLive.Witness.RateForm
import AllLive.Proof.Facts.RateSum
/-! # The second moment of the sum of squares that the test of a piece reads -/
noncomputable section
namespace AllLive.Witness.Pass
open Classical Function Finset
open AllLive.Proof.Rate (Pl sg σd lags mem_lags card_lags σd_self sg_sq μ add_cases val_neg ne_of_val sign_one sign_two
  sign_three sign_mid)

/-- A polynomial and a place in it. -/
abbrev J := Fin 11 × Pl
def w (l : Fin 11) : ℝ := if l.val < 5 then 1 else 32
theorem w_pos (l : Fin 11) : 0 < w l := by unfold w; split_ifs <;> norm_num
def σJ (d : Pl) (p q : J) : ℝ := if p.1 = q.1 then w p.1 * (σd d p.2 q.2 : ℤ) else 0
theorem σJ_self {d : Pl} (h : d ∈ lags) (p : J) : σJ d p p = 0 := by simp [σJ, σd_self h]
theorem Q_σJ (d : Pl) (c : J → ℝ) : Q (σJ d) c = ∑ l, ∑ a, w l * sg d a * (c (l, a) * c (l, a + d)) := by
  simp only [Q, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => sum_congr rfl fun a _ => ?_
  rw [sum_eq_single l (fun l' _ h => by simp [σJ, h.symm]) (by simp), sum_eq_single (a + d) (fun b _ h => by simp [σJ, σd, h]) (by simp)]
  simp only [σJ, σd, if_true]; ring
def μJ (p q r s : J) : ℝ := ∑ d ∈ lags, β (σJ d) p q * β (σJ d) r s
theorem β_same (d : Pl) (l : Fin 11) (a b : Pl) : β (σJ d) (l, a) (l, b) = w l * (Proof.Rate.β (σd d) a b : ℤ) := by
  simp only [β, σJ, Proof.Rate.β, if_true]; push_cast; ring
theorem β_apart (d : Pl) {l l' : Fin 11} (h : l ≠ l') (a b : Pl) : β (σJ d) (l, a) (l', b) = 0 := by simp [β, σJ, h, h.symm]
theorem μJ_same (l l' : Fin 11) (a b a' b' : Pl) : μJ (l, a) (l, b) (l', a') (l', b') = w l * w l' * (μ a b a' b' : ℤ) := by
  simp only [μJ, β_same, μ]; push_cast; rw [mul_sum]; exact sum_congr rfl fun d _ => by ring
theorem μJ_apart {l l' : Fin 11} (h : l ≠ l') (a b : Pl) (r s : J) : μJ (l, a) (l', b) r s = 0 := by simp [μJ, β_apart _ h]
/-- The sum of squares, and its part that reads no sign. -/
def G (c : J → ℝ) : ℝ := ∑ d ∈ lags, Q (σJ d) c ^ 2
def D (c : J → ℝ) : ℝ := ∑ d ∈ lags, ∑ l, ∑ a, w l ^ 2 * (c (l, a) ^ 2 * c (l, a + d) ^ 2)
theorem Q_sq (d : Pl) (c : J → ℝ) : Q (σJ d) c ^ 2 = ∑ l, ∑ a, ∑ l', ∑ x, w l * w l' * (sg d a * sg d (a + x) : ℤ) *
    (c (l, a) * c (l, a + d) * c (l', a + x) * c (l', a + x + d)) := by
  rw [Q_σJ, sq, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l' _ => ?_
  rw [mul_sum, ← Equiv.sum_comp (Equiv.addLeft a)]
  exact sum_congr rfl fun x _ => by simp only [Equiv.coe_addLeft]; push_cast; ring
theorem ne_place {l l' : Fin 11} {a b : Pl} (h : a.val ≠ b.val) : (l, a) ≠ (l', b) := fun e => h (congrArg (·.2.val) e)
theorem ne_poly {l l' : Fin 11} {a b : Pl} (h : l ≠ l') : (l, a) ≠ (l', b) := fun e => h (congrArg (·.1) e)
variable {m : J → ℝ}
theorem E_G_four {p q r s : J} (pq : p ≠ q) (pr : p ≠ r) (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s) :
    E m (fun c => c p * c q * c r * c s * G c) = 2 * (μJ p q r s + μJ p r q s + μJ p s q r) *
      E m fun c => c p ^ 2 * c q ^ 2 * c r ^ 2 * c s ^ 2 := by
  simp only [G, mul_sum, E_sum, μJ, ← sum_add_distrib, sum_mul]
  exact sum_congr rfl fun d hd => E_four_sq (σJ_self hd) pq pr ps qr qs rs
theorem E_G_two {v : (J → ℝ) → ℝ} (hv : Even v) {p r : J} (pr : p ≠ r) : E m (fun c => v c * (c p * c r) * G c) =
    2 * ∑ k, μJ p k r k * E m (fun c => v c * c p ^ 2 * c r ^ 2 * c k ^ 2) := by
  simp only [G, mul_sum, E_sum, μJ, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun d hd => by rw [E_two_sq (σJ_self hd) hv pr, mul_sum]
theorem E_G_even {v : (J → ℝ) → ℝ} (hv : Even v) : E m (fun c => v c * G c) = E m (fun c => v c * D c) := by
  simp only [G, D, Q_sq, mul_sum, E_sum]
  refine sum_congr rfl fun d hd => sum_congr rfl fun l _ => sum_congr rfl fun a _ => ?_
  have hd' := mem_lags.1 hd; have := a.2; have e1 := add_cases a d
  rw [sum_eq_single l _ (by simp), sum_eq_single 0 _ (by simp)]
  · exact E_congr fun c => by rw [add_zero, sg_sq]; push_cast; ring
  · intro x _ hx
    have h0 : x.val ≠ 0 := fun e => hx (Fin.ext e)
    have := x.2; have e2 := add_cases a x; have e3 := add_cases (a + x) d
    by_cases h : a = a + x + d
    · have h' := congrArg Fin.val h
      refine E_odd (l, a + x) fun c => ?_
      rw [hv, flip_self, flip_ne (q := (l, a)) (ne_place (by omega)), flip_ne (q := (l, a + d)) (ne_place (by omega)),
        flip_ne (q := (l, a + x + d)) (ne_place (by omega))]; ring
    · refine E_odd (l, a) fun c => ?_
      rw [hv, flip_self, flip_ne (q := (l, a + x)) (ne_place (by omega)), flip_ne (q := (l, a + d)) (ne_place (by omega)),
        flip_ne (q := (l, a + x + d)) (ne_place fun e => h (Fin.ext e).symm)]; ring
  · intro l' _ hl
    refine sum_eq_zero fun x _ => E_odd (l, a) fun c => ?_
    rw [hv, flip_self, flip_ne (q := (l, a + d)) (ne_place (by omega)), flip_ne (q := (l', a + x)) (ne_poly hl),
      flip_ne (q := (l', a + x + d)) (ne_poly hl)]; ring
/-- Both places of a pair at the lag `d` are drawn. -/
def mm (m : J → ℝ) (l : Fin 11) (d a : Pl) : ℝ := m (l, a) * m (l, a + d)
variable (hm : ∀ j, m j = 0 ∨ m j = 1) {d : Pl} (hd : d ∈ lags) (l : Fin 11) (a : Pl)
include hm
theorem mm_nonneg (l d a) : 0 ≤ mm m l d a := mul_nonneg (m_nonneg hm _) (m_nonneg hm _)
include hd
/-- Two pairs that share a place. -/
theorem shared : (sg d a * sg d (a + d) : ℤ) * E m (fun c => c (l, a + d) ^ 2 * (c (l, a) * c (l, a + d + d)) * G c) ≤
    2 * w l ^ 2 * (m (l, a) * m (l, a + d) * m (l, a + d + d) * (s4 * s2 ^ 2)) := by
  have hd' := mem_lags.1 hd; have := a.2
  have e1 := add_cases a d; have e2 := add_cases (a + d) d
  have hv : Even fun c : J → ℝ => c (l, a + d) ^ 2 := fun p c => flip_sq ..
  rw [E_G_two hv (ne_place (by omega)), mul_left_comm, mul_sum, Fintype.sum_prod_type,
    sum_eq_single l (fun l' _ h => by simp [μJ_apart h.symm]) (by simp)]
  have s (k : Pl) (y : ℝ) : ((sg d a * sg d (a + d) : ℤ) : ℝ) * (μJ (l, a) (l, k) (l, a + d + d) (l, k) * y) =
      w l ^ 2 * ((if k = a + d then y else 0) - if k = a + d + 128 then y else 0) := by
    have : ((sg d a * sg d (a + d) * μ a k (a + d + d) k : ℤ) : ℝ) = _ := congrArg _ (sign_mid hd a k)
    rw [μJ_same]; push_cast at this ⊢
    split_ifs at this ⊢ <;> linear_combination (w l ^ 2 * y) * this
  simp only [s, ← mul_sum, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
  rw [E_congr (f := fun c => c (l, a + d) ^ 2 * c (l, a) ^ 2 * c (l, a + d + d) ^ 2 * c (l, a + d) ^ 2)
    (g := fun c => c (l, a + d) ^ 4 * (c (l, a) ^ 2 * c (l, a + d + d) ^ 2)) fun c => by ring,
    E_sq3 hm (ne_place (by omega)) (ne_place (by omega)) (ne_place (by omega))]
  have : 0 ≤ E m fun c => c (l, a + d) ^ 2 * c (l, a) ^ 2 * c (l, a + d + d) ^ 2 * c (l, a + d + 128) ^ 2 :=
    (E_const (m := m) 0).symm.trans_le (E_mono fun c => by positivity)
  nlinarith [mul_nonneg (sq_nonneg (w l)) this]
theorem term (l' : Fin 11) (x : Pl) : w l * w l' * (sg d a * sg d (a + x) : ℤ) *
      E m (fun c => c (l, a) * c (l, a + d) * c (l', a + x) * c (l', a + x + d) * G c) ≤
    (if l' = l then (if x = 0 then w l ^ 2 * E m (fun c => c (l, a) ^ 2 * c (l, a + d) ^ 2 * G c) else 0) +
      2 * s2 ^ 4 * (w l ^ 4 * (mm m l d a * mm m l d (a + x))) +
      (if x = d then 2 * (s4 * s2 ^ 2) * (w l ^ 4 * mm m l d a) else 0) +
      (if x = -d then 2 * (s4 * s2 ^ 2) * (w l ^ 4 * mm m l d a) else 0) else 0) +
      2 * s2 ^ 4 * ((w l ^ 2 * mm m l d a) * (w l' ^ 2 * mm m l' d (a + x))) := by
  have hd' := mem_lags.1 hd; have := a.2; have := x.2; have hn := val_neg d
  have e1 := add_cases a d; have e2 := add_cases a x; have e3 := add_cases (a + x) d
  have k1 := mm_nonneg hm l d a; have k2 := mm_nonneg hm l' d (a + x); have w0 := w_pos l
  have p2 : 0 < s2 := by norm_num [s2]
  have p4 : 0 < s4 := by norm_num [s4]
  have s1 : ((sg d a * sg d (a + x) * μ a (a + d) (a + x) (a + x + d) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := congrArg _ (sign_one hd a x)
  by_cases hl : l' = l
  swap
  · have h := Ne.symm hl
    rw [if_neg hl, E_G_four (ne_place (by omega)) (ne_poly h) (ne_poly h) (ne_poly h) (ne_poly h) (ne_place (by omega)),
      E_sq4 hm (ne_place (by omega)) (ne_poly h) (ne_poly h) (ne_poly h) (ne_poly h) (ne_place (by omega)), μJ_same, μJ_apart h, μJ_apart h]
    push_cast at s1 ⊢; unfold mm
    exact le_of_eq (by linear_combination (2 * s2 ^ 4 * w l ^ 2 * w l' ^ 2 * m (l, a) * m (l, a + d) * m (l', a + x) * m (l', a + x + d)) * s1)
  subst hl; rw [if_pos rfl]
  have z : 0 ≤ 2 * s2 ^ 4 * (w l' ^ 4 * (mm m l' d a * mm m l' d (a + x))) := by positivity
  have z' : 0 ≤ 2 * s2 ^ 4 * ((w l' ^ 2 * mm m l' d a) * (w l' ^ 2 * mm m l' d (a + x))) := by positivity
  have z'' : 0 ≤ 2 * (s4 * s2 ^ 2) * (w l' ^ 4 * mm m l' d a) := by positivity
  by_cases x0 : x = 0
  · subst x0
    rw [if_pos rfl, if_neg (ne_of_val (by simp; omega)), if_neg (ne_of_val (by simp; omega)), add_zero a, sg_sq,
      E_congr (g := fun c => c (l', a) ^ 2 * c (l', a + d) ^ 2 * G c) fun c => by ring]
    rw [add_zero a] at z z'; push_cast; nlinarith
  by_cases xd : x = d
  · subst xd
    have := mul_le_mul_of_nonneg_left (shared hm hd l' a) (sq_nonneg (w l'))
    have t : m (l', a) * m (l', a + x) * m (l', a + x + x) ≤ mm m l' x a := mul_le_of_le_one_right k1 (m_le hm _)
    have := mul_le_mul_of_nonneg_left t (show 0 ≤ 2 * (s4 * s2 ^ 2) * w l' ^ 4 by positivity)
    rw [if_neg x0, if_pos rfl, if_neg (ne_of_val (by omega)),
      E_congr (g := fun c => c (l', a + x) ^ 2 * (c (l', a) * c (l', a + x + x)) * G c) fun c => by ring]
    nlinarith
  by_cases xn : x = -d
  · subst xn
    have h := shared hm hd l' (a + -d)
    rw [neg_add_cancel_right] at h
    have := mul_le_mul_of_nonneg_left h (sq_nonneg (w l'))
    have t : m (l', a + -d) * m (l', a) * m (l', a + d) ≤ mm m l' d a := by
      rw [mul_assoc]; exact mul_le_of_le_one_left k1 (m_le hm _)
    have := mul_le_mul_of_nonneg_left t (show 0 ≤ 2 * (s4 * s2 ^ 2) * w l' ^ 4 by positivity)
    rw [if_neg x0, if_neg xd, if_pos rfl, neg_add_cancel_right,
      E_congr (g := fun c => c (l', a) ^ 2 * (c (l', a + -d) * c (l', a + d)) * G c) fun c => by ring, mul_comm (sg d a)]
    nlinarith
  have h0 : x.val ≠ 0 := fun e => x0 (Fin.ext e)
  have h1 : x.val ≠ d.val := fun e => xd (Fin.ext e)
  have h2 : x.val ≠ (-d).val := fun e => xn (Fin.ext e)
  rw [E_G_four (ne_place (by omega)) (ne_place (by omega)) (ne_place (by omega)) (ne_place (by omega)) (ne_place (by omega))
    (ne_place (by omega)), E_sq4 hm (ne_place (by omega)) (ne_place (by omega)) (ne_place (by omega)) (ne_place (by omega))
    (ne_place (by omega)) (ne_place (by omega)), if_neg x0, if_neg xd, if_neg xn, μJ_same, μJ_same, μJ_same]
  have s : sg d a * sg d (a + x) * (μ a (a + d) (a + x) (a + x + d) + μ a (a + x) (a + d) (a + x + d) + μ a (a + x + d) (a + d) (a + x)) ≤ 2 := by
    have u1 := sign_one hd a x; have u2 := sign_two hd a x x0; have u3 := sign_three hd a x x0
    rw [mul_add, mul_add, u1, u2, u3]; split_ifs <;> omega
  have s' := mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ).2 s) z
  have y : m (l', a) * m (l', a + d) * m (l', a + x) * m (l', a + x + d) = mm m l' d a * mm m l' d (a + x) := by unfold mm; ring
  rw [y]; push_cast at s' ⊢
  linarith
omit hd l a
/-- The number of pairs at the lag `d` that are drawn in polynomial `l`. -/
def M (m : J → ℝ) (l : Fin 11) (d : Pl) : ℝ := ∑ a, mm m l d a
theorem E_G_sq : E m (fun c => G c * G c) ≤ E m (fun c => D c * D c) + ∑ d ∈ lags, (2 * s2 ^ 4 * ∑ l, w l ^ 4 * M m l d ^ 2 +
    4 * (s4 * s2 ^ 2) * ∑ l, w l ^ 4 * M m l d + 2 * s2 ^ 4 * (∑ l, w l ^ 2 * M m l d) ^ 2) := by
  have hD : Even D := fun p c => by simp only [D, flip_sq]
  have e : ∀ c, G c * G c = ∑ d ∈ lags, ∑ l, ∑ a, ∑ l', ∑ x, w l * w l' * (sg d a * sg d (a + x) : ℤ) *
      (c (l, a) * c (l, a + d) * c (l', a + x) * c (l', a + x + d) * G c) := fun c => by
    rw [show G c * G c = (∑ d ∈ lags, Q (σJ d) c ^ 2) * G c from rfl]
    simp only [Q_sq, sum_mul, mul_assoc]
  have e' : E m (fun c => D c * G c) = ∑ d ∈ lags, ∑ l, ∑ a, w l ^ 2 * E m (fun c => c (l, a) ^ 2 * c (l, a + d) ^ 2 * G c) := by
    simp only [D, sum_mul, E_sum, mul_assoc, E_mul]
  have sh (l d a) : ∑ x, mm m l d (a + x) = M m l d := Equiv.sum_comp (Equiv.addLeft a) (mm m l d)
  rw [← E_G_even hD, e', ← sum_add_distrib]
  simp only [e, E_sum, E_mul]
  refine sum_le_sum fun d hd => (sum_le_sum fun l _ => sum_le_sum fun a _ => sum_le_sum fun l' _ => sum_le_sum fun x _ =>
    term hm hd l a l' x).trans_eq ?_
  simp only [sum_add_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true, ← mul_sum, sh, ← sum_mul]
  simp only [← M.eq_1, sq]
  simp only [M, mul_assoc, ← mul_sum]
  ring
end AllLive.Witness.Pass
