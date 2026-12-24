import AllLive.Proof.Facts.RateLag
/-! # The second moment of the filter's sum, term by term -/
noncomputable section
namespace AllLive.Proof.Rate
open Classical Common Function
open Finset hiding image
/-- The sum that the filter bounds. -/
def G (c : Ch) : ℤ := ∑ d ∈ lags, Q (σd d) c ^ 2
/-- Its part that reads no sign. -/
def D (c : Ch) : ℤ := ∑ d ∈ lags, ∑ a, c a ^ 2 * c (a + d) ^ 2
theorem Q_sq (d : Pl) (c : Ch) :
    Q (σd d) c ^ 2 = ∑ a, ∑ x, sg d a * sg d (a + x) * (c a * c (a + d) * c (a + x) * c (a + x + d)) := by
  rw [Q_σd, sq, sum_mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft a)]
  exact sum_congr rfl fun x _ => by simp only [Equiv.coe_addLeft]; ring
theorem ne_of_val {a b : Pl} (h : a.val ≠ b.val) : a ≠ b := fun e => h (congrArg _ e)
theorem S_G_four {p q r s : Pl} (pq : p ≠ q) (pr : p ≠ r) (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s) :
    S (fun c => c p * c q * c r * c s * G c) = 2 * (μ p q r s + μ p r q s + μ p s q r) * n4 := by
  simp only [G, mul_sum, S_sum, μ, ← sum_add_distrib, sum_mul]
  exact sum_congr rfl fun d hd => S_four_sq (σd_self hd) pq pr ps qr qs rs
variable {w : Ch → ℤ} (hw : Even w) in
include hw in
theorem S_G_two {p r : Pl} (pr : p ≠ r) : S (fun c => w c * (c p * c r) * G c) =
    2 * ∑ m, μ p m r m * S (fun c => w c * c p ^ 2 * c r ^ 2 * c m ^ 2) := by
  simp only [G, mul_sum, S_sum, μ, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun d hd => by rw [S_two_sq (σd_self hd) hw pr, mul_sum]
theorem S_G_even {w : Ch → ℤ} (hw : Even w) : S (fun c => w c * G c) = S (fun c => w c * D c) := by
  simp only [G, D, Q_sq, mul_sum, S_sum]
  refine sum_congr rfl fun d hd => sum_congr rfl fun a _ => ?_
  have hd' := mem_lags.1 hd
  rw [sum_eq_single 0 _ (by simp)]
  · exact S_congr fun c _ => by rw [add_zero, sg_sq]; ring
  intro x _ hx
  have h0 : x.val ≠ 0 := fun e => hx (Fin.ext e)
  have := a.2; have := x.2
  have e1 := add_cases a d; have e2 := add_cases a x; have e3 := add_cases (a + x) d
  by_cases h : a = a + x + d
  · have h' := congrArg Fin.val h
    refine S_odd (a + x) fun c => ?_
    rw [hw, flip_self, flip_ne (q := a) (ne_of_val (by omega)), flip_ne (q := a + d) (ne_of_val (by omega)),
      flip_ne (q := a + x + d) (ne_of_val (by omega))]; ring
  · refine S_odd a fun c => ?_
    rw [hw, flip_self, flip_ne (q := a + x) (ne_of_val (by omega)), flip_ne (q := a + d) (ne_of_val (by omega)),
      flip_ne (q := a + x + d) (Ne.symm h)]; ring
variable {d : Pl} (hd : d ∈ lags) (a : Pl)
include hd
/-- Two pairs that share a place. -/
theorem shared : sg d a * sg d (a + d) * S (fun c => c (a + d) ^ 2 * (c a * c (a + d + d)) * G c) = 2 * (n3 - n4) := by
  have hd' := mem_lags.1 hd; have := a.2
  have h8 : (128 : Pl).val = 128 := rfl
  have e1 := add_cases a d; have e2 := add_cases (a + d) d; have e3 := add_cases (a + d) 128
  have hw : Even fun c => c (a + d) ^ 2 := fun p c => flip_sq ..
  rw [S_G_two hw (ne_of_val (by omega)), mul_left_comm, mul_sum]
  simp only [← mul_assoc, sign_mid hd, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
  rw [S_four (a := a + d) (b := a) (c := a + d + d) (d := a + d + 128) (ne_of_val (by omega)) (ne_of_val (by omega))
    (ne_of_val (by omega)) (ne_of_val (by omega)) (ne_of_val (by omega)) (ne_of_val (by omega)), ← S_three (a := a + d) (b := a) (c := a + d + d) (ne_of_val (by omega)) (ne_of_val (by omega))
    (ne_of_val (by omega))]
  congr 2
  exact S_congr fun c hc => by
    linear_combination (c a ^ 2 * c (a + d + d) ^ 2) * sq_sq hc (a + d)
theorem term (x : Pl) : sg d a * sg d (a + x) * S (fun c => c a * c (a + d) * c (a + x) * c (a + x + d) * G c) =
    (if x = 0 then S (fun c => c a ^ 2 * c (a + d) ^ 2 * G c) - 4 * n4 else 0) + (if x = d then 2 * n3 - 6 * n4 else 0) +
      (if x = -d then 2 * n3 - 6 * n4 else 0) + (if x = 128 then -(4 * n4) else 0) + 4 * n4 := by
  have hd' := mem_lags.1 hd; have := a.2; have := x.2
  have h8 : (128 : Pl).val = 128 := rfl
  have hn := val_neg d
  have n0 : (0 : Pl) ≠ d := ne_of_val (by simp; omega)
  have n1 : (0 : Pl) ≠ -d := ne_of_val (by simp; omega)
  have n2 : d ≠ -d := ne_of_val (by omega)
  have n3' : d ≠ 128 := ne_of_val (by omega)
  have n4' : -d ≠ 128 := ne_of_val (by omega)
  by_cases x0 : x = 0
  · subst x0
    rw [if_pos rfl, if_neg n0, if_neg n1, if_neg (by decide), add_zero a, sg_sq, one_mul,
      S_congr (g := fun c => c a ^ 2 * c (a + d) ^ 2 * G c) fun c _ => by ring]; ring
  by_cases xd : x = d
  · subst xd
    rw [if_neg x0, if_pos rfl, if_neg n2, if_neg n3',
      S_congr (g := fun c => c (a + x) ^ 2 * (c a * c (a + x + x)) * G c) fun c _ => by ring, shared hd]; ring
  by_cases xn : x = -d
  · subst xn
    have := shared hd (a + -d)
    rw [neg_add_cancel_right] at this
    rw [if_neg x0, if_neg xd, if_pos rfl, if_neg n4', neg_add_cancel_right,
      S_congr (g := fun c => c a ^ 2 * (c (a + -d) * c (a + d)) * G c) fun c _ => by ring, mul_comm (sg d a), this]; ring
  have h0 : x.val ≠ 0 := fun e => x0 (Fin.ext e)
  have h1 : x.val ≠ d.val := fun e => xd (Fin.ext e)
  have h2 : x.val ≠ (-d).val := fun e => xn (Fin.ext e)
  have e1 := add_cases a d; have e2 := add_cases a x; have e3 := add_cases (a + x) d
  rw [S_G_four (ne_of_val (by omega)) (ne_of_val (by omega)) (ne_of_val (by omega)) (ne_of_val (by omega)) (ne_of_val (by omega))
    (ne_of_val (by omega)), if_neg x0, if_neg xd, if_neg xn]
  have s1 := sign_one hd a x; have s2 := sign_two hd a x x0; have s3 := sign_three hd a x x0
  split_ifs at s2 s3 ⊢ <;> linear_combination 2 * n4 * (s1 + s2 + s3)
omit hd a in
theorem S_G_sq : S (fun c => G c * G c) = S (fun c => D c * D c) + 127 * (256 * (4 * (n3 - n4) + 1008 * n4)) := by
  have hD : Even D := fun p c => by simp only [D, flip_sq]
  have e : ∀ c, G c * G c = ∑ d ∈ lags, ∑ a, ∑ x, sg d a * sg d (a + x) * (c a * c (a + d) * c (a + x) * c (a + x + d) * G c) :=
    fun c => by
      rw [show G c * G c = (∑ d ∈ lags, Q (σd d) c ^ 2) * G c from rfl]
      simp only [Q_sq, sum_mul, mul_assoc]
  have e' : S (fun c => D c * G c) = ∑ d ∈ lags, ∑ a, S (fun c => c a ^ 2 * c (a + d) ^ 2 * G c) := by
    simp only [D, sum_mul, S_sum]
  rw [← S_G_even hD, e']
  simp only [e, S_sum, S_mul]
  rw [sum_congr rfl fun d hd => sum_congr rfl fun a _ => sum_congr rfl fun x _ => term hd a x]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, card_lags, sum_sub_distrib,
    nsmul_eq_mul]
  push_cast; ring
end AllLive.Proof.Rate
