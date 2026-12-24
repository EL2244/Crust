import Common.Regularity.Proof.WindowsTop
/-! # Packing: a box of small side holds at most one element of an ideal

If each nonzero element of an ideal has a coefficient of size r or more, then the intervals of r values in which the
coefficients lie determine the element. So a sum of products over the ideal is at most the 256th power of the sum, over
intervals, of the largest value of the envelope. -/
noncomputable section
namespace Common.Regularity.Windows
open Classical Finset _root_.Common.Regularity.Num _root_.Common.Regularity.Slots _root_.Common.Regularity.Ring
attribute [local irreducible] ideal

/-- The number of the interval of r values that holds x, with the interval 0 around 0. -/
def bin (r : ℕ) (x : Fq) : ℤ := (x.valMinAbs + (r / 2 : ℕ)) / r

theorem bin_spec {r : ℕ} (r2 : 2 ≤ r) (x : Fq) :
    r * bin r x ≤ x.valMinAbs + (r / 2 : ℕ) ∧ x.valMinAbs + (r / 2 : ℕ) < r * bin r x + r := by
  have r0 : (0 : ℤ) < r := by exact_mod_cast (by omega : 0 < r)
  have e := Int.mul_ediv_add_emod (x.valMinAbs + (r / 2 : ℕ)) r
  have a := Int.emod_nonneg (x.valMinAbs + (r / 2 : ℕ)) r0.ne'
  have b := Int.emod_lt_of_pos (x.valMinAbs + (r / 2 : ℕ)) r0
  unfold bin
  constructor <;> linarith

theorem bin_far {r : ℕ} (r2 : 2 ≤ r) (x : Fq) (h : bin r x ≠ 0) :
    r * (bin r x).natAbs ≤ 2 * x.valMinAbs.natAbs := by
  obtain ⟨a, b⟩ := bin_spec r2 x
  have h2 : 2 * ((r / 2 : ℕ) : ℤ) ≤ r ∧ (r : ℤ) ≤ 2 * ((r / 2 : ℕ) : ℤ) + 1 := by omega
  have r0 : (2 : ℤ) ≤ r := by exact_mod_cast r2
  generalize bin r x = k at *
  generalize x.valMinAbs = v at *
  generalize ((r / 2 : ℕ) : ℤ) = h' at *
  zify
  rcases lt_or_gt_of_ne h with k0 | k0
  · have : v < 0 := by nlinarith
    rw [abs_of_neg k0, abs_of_neg this]
    nlinarith
  · have : 0 < v := by nlinarith
    rw [abs_of_pos k0, abs_of_pos this]
    nlinarith

theorem bin_size {r : ℕ} (r2 : 2 ≤ r) (x : Fq) : (bin r x).natAbs ≤ 4190208 := by
  by_cases h : bin r x = 0
  · simp [h]
  · have a := bin_far r2 x h
    have b : x.valMinAbs.natAbs ≤ 4190208 := ZMod.natAbs_valMinAbs_le x
    nlinarith

theorem valMinAbs_bin {r : ℕ} (r2 : 2 ≤ r) (x : Fq) : ((bin r x : ℤ) : Fq).valMinAbs = bin r x := by
  have := bin_size r2 x
  exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by simp only [Set.mem_Ioc, q]; push_cast; omega⟩

theorem near_of_bin {r : ℕ} (r2 : 2 ≤ r) {x y : Fq} (h : ((bin r x : ℤ) : Fq) = bin r y) :
    (x - y).valMinAbs.natAbs < r := by
  have e : bin r x = bin r y := by rw [← valMinAbs_bin r2 x, h, valMinAbs_bin r2 y]
  obtain ⟨a, b⟩ := bin_spec r2 x
  obtain ⟨c, d⟩ := bin_spec r2 y
  rw [e] at a b
  have m := ZMod.natAbs_min_of_le_div_two q (x - y).valMinAbs (x.valMinAbs - y.valMinAbs) (by push_cast; simp)
    (ZMod.natAbs_valMinAbs_le _)
  omega

theorem packing {psi : Fq → ℝ} (hs : Shape psi) {s r : ℕ} (large : Large s r 1) (r2 : 2 ≤ r) {κ : ℝ} (κ0 : 0 ≤ κ)
    (hκ : ∀ x : Fq, x ≠ 0 → psi x ≤ κ / (x.valMinAbs.natAbs : ℝ) ^ 2) {J : Finset (Fin 256)} (hJ : #J = s) :
    total psi J ≤ (1 + 16 * κ / r ^ 2) ^ 256 := by
  have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  let wt : ℕ → ℝ := fun n => if n = 0 then 1 else 4 * κ / r ^ 2 * ((n : ℝ) ^ 2)⁻¹
  have w0 (n : ℕ) : 0 ≤ wt n := by simp only [wt]; split_ifs <;> positivity
  have le (x : Fq) : psi x ≤ wt ((bin r x : ℤ) : Fq).valMinAbs.natAbs := by
    rw [valMinAbs_bin r2]
    simp only [wt]
    split_ifs with h
    · exact (hs.2 x).2
    · have f : (r : ℝ) * (bin r x).natAbs ≤ 2 * x.valMinAbs.natAbs := by
        exact_mod_cast bin_far r2 x (by omega)
      have k0 : (0 : ℝ) < (bin r x).natAbs := by exact_mod_cast Nat.pos_of_ne_zero h
      have n0 : (0 : ℝ) < x.valMinAbs.natAbs := by nlinarith
      refine (hκ x fun e => by simp [e] at n0).trans ?_
      generalize ((bin r x).natAbs : ℝ) = k at *
      generalize (x.valMinAbs.natAbs : ℝ) = n at *
      rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (r * k) ^ 2 ≤ (2 * n) ^ 2 := by gcongr
      nlinarith
  have inj : Set.InjOn (fun (x : Fin 256 → Fq) (e : Fin 256) => ((bin r (x e) : ℤ) : Fq)) (ideal J) := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨e, he⟩ := card_pos.1 (large J hJ _ (sub_mem (mem_coe.1 hx) (mem_coe.1 hy)) (sub_ne_zero.2 hne))
    exact absurd (mem_filter.1 he).2 (not_le.2 (near_of_bin r2 (congrFun hxy e)))
  refine (sum_le_sum fun x _ => prod_le_prod₀ (fun e _ => (hs.2 _).1) fun e _ => le (x e)).trans
    ((sum_le_pow _ inj (φ := fun z => wt z.valMinAbs.natAbs) fun z => w0 _).trans ?_)
  refine pow_le_pow_left₀ (sum_nonneg fun _ _ => w0 _) ((sum_size_le q wt w0).trans ?_) _
  have t := sum_Ioc_inv_sq_le_sub (α := ℝ) one_ne_zero (show 1 ≤ 4190208 by norm_num)
  have u : ∑ n ∈ Ioc (0 : ℕ) 4190208, ((n : ℝ) ^ 2)⁻¹ ≤ 2 := by
    rw [← sum_Ioc_consecutive _ (Nat.zero_le 1) (show 1 ≤ 4190208 by norm_num), Nat.Ioc_succ_singleton, sum_singleton]
    have : (0 : ℝ) ≤ ((4190208 : ℕ) : ℝ)⁻¹ := by positivity
    simp only [zero_add, Nat.cast_one, one_pow, inv_one] at t ⊢
    linarith
  rw [show q / 2 = 4190208 from rfl, sum_congr rfl fun n hn => if_neg (mem_Ioc.1 hn).1.ne', ← mul_sum,
    show wt 0 = 1 from if_pos rfl]
  have := mul_le_mul_of_nonneg_left u (show 0 ≤ 4 * κ / r ^ 2 by positivity)
  rw [show 16 * κ / r ^ 2 = 2 * (4 * κ / r ^ 2 * 2) by ring]
  linarith

/-- Each nonzero element that lives in at most t slots has a coefficient above B, if 256! B^256 is under q^(256 - t). -/
theorem large_one {s t B : ℕ} (hs : s ≤ t) (ht : t ≤ 255) (hB : (256 : ℕ).factorial * B ^ 256 < q ^ (256 - t)) :
    Large s (B + 1) 1 :=
  Few.large (d := 256) (n := 1) rfl (by decide +kernel) (by decide +kernel) (by omega)
    (hB.trans_le (Nat.pow_le_pow_right (by norm_num [q]) (by omega))) fun c hc => Nat.pos_of_ne_zero fun e => by
      simp [e] at hc

end Common.Regularity.Windows
