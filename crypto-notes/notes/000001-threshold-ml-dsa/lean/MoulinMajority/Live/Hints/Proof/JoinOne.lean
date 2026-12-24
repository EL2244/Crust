import MoulinMajority.Live.Hints.Proof.JoinBase
/-! # The weight of good vectors under one challenge -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Moulin.Proof MoulinMajority.Correct Classical Shared.Games Real
open scoped ENNReal

/-- The numbers that the tables give, and the line G (1 - v / V) under the weight of good vectors. -/
structure Figures (α β : ZMod 1024 → ℝ) (m : ℕ) (lo hi η V M₀ M₁ z G : ℝ) : Prop where
  low : lo ≤ cum (gen 1 0 ^ 1536) m
  high : cum (gen 1 1 ^ 1536) m ≤ hi
  at0 : heavy α β η 0 m ≤ M₀
  atV : heavy α β η V m ≤ M₁
  signs : 0 ≤ lo ∧ 0 ≤ hi ∧ 0 ≤ η ∧ 0 < V ∧ V ≤ 400000000 ∧ 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ z ∧ 0 ≤ G
  left : G + (1 + 1 / 2 ^ 40) * (8192 * M₀ / (1 + η) ^ 56 + z + 8192 * 0.025 * hi) ≤ (1 - 1 / 2 ^ 40) * (8192 * lo)
  right : (1 + 1 / 2 ^ 40) * (8192 * M₁ / (1 + η) ^ 56 + z + 8192 * 0.025 * hi) ≤ (1 - 1 / 2 ^ 40) * (8192 * lo)

theorem exp_half {t : ℝ} {m : ℕ} (h : m * 0.6931471808 ≤ t) : exp (-t) ≤ 1 / 2 ^ m := by
  have := log_two_lt_d9
  rw [one_div, ← exp_log (show (0 : ℝ) < 2 ^ m by positivity), ← exp_neg, log_pow, exp_le_exp]
  have : (0 : ℝ) ≤ m := by positivity
  nlinarith
theorem far_le {s S T T' : ℝ} {m : ℕ} (hs : 0 < s) (hS : s ≤ S) (h0 : 0 ≤ T') (hT : T' ≤ T) (h : m * 0.6931471808 * (2 * S ^ 2) ≤ T' ^ 2) :
    exp (-T ^ 2 / (2 * s ^ 2)) ≤ 1 / 2 ^ m := by
  rw [neg_div]
  refine exp_half ?_
  rw [le_div_iff₀ (by positivity)]
  have : (0 : ℝ) ≤ m * 0.6931471808 := by positivity
  calc _ ≤ m * 0.6931471808 * (2 * S ^ 2) := by gcongr
    _ ≤ T' ^ 2 := h
    _ ≤ _ := by gcongr
theorem wide_sum (sm : Smooth) {L : Fin (6 * 256) → ℝ} (cap : ∀ i, |L i| ≤ 192500) (len : ∑ i, L i ^ 2 ≤ 1536 * 400000000) :
    ∑ i, 2 * exp (-(261119 - |L i|) ^ 2 / (2 * s₂ ^ 2)) ≤ 0.0228 := by
  have s0 : 0 < s₂ := lt_of_lt_of_le (by norm_num) sm.2.2.2.1
  have one (i) : 2 * exp (-(261119 - |L i|) ^ 2 / (2 * s₂ ^ 2)) ≤ 2 / 2 ^ 22 + 2 / 2 ^ 11 / 165000 ^ 2 * L i ^ 2 := by
    rcases le_total |L i| 165000 with h | h
    · have := far_le (m := 22) (T := 261119 - |L i|) (T' := 96119) s0 sm.2.2.2.2 (by norm_num) (by linarith) (by norm_num)
      have := sq_nonneg (L i)
      nlinarith
    · have := far_le (m := 11) (T := 261119 - |L i|) (T' := 68619) s0 sm.2.2.2.2 (by norm_num) (by linarith [cap i]) (by norm_num)
      have : (165000 : ℝ) ^ 2 ≤ L i ^ 2 := by rw [← sq_abs (L i)]; gcongr
      nlinarith
  refine (sum_le_sum fun i _ => one i).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; nlinarith
theorem cancel {g : ℝ≥0∞} {a b c G : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hG : 0 ≤ G) (h : .ofReal a ≤ g + .ofReal b) (e : G + b ≤ a + c) :
    .ofReal G ≤ g + .ofReal c := by
  refine (ENNReal.add_le_add_iff_right (a := .ofReal b) ENNReal.ofReal_ne_top).1 ?_
  rw [← ENNReal.ofReal_add hG hb, add_right_comm]
  exact (ENNReal.ofReal_le_ofReal e).trans ((ENNReal.ofReal_add ha hc).trans_le (add_le_add h le_rfl))
theorem low_total {m : ℕ} {r} (h : Low m r) : total r ≤ 16 * m := by
  refine le_trans (sum_le_sum fun i _ => ?_) ((mul_sum ..).symm.trans_le (Nat.mul_le_mul_left 16 h))
  unfold bin; omega
theorem all_offsets {f : Fin 8192 → ℝ≥0∞} {x : ℝ} (h : ∀ n, f n ≤ .ofReal x) : ∑ n, f n ≤ .ofReal (8192 * x) := by
  refine (sum_le_sum fun n _ => h n).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num)]; simp

/-- The mean square that bounds the fixed parts at all offsets. -/
def reach (u : Vec 6 ℤ) (κ : Reals) : ℝ := 35 / 34 * (∑ i, ((u i : ℝ) + -κ.2 i) ^ 2) / 1536 + 35 * 512 ^ 2

theorem one_challenge (cnt : Counting) (pl : PlacesEq) (spr : Spread) (pr : Products) (sm : Smooth) {a b : List ℕ} (cr : Crossing a b)
    {m lo hi η V M₀ M₁ z G} (fig : Figures (fun r => a.getD (cls r) 0 / 2 ^ 40) (fun r => b.getD (cls r) 0 / 2 ^ 72) m lo hi η V M₀ M₁ z G)
    {A : Mat} (ev : Smoothing.Even (1 / 2 ^ 40) 69000 165 A) (ap : Apart (16 * m) z A) (rho k c) {κ : Reals} (small : Small κ)
    (cap : ∀ i, |tilt A k c i| ≤ 170000) :
    .ofReal G ≤ (ideal κ fun z => ind (Good rho A k c z)) + .ofReal (G * reach (tilt A k c) κ / V) := by
  obtain ⟨lo0, hi0, η0, V0, V4, M00, M10, z0, G0⟩ := fig.signs
  obtain ⟨u, hu⟩ : ∃ u, tilt A k c = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = reach u κ := ⟨_, rfl⟩
  rw [hu] at cap ⊢; rw [← hv]
  have ε₁ : (0 : ℝ) ≤ 1 - 1 / 2 ^ 40 := by norm_num
  have ε₂ : (0 : ℝ) ≤ 1 + 1 / 2 ^ 40 := by norm_num
  have τ0 : 0 ≤ 1 / (1 + η) ^ 56 := div_nonneg zero_le_one (pow_nonneg (by linarith) _)
  have U0 : 0 ≤ ∑ i, ((u i : ℝ) + -κ.2 i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have v0 : 0 ≤ v := hv ▸ add_nonneg (div_nonneg (mul_nonneg (by norm_num) U0) (by norm_num)) (by norm_num)
  rcases le_total V v with big | fits
  · refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
    rw [le_div_iff₀ V0]; exact mul_le_mul_of_nonneg_left big G0
  obtain ⟨Φ, Φ3, mx, env⟩ := cr
  obtain ⟨at', sp⟩ := spr (-scale c (Common.image A k))
  set W := -scale c (Common.image A k)
  replace sp (Ψ : (Fin (6 * 256) → ZMod 1024) → ℝ≥0∞) : mean (unif (Vec 6 Fq)) (fun w => Ψ (base W w)) = under at' Ψ := sp Ψ
  have e (z n) : places A k c z n = base W (Common.image A z) + step A n := funext fun i => pl A k c z n i
  have capR (i) : |(u i : ℝ)| ≤ 170000 := by exact_mod_cast cap i
  have near (i) : |(u i : ℝ) + -κ.2 i| ≤ 192500 := (abs_add_le ..).trans (by rw [abs_neg]; linarith [capR i, small.2.1 i])
  have slip2 (n i) : |slips A n i| ≤ 512 := (abs_add_le ..).trans (by linarith [cnt.1 (rot (n.val : ZMod 512) (column A 0) i), cnt.1 (rot (n.val / 512 : ℕ) (column A 1) i)])
  have leanEq (n i) : lean A k c κ n i = (u i + -κ.2 i) + slips A n i := by rw [lean, hu]; ring
  have αβ (r : ZMod 1024) : (0 : ℝ) ≤ a.getD (cls r) 0 / 2 ^ 40 ∧ (0 : ℝ) ≤ b.getD (cls r) 0 / 2 ^ 72 := 
    ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num), div_nonneg (Nat.cast_nonneg _) (by norm_num)⟩
  have high (n) : under at' (fun r => ind (Low m (r + step A n))) ≤ .ofReal hi :=
    (pr.2.2.2.2 at' (step A n) fun r => ind (Low m r)).trans_le ((pr.2.1 _ m).trans (ENNReal.ofReal_le_ofReal fig.high))
  have t0 : .ofReal ((1 - 1 / 2 ^ 40) * (8192 * lo)) ≤ ideal κ fun z => ∑ n, ind (Low m (places A k c z n)) := by
    rw [ideal_sum, show (1 - 1 / 2 ^ 40) * (8192 * lo) = ∑ _n : Fin 8192, (1 - 1 / 2 ^ 40) * lo by simp; ring,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg ε₁ lo0]
    refine sum_le_sum fun n _ => ?_
    simp only [e]
    refine le_trans ?_ (uniform_ge ev sm sp κ fun r => ind (Low m (r + step A n)))
    rw [ENNReal.ofReal_mul (by norm_num), pr.2.2.2.2 at' (step A n) fun r => ind (Low m r)]
    exact mul_le_mul_right ((ENNReal.ofReal_le_ofReal fig.low).trans (pr.1 _ m)) _
  have line : heavy (fun r => a.getD (cls r) 0 / 2 ^ 40) (fun r => b.getD (cls r) 0 / 2 ^ 72) η v m ≤ (1 - v / V) * M₀ + v / V * M₁ := by
    have p : v / V ≤ 1 := (div_le_one V0).2 fits
    have := (pr.2.2.2.1 m _ _ η η0 αβ).2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 V0.le) (sub_nonneg.2 p) (div_nonneg v0 V0.le) (sub_add_cancel ..)
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ V0.ne'] at this
    refine this.trans (add_le_add (mul_le_mul_of_nonneg_left fig.at0 (sub_nonneg.2 p)) (mul_le_mul_of_nonneg_left fig.atV (div_nonneg v0 V0.le)))
  have t1 : (ideal κ fun z => ∑ n, ind (Low m (places A k c z n) ∧ 56 ≤ #{i | Crosses (places A k c z n i) (lean A k c κ n i) (z.2 i - κ.2 i)})) ≤
      .ofReal (8192 * (1 / (1 + η) ^ 56 * ((1 + 1 / 2 ^ 40) * ((1 - v / V) * M₀ + v / V * M₁)))) := by
    rw [ideal_sum]
    refine all_offsets fun n => ?_
    simp only [e]
    refine (hints_le ev sm sp κ (fun r x => (Φ3 r x).1) mx (Low m) (step A n) (lean A k c κ n) η0).trans ?_
    rw [ENNReal.ofReal_mul τ0, ENNReal.ofReal_mul ε₂,
      pr.2.2.2.2 at' (step A n) fun r => ind (Low m r) * ∏ i, .ofReal (1 + η * Φ (r i) (lean A k c κ n i))]
    refine mul_le_mul_right (mul_le_mul_right ((pr.2.2.1 _ m Φ _ _ η v _ η0 Φ3 αβ env (fun i => ?_) ?_).trans (ENNReal.ofReal_le_ofReal line)) _) _
    · rw [leanEq]; exact (abs_add_le ..).trans (by linarith [near i, slip2 n i])
    · have this (i) : lean A k c κ n i ^ 2 ≤ 35 / 34 * ((u i : ℝ) + -κ.2 i) ^ 2 + 35 * 512 ^ 2 := by
        have s : slips A n i ^ 2 ≤ 512 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (slip2 n i) 2
        rw [leanEq]; nlinarith [sq_nonneg ((u i : ℝ) + -κ.2 i - 34 * slips A n i)]
      refine (sum_le_sum fun i _ => this i).trans_eq ?_
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hv, reach]
      push_cast; ring
  have t2 : (ideal κ fun z => ∑ n, ∑ n' with n' < n, ind (total (places A k c z n) ≤ 16 * m ∧ total (places A k c z n') ≤ 16 * m)) ≤
      .ofReal ((1 + 1 / 2 ^ 40) * z) := by
    rw [ENNReal.ofReal_mul (by norm_num)]
    refine le_trans ?_ (mul_le_mul_right (ap at') _)
    simp only [ideal_sum, mul_sum, e]
    exact sum_le_sum fun n _ => sum_le_sum fun n' _ =>
      uniform_le ev sm sp κ fun r => ind (total (r + step A n) ≤ 16 * m ∧ total (r + step A n') ≤ 16 * m)
  have t3 : (ideal κ fun z => ∑ n, ind (Low m (places A k c z n) ∧ (Long z ∨ Wide u z))) ≤ .ofReal (8192 * ((1 + 1 / 2 ^ 40) * (0.025 * hi))) := by
    rw [ideal_sum]
    refine all_offsets fun n => ?_
    simp only [e]
    have split (z : Pair) (P : Prop) : ind (P ∧ (Long z ∨ Wide u z)) ≤ ∑ j, ind P * ind ((379991 : ℝ) ≤ |z.1 j - κ.1 j|) +
        ∑ i, ind P * ind (261119 - |(u i : ℝ) + -κ.2 i| ≤ |z.2 i - κ.2 i|) := by
      rw [ind_and, ← mul_sum, ← mul_sum, ← mul_add]
      refine mul_le_mul_right ((ind_or_le ..).trans (add_le_add (le_trans (ind_mono fun ⟨j, h⟩ => ⟨j, mem_univ j, ?_⟩) (ind_exists_mem_le univ _))
        (le_trans (ind_mono fun ⟨i, h⟩ => ⟨i, mem_univ i, ?_⟩) (ind_exists_mem_le univ _)))) _
      · have : (524091 : ℝ) ≤ |(z.1 j : ℝ)| := by exact_mod_cast h
        linarith [abs_sub_abs_le_abs_sub (z.1 j : ℝ) (κ.1 j), small.1 j]
      · have : (261119 : ℝ) ≤ |(z.2 i : ℝ) - u i| := by exact_mod_cast h
        have := abs_sub (z.2 i - κ.2 i) ((u i : ℝ) + -κ.2 i)
        rw [show z.2 i - κ.2 i - ((u i : ℝ) + -κ.2 i) = z.2 i - u i by ring] at this
        linarith
    refine (ideal_mono κ fun z => split z _).trans ?_
    rw [ideal_add, ideal_sum, ideal_sum]
    refine (add_le_add (sum_le_sum fun j _ => long_part ev sm sp κ (fun r => ind (Low m (r + step A n))) j (by norm_num))
      (sum_le_sum fun i _ => wide_part ev sm sp κ (fun r => ind (Low m (r + step A n))) i (by linarith [near i]))).trans ?_
    have two (x : ℝ) : 0 ≤ 2 * exp x := mul_nonneg zero_le_two (exp_pos _).le
    simp only [← mul_sum (a := ENNReal.ofReal (1 + 1 / 2 ^ 40))]
    rw [← mul_add, ← sum_mul, ← sum_mul, ← add_mul, ENNReal.ofReal_mul ε₂, ENNReal.ofReal_mul (p := 0.025) (by norm_num),
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ => two _, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => two _,
      ← ENNReal.ofReal_add (sum_nonneg fun _ _ => two _) (sum_nonneg fun _ _ => two _)]
    refine mul_le_mul_right (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (high n)) _
    have w := wide_sum sm near (by rw [hv, reach] at fits; nlinarith)
    have l := far_le (m := 21) (T := 379991) (lt_of_lt_of_le (by norm_num) sm.2.1) sm.2.2.1 (by norm_num) le_rfl (by norm_num)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; linarith
  have p : v / V ≤ 1 := (div_le_one V0).2 fits
  have p0 : 0 ≤ v / V := div_nonneg v0 V0.le
  have mix0 : 0 ≤ (1 - v / V) * M₀ + v / V * M₁ := add_nonneg (mul_nonneg (sub_nonneg.2 p) M00) (mul_nonneg p0 M10)
  have b₁ := mul_nonneg (show (0 : ℝ) ≤ 8192 by norm_num) (mul_nonneg τ0 (mul_nonneg ε₂ mix0))
  have b₂ := mul_nonneg ε₂ z0
  have b₃ := mul_nonneg (show (0 : ℝ) ≤ 8192 by norm_num) (mul_nonneg ε₂ (mul_nonneg (show (0 : ℝ) ≤ 0.025 by norm_num) hi0))
  refine cancel (a := (1 - 1 / 2 ^ 40) * (8192 * lo)) (b := 8192 * (1 / (1 + η) ^ 56 * ((1 + 1 / 2 ^ 40) * ((1 - v / V) * M₀ + v / V * M₁))) +
    (1 + 1 / 2 ^ 40) * z + 8192 * ((1 + 1 / 2 ^ 40) * (0.025 * hi))) (mul_nonneg ε₁ (by linarith)) (add_nonneg (add_nonneg b₁ b₂) b₃)
    (div_nonneg (mul_nonneg G0 v0) V0.le) G0 ?_ ?_
  · refine t0.trans ((ideal_mono κ fun z => cnt.2 rho A k c κ z (16 * m) (Low m) fun _ => low_total).trans ?_)
    rw [ideal_add, ideal_add, ideal_add, ENNReal.ofReal_add (add_nonneg b₁ b₂) b₃, ENNReal.ofReal_add b₁ b₂, hu,
      ← add_assoc, ← add_assoc]
    exact add_le_add (add_le_add (add_le_add le_rfl t1) t2) t3
  · have l := mul_le_mul_of_nonneg_left fig.left (sub_nonneg.2 p)
    have r := mul_le_mul_of_nonneg_left fig.right p0
    rw [mul_div_assoc G]
    generalize v / V = x at l r ⊢
    simp only [div_eq_mul_inv _ ((1 + η) ^ 56)] at l r ⊢
    generalize ((1 + η) ^ 56)⁻¹ = y at l r ⊢
    nlinarith
end MoulinMajority.Live.Hints
