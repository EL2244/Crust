import Glaze.Links.Proof.Stored
import Glaze.Links.Proof.Figures

/-! # Lost marks on a set-up that stored

The hull lies under a root, so the product over the lists of one verifier is at most `ϑ_F^f` times a root of the product of its
slots. A tangent to the root at `V` is a line in each slot. -/

noncomputable section

namespace Glaze.Links

open Finset Glaze.Lasting
open scoped Classical

theorem one_le_log {K : ℝ} (hK : 2 ≤ K) : 1 ≤ Real.logb 2 K := by
  rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]
  exact hK

theorem root_range {K : ℝ} (hK : 2 ≤ K) : 0 ≤ 1 / Real.logb 2 K ∧ 1 / Real.logb 2 K ≤ 1 :=
  have := one_le_log hK
  ⟨one_div_nonneg.2 (by linarith), (div_le_one (by linarith)).2 this⟩

/-- The points `(K^g, 2^g)` lie on a concave root, so the lines between them lie under it. -/
theorem hull_le_root {K x : ℝ} (hK : 2 ≤ K) (hx : 1 ≤ x) : hull K x ≤ x ^ (1 / Real.logb 2 K) := by
  have K1 : 1 < K := by linarith
  have K0 : 0 < K := by linarith
  have x0 : 0 < x := by linarith
  have L1 := one_le_log hK
  have two : K ^ (1 / Real.logb 2 K) = 2 := by
    have e : (2 : ℝ) ^ Real.logb 2 K = K := Real.rpow_logb two_pos (by norm_num) K0
    calc K ^ (1 / Real.logb 2 K) = ((2 : ℝ) ^ Real.logb 2 K) ^ (1 / Real.logb 2 K) := by rw [e]
      _ = 2 := by rw [← Real.rpow_mul zero_le_two, mul_one_div_cancel (by linarith), Real.rpow_one]
  obtain ⟨γ0, γ1⟩ := root_range hK
  have h1 : K ^ ⌊Real.logb K x⌋₊ ≤ x := by
    rw [← Real.rpow_natCast, ← Real.le_logb_iff_rpow_le K1 x0]
    exact Nat.floor_le (Real.logb_nonneg K1 hx)
  have h2 : x < K ^ (⌊Real.logb K x⌋₊ + 1) := by
    rw [← Real.rpow_natCast, ← Real.logb_lt_iff_lt_rpow K1 x0, Nat.cast_succ]
    exact Nat.lt_floor_add_one _
  rw [hull]
  generalize ⌊Real.logb K x⌋₊ = g at h1 h2 ⊢
  generalize 1 / Real.logb 2 K = γ at two γ0 γ1 ⊢
  have pow : ∀ k : ℕ, (K ^ k) ^ γ = 2 ^ k := fun k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul K0.le, mul_comm, Real.rpow_mul K0.le, two, Real.rpow_natCast]
  have gap : 0 < K ^ (g + 1) - K ^ g := by linarith
  set l := (x - K ^ g) / (K ^ (g + 1) - K ^ g) with el
  have l0 : 0 ≤ l := div_nonneg (by linarith) gap.le
  have l1 : l ≤ 1 := (div_le_one gap).2 (by linarith)
  have ex : (1 - l) * K ^ g + l * K ^ (g + 1) = x := by
    have : l * (K ^ (g + 1) - K ^ g) = x - K ^ g := div_mul_cancel₀ _ gap.ne'
    linarith
  have := (Real.concaveOn_rpow γ0 γ1).2 (x := K ^ g) (y := K ^ (g + 1)) (pow_pos K0 _).le (pow_pos K0 _).le
    (sub_nonneg.2 l1) l0 (by ring)
  simp only [smul_eq_mul] at this
  rw [ex, pow, pow, pow_succ] at this
  linarith

/-- A root lies under its tangent at `V`. -/
theorem root_le_tangent {γ x V : ℝ} (γ0 : 0 ≤ γ) (γ1 : γ ≤ 1) (x0 : 0 ≤ x) (V0 : 0 < V) :
    x ^ γ ≤ V ^ γ * (1 - γ + γ / V * x) := by
  have d0 : 0 ≤ x / V := div_nonneg x0 V0.le
  have := rpow_one_add_le_one_add_mul_self (s := x / V - 1) (by linarith) γ0 γ1
  rw [add_sub_cancel] at this
  calc x ^ γ = V ^ γ * (x / V) ^ γ := by rw [← Real.mul_rpow V0.le d0, mul_div_cancel₀ _ V0.ne']
    _ ≤ V ^ γ * (1 + γ * (x / V - 1)) := mul_le_mul_of_nonneg_left this (Real.rpow_nonneg V0.le _)
    _ = _ := by ring

theorem lostStoredClaim : LostStoredClaim := by
  intro V f n b F Fresh _ ε σ t₀ v S B τ h hB
  have hε : 0 ≤ ε := le_trans (by unfold chance; positivity) (hB [] fun _ => ∅)
  have hK := (two_le_base h).le
  have hθ : 1 ≤ thetaLost n b F := one_le_pow₀ (one_le_column h)
  have V0 : (0 : ℝ) < V := by exact_mod_cast (v []).pos
  have root : ∀ (E H : Fin n → Finset (Fin (2 ^ b))) (Y : Finset (Fin n)) (x : ℕ), x ≤ F → (∀ c, c ∈ Y ∨ (E c).card ≤ (H c).card + x) →
      ∏ c ∈ Yᶜ, (1 + odds F (H c)) ≤ thetaLost n b F * gain E ^ (1 / Real.logb 2 (2 ^ b / (2 * F + 1))) := fun E H Y x hx hE =>
    (link_line h _ hx hE).trans (mul_le_mul_of_nonneg_left
      ((hull_eq hK _).ge.trans (hull_le_root hK (one_le_gain (fun _ => 0) E))) (by linarith))
  obtain ⟨γ0, γ1⟩ := root_range hK
  rw [phiStored]
  generalize 1 / Real.logb 2 (2 ^ b / (2 * F + 1)) = γ at root γ0 γ1 ⊢
  generalize thetaLost n b F = θ at root hθ ⊢
  have C0 : 0 ≤ θ ^ f * (V : ℝ) ^ γ := mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg V0.le _)
  have lift0 : ∀ (u : Fin V) (N : Link V f 1 → ℝ), (∀ p, 0 ≤ N p) → 0 ≤ lift 0 1 u N := fun u N N0 =>
    prod_nonneg fun _ _ => add_nonneg le_rfl (mul_nonneg zero_le_one (sum_nonneg fun _ _ => N0 _))
  refine chance_le C0 hε fun _ => ?_
  have ε0 : 0 ≤ ε * Fintype.card Fresh := by positivity
  have := (after_shown_of (Φ := fun N => θ ^ f * (V : ℝ) ^ γ * (1 - γ + γ / V * ∑ u, lift 0 1 u N))
    (fun s => ∀ j, s.fails (v s.view, j, 0) ≤ F ∨ (v s.view, j, 0) ∈ s.stored) v S (fun _ _ => 0) B τ
    (fun h J => sum_le_of_chance (hB h J)) (fun N N0 => mul_nonneg C0 (add_nonneg (by linarith)
      (mul_nonneg (by positivity) (sum_nonneg fun u _ => lift0 u N N0)))) fun s H N hS ok live => by
      have N0 : ∀ p, 0 ≤ N p := fun p => (hS p).1
      have each : ∀ j, (if j ∈ S s.view then ∏ c ∈ (s.known (v s.view, j, 0))ᶜ, (1 + odds F (H (v s.view, j, 0) c)) else 1) ≤
          θ * N (v s.view, j, 0) ^ γ := fun j => by
        split_ifs with hj
        · obtain ⟨E, h1, -, h3⟩ := (hS _).2.2.1 (live j hj)
          exact (root E _ _ _ (live j hj) h3).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (gain_nonneg E) h1 γ0) (by linarith))
        · refine one_le_mul_of_one_le_of_one_le hθ (Real.one_le_rpow ((ok j).elim (fun l => ?_) (hS _).2.2.2) γ0)
          obtain ⟨E, h1, -⟩ := (hS _).2.2.1 l
          exact (one_le_gain (fun _ => 0) E).trans h1
      refine (prod_le_prod₀ (fun j _ => ?_) fun j _ => each j).trans ?_
      · split_ifs
        exacts [prod_nonneg fun _ _ => add_nonneg zero_le_one (odds_nonneg _ _), zero_le_one]
      have e : ∏ j, N (v s.view, j, 0) = lift 0 1 (v s.view) N := by simp [lift]
      rw [prod_mul_distrib, Fin.prod_const, Real.finsetProd_rpow _ _ fun j _ => N0 _, e, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((root_le_tangent γ0 γ1 (lift0 _ N N0) V0).trans ?_) (pow_nonneg (by linarith) _)
      have := single_le_sum (f := fun u => lift 0 1 u N) (fun u _ => lift0 u N N0) (mem_univ (v s.view))
      gcongr).play σ (fun N N0 p => by
      choose α β β0 hαβ using fun u : Fin V => lift_affine' (le_refl (0 : ℝ)) zero_le_one u N0 p
      refine ⟨ε * Fintype.card Fresh * (θ ^ f * (V : ℝ) ^ γ * (1 - γ + γ / V * ∑ u, α u)),
        ε * Fintype.card Fresh * (θ ^ f * (V : ℝ) ^ γ * (γ / V * ∑ u, β u)),
        mul_nonneg ε0 (mul_nonneg C0 (mul_nonneg (by positivity) (sum_nonneg fun u _ => β0 u))), fun N' hN' => ?_⟩
      simp only [hαβ _ N' hN', sum_add_distrib, ← sum_mul]
      ring) t₀ Book.start _ _ slots_start
  rw [← univ_eq_cell (all := inferInstance), card_univ] at this
  refine this.trans_eq ?_
  simp only [lift_one, Nat.cast_one, mul_one, zero_add, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_mul_cancel₀ _ V0.ne', sub_add_cancel, mul_one]

/-- A bound on `φ_F` from `p / k ≤ log₂ (2^11 / (2 F + 1))` and a fraction `t` over `ϑ_F^f`. -/
theorem phiStored_lt {V : ℕ} (W f F p k : ℕ) (t c : ℚ) (hV : V ≤ W)
    (h : 1 ≤ W ∧ 0 < p ∧ 0 < k ∧ F < 2 ^ 11 ∧ 2 ^ p * (2 * F + 1) ^ k ≤ (2 ^ 11) ^ k ∧
      ((1 + (F + 1) / (2 ^ 11 - F) : ℚ) ^ 31) ^ f ≤ t ∧ 0 ≤ t ∧ 0 ≤ c ∧ t ^ p * W ^ k < c ^ p) : phiStored V f 31 11 F < c := by
  obtain ⟨W1, p0, k0, -, hp, ht, t0, c0, hc⟩ := h
  have p0' : (0 : ℝ) < p := by exact_mod_cast p0
  have k0' : (0 : ℝ) < k := by exact_mod_cast k0
  have W1' : (1 : ℝ) ≤ W := by exact_mod_cast W1
  have low : (p / k : ℝ) ≤ Real.logb 2 (2 ^ 11 / (2 * F + 1)) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    refine le_of_pow_le_pow_left₀ k0.ne' (by positivity) ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (p / k : ℝ)), ← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ k0'.ne', Real.rpow_natCast,
      div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast hp
  have up : 1 / Real.logb 2 (2 ^ 11 / (2 * F + 1)) ≤ (k / p : ℝ) :=
    (one_div_le_one_div_of_le (by positivity) low).trans_eq (one_div_div _ _)
  have r1 : (V : ℝ) ^ (1 / Real.logb 2 (2 ^ 11 / (2 * F + 1))) ≤ (W : ℝ) ^ (k / p : ℝ) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg V) (Nat.cast_le.2 hV) (one_div_nonneg.2 (le_trans (by positivity) low))).trans
      (Real.rpow_le_rpow_of_exponent_le W1' up)
  have r2 : thetaLost 31 11 F ^ f ≤ t := by
    have := (Rat.cast_le (K := ℝ)).2 ht
    push_cast at this
    exact this
  have t0' : (0 : ℝ) ≤ t := by exact_mod_cast t0
  refine (mul_le_mul r2 r1 (Real.rpow_nonneg (Nat.cast_nonneg V) _) t0').trans_lt
    (lt_of_pow_lt_pow_left₀ p (by exact_mod_cast c0) ?_)
  rw [mul_pow, ← Real.rpow_natCast ((W : ℝ) ^ (k / p : ℝ)), ← Real.rpow_mul (by linarith), div_mul_cancel₀ _ p0'.ne',
    Real.rpow_natCast]
  exact_mod_cast hc

theorem row_stored (F p k p' k' : ℕ) (t c c' : ℚ) {one cap : ℝ} (e : (c : ℝ) ≤ one) (e' : (c' : ℝ) ≤ cap)
    (h : 2 * (2 * F + 1) < 2 ^ 11 ∧
      (1 ≤ 9 ∧ 0 < p ∧ 0 < k ∧ F < 2 ^ 11 ∧ 2 ^ p * (2 * F + 1) ^ k ≤ (2 ^ 11) ^ k ∧
        ((1 + (F + 1) / (2 ^ 11 - F) : ℚ) ^ 31) ^ 16 ≤ t ∧ 0 ≤ t ∧ 0 ≤ c ∧ t ^ p * (9 : ℕ) ^ k < c ^ p) ∧
      (1 ≤ 9216 ∧ 0 < p' ∧ 0 < k' ∧ F < 2 ^ 11 ∧ 2 ^ p' * (2 * F + 1) ^ k' ≤ (2 ^ 11) ^ k' ∧
        ((1 + (F + 1) / (2 ^ 11 - F) : ℚ) ^ 31) ^ 16 ≤ t ∧ 0 ≤ t ∧ 0 ≤ c' ∧ t ^ p' * (9216 : ℕ) ^ k' < c' ^ p')) :
    2 * (2 * F + 1) < 2 ^ 11 ∧ phiStored 9 16 31 11 F < one ∧ ∀ R ≤ 2 ^ 10, phiStored (9 * R) 16 31 11 F < cap :=
  ⟨h.1, (phiStored_lt 9 16 F p k t c le_rfl h.2.1).trans_le e,
    fun R hR => (phiStored_lt 9216 16 F p' k' t c' (by omega) h.2.2).trans_le e'⟩

theorem storedFigures : StoredFigures := by
  refine ⟨?_, fun N T R h1 h2 h3 h4 => ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨row_stored 0 11 1 11 1 1.27396 1.56 2.93 (by norm_num) (by norm_num) (by decide +kernel),
      row_stored 1 160 17 47 5 1.62317 2.05 4.29 (by norm_num) (by norm_num) (by decide +kernel),
      row_stored 2 26 3 269 31 2.06833 2.67 5.93 (by norm_num) (by norm_num) (by decide +kernel),
      row_stored 4 86 11 86 11 3.35962 4.45 10.8 (by norm_num) (by norm_num) (by decide +kernel),
      row_stored 8 235 34 76 11 8.87664 12.2 33.3 (by norm_num) (by norm_num) (by decide +kernel),
      row_stored 16 107 18 125 21 62.3239 90.2 289 (by norm_num) (by norm_num) (by decide +kernel),
      row_stored 64 23 6 111 28 8793143 15600000 88000000 (lt_up _ 10 239 (by norm_num) (by decide +kernel)).le
        (lt_up _ 5 132 (by norm_num) (by decide +kernel)).le (by decide +kernel)⟩
  · have all : ∀ T ∈ range 33, (((1 + ((0 : ℕ) + 1) / (2 ^ 11 - (0 : ℕ)) : ℚ) ^ 31) ^ (T - 1) ≤ 1.01526 ^ (T - 1)) ∧
        ((1.01526 : ℚ) ^ (T - 1)) ^ 11 * ((33 - T) * 1024 : ℕ) ^ 1 < 3.3 ^ 11 := by decide +kernel
    obtain ⟨a1, a2⟩ := all T (mem_range.2 (by omega))
    have := phiStored_lt ((33 - T) * 1024) (T - 1) 0 11 1 (1.01526 ^ (T - 1)) 3.3
      (Nat.mul_le_mul (show N - T + 1 ≤ 33 - T by omega) h4)
      ⟨by omega, by norm_num, by norm_num, by norm_num, by norm_num, a1, by positivity, by norm_num, a2⟩
    simpa using this

end Glaze.Links

end
