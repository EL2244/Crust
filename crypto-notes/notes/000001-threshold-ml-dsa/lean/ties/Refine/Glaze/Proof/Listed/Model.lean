import Refine.Glaze.Proof.Listed.Roots
/-! # A pass gives the model's check -/
noncomputable section
namespace Refine.Glaze.Listed
open Rust glaze Classical Finset
open Fips204 (R)
open Mldsa (intProduct)
open _root_.Glaze _root_.Glaze.Proof
open KeyCheck (part selfAdjoint K1 K3 value_sum value_norm tdiv_near root_add sd_eq avg_sq sq_real product_zero)
open Nonce (adjoint get_fin ofFn_get)

def share (ρ : Row) (p : ℕ) : ℝ := if p < ρ.l then ρ.v₁.2 / ρ.v₁.1 else if p = ρ.l then ρ.v₀.2 / ρ.v₀.1 else ρ.v₂.2 / ρ.v₂.1
/-- Gamma in real numbers. -/
def exact (ρ : Row) (x : List R) (D : ℤ) : Elt :=
  fun k => ∑ p ∈ range (ρ.l + ρ.k), share ρ p * Nonce.real (intProduct (adjoint x[p]!) x[p]!) (D * D) k
variable {ρ : Row} {x : List R} {D : ℤ} {κ : R} {g : ℕ → ℤ} {S : ℝ}
theorem Row.In.real (h : ρ.In) : (0 < (ρ.v₁.2 : ℝ) ∧ 0 < (ρ.v₁.1 : ℝ)) ∧ (0 < (ρ.v₀.2 : ℝ) ∧ 0 < (ρ.v₀.1 : ℝ)) ∧
    0 < (ρ.v₂.2 : ℝ) ∧ 0 < (ρ.v₂.1 : ℝ) := by exact_mod_cast h.pos
theorem dev_sq (h : ρ.In) (p : Fin (ρ.l + ρ.k)) : ((model ρ x D κ S).dev p ^ 2)⁻¹ = share ρ p := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩ := h.real
  simp only [model, share]
  split_ifs <;> rw [Real.sq_sqrt (by positivity), inv_div]
theorem load_eq (h : ρ.In) (j) : (model ρ x D κ S).load j = ∑ p : Fin (ρ.l + ρ.k), share ρ p * ‖value (Nonce.real x[p.val]! D) j‖ ^ 2 :=
  sum_congr rfl fun p _ => by rw [← dev_sq (x := x) (D := D) (κ := κ) (S := S) h p, div_eq_mul_inv, mul_comm]; rfl
theorem value_exact (h : ρ.In) (j : Fin 256) : value (exact ρ x D) j = (model ρ x D κ S).load j := by
  unfold exact
  rw [load_eq h, value_sum,
    ← Fin.sum_univ_eq_sum_range (fun p => (share ρ p : ℂ) * value (Nonce.real (intProduct (adjoint x[p]!) x[p]!) (D * D)) j)]
  push_cast
  exact sum_congr rfl fun p _ => by rw [value_norm]; push_cast; rfl
theorem load_mean (h : ρ.In) : avg (model ρ x D κ S).load = exact ρ x D 0 := by
  unfold exact
  rw [← Fin.sum_univ_eq_sum_range (fun p => share ρ p * Nonce.real (intProduct (adjoint x[p]!) x[p]!) (D * D) 0), avg]
  simp only [load_eq h]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum, mul_div_assoc]
  congr 1
  refine (avg_value_sq _).trans ?_
  rw [sq_real, Nonce.real, product_zero, _root_.sq]
theorem exact_adjoint (h : ρ.In) : SelfAdjoint (exact ρ x D) := adjoint_of_real (value_exact (κ := default) (S := 0) h)
theorem load_sd (h : ρ.In) : sd (model ρ x D κ S).load = √(2 * ∑ t ∈ Ico 1 128, co (exact ρ x D) t ^ 2) := by
  rw [sd_eq, avg_sq (value_exact h), load_mean h, squares (exact_adjoint h), add_sub_cancel_left]
theorem gamma_near (h : ρ.In) (hD : 0 < D) (t : ℕ) (ht : t < 128) : |((gamma ρ x D)[t]! : ℤ) - 2 ^ 64 * co (exact ρ x D) t| ≤ 3 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩ := h.pos
  have lk := h.sizes.1
  let k : Fin 256 := ⟨t, by omega⟩
  have h1 := tdiv_near (part x 0 ρ.l k * (ρ.v₁.2 * 2 ^ 64)) (ρ.v₁.1 * D ^ 2) (by positivity)
  have h0 := tdiv_near (part x ρ.l (ρ.l + 1) k * (ρ.v₀.2 * 2 ^ 64)) (ρ.v₀.1 * D ^ 2) (by positivity)
  have h2 := tdiv_near (part x (ρ.l + 1) (ρ.l + ρ.k) k * (ρ.v₂.2 * 2 ^ 64)) (ρ.v₂.1 * D ^ 2) (by positivity)
  have e : 2 ^ 64 * exact ρ x D k = (part x 0 ρ.l k * (ρ.v₁.2 * 2 ^ 64) : ℤ) / (ρ.v₁.1 * D ^ 2 : ℤ) +
      (part x ρ.l (ρ.l + 1) k * (ρ.v₀.2 * 2 ^ 64) : ℤ) / (ρ.v₀.1 * D ^ 2 : ℤ) +
      (part x (ρ.l + 1) (ρ.l + ρ.k) k * (ρ.v₂.2 * 2 ^ 64) : ℤ) / (ρ.v₂.1 * D ^ 2 : ℤ) := by
    unfold exact part
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le (ρ.l + 1)) (by omega), ← sum_Ico_consecutive _ (Nat.zero_le ρ.l) (Nat.le_succ _)]
    push_cast
    rw [mul_add, mul_add, mul_sum, mul_sum, mul_sum, sum_mul, sum_mul, sum_mul, sum_div, sum_div, sum_div]
    congr 1
    congr 1
    all_goals refine sum_congr rfl fun p hp => ?_
    all_goals have := mem_Ico.1 hp
    · rw [share, if_pos this.2, Nonce.real]; simp only [div_eq_mul_inv, mul_inv]; ring
    · rw [share, if_neg (by omega), if_pos (by omega), Nonce.real]; simp only [div_eq_mul_inv, mul_inv]; ring
    · rw [share, if_neg (by omega), if_neg (by omega), Nonce.real]; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [show co (exact ρ x D) t = exact ρ x D k from co_val _ k, e, gamma, ofFn_get _ t (by omega), Int.cast_add, Int.cast_add]
  rw [abs_le] at h0 h1 h2 ⊢
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

theorem leaves (h : ρ.In) (hD : 0 < D) (k4 : K4 ρ ((gamma ρ x D)[·]!)) : ρ.tau * avg (model ρ x D κ S).load +
    ρ.spread / 100 * sd (model ρ x D κ S).load ≤ 2 * ρ.half / 2 ^ 64 - 1 / 2 ^ 54 - 0.016 ^ 2 := by
  rw [load_mean h, load_sd h, ← co_val (exact ρ x D) 0, Fin.val_zero]
  have near := gamma_near (x := x) h hD
  generalize co (exact ρ x D) = γ at near ⊢
  change ∀ t < 128, |(((fun t : ℕ => (gamma ρ x D)[t]!) t : ℤ) : ℝ) - _| ≤ 3 at near
  generalize (fun t : ℕ => (gamma ρ x D)[t]!) = g at near k4
  have k := k4.2
  have v := sqrt_lt (2 * ∑ t ∈ Ico 1 128, g t ^ 2)
  have r0 := Int.sqrt_nonneg (2 * ∑ t ∈ Ico 1 128, g t ^ 2)
  rw [room, show (2 ^ 72 / 10 ^ 6 : ℤ) = 4722366482869645 by decide] at k
  generalize (2 * ∑ t ∈ Ico 1 128, g t ^ 2).sqrt = r at k v r0
  have r0 : (0 : ℝ) ≤ r := by exact_mod_cast r0
  have a1 : √2 * √(∑ t ∈ Ico 1 128, (g t : ℝ) ^ 2) ≤ r + 1 := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast v.le⟩
  have a2 : √2 * √(∑ t ∈ Ico 1 128, (2 ^ 64 * γ t - g t) ^ 2) ≤ 48 := by
    rw [← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : ∑ t ∈ Ico 1 128, (2 ^ 64 * γ t - g t) ^ 2 ≤ ∑ _t ∈ Ico 1 128, (3 : ℝ) ^ 2 := sum_le_sum fun t ht => by
      rw [← sq_abs, abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) (near t (mem_Ico.1 ht).2) 2
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul] at this
    norm_num at this ⊢; linarith
  have a3 := root_add (Ico 1 128) (fun t => (g t : ℝ)) fun t => 2 ^ 64 * γ t - g t
  simp only [add_sub_cancel, mul_pow, ← mul_sum] at a3
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at a3
  have a5 := mul_le_mul_of_nonneg_left a3 (Real.sqrt_nonneg 2)
  rw [Real.sqrt_mul (by norm_num)]
  have a4 := (abs_le.1 (near 0 (by norm_num))).1
  generalize g 0 = z at a4 k
  obtain ⟨-, -, t0, t1, s0, s1⟩ := h.sizes
  have t0 : (32 : ℝ) ≤ ρ.tau := by exact_mod_cast t0
  have t1 : (ρ.tau : ℝ) ≤ 60 := by exact_mod_cast t1
  have s0 : (2 ^ 12 : ℝ) ≤ ρ.spread := by exact_mod_cast s0
  have s1 : (ρ.spread : ℝ) ≤ 5490 := by exact_mod_cast s1
  have k : ρ.spread * (r : ℝ) ≤ 100 * (2 * ρ.half - 4722366482869645 - 2 ^ 12 - ρ.tau * z) := by exact_mod_cast k
  have a6 : 2 ^ 64 * (√2 * √(∑ t ∈ Ico 1 128, γ t ^ 2)) ≤ r + 49 := by linarith
  generalize √2 * √(∑ t ∈ Ico 1 128, γ t ^ 2) = σ at a6 ⊢
  have b1 : ρ.spread * (2 ^ 64 * σ) ≤ ρ.spread * (r + 49) := mul_le_mul_of_nonneg_left a6 (by linarith)
  have b2 : ρ.tau * (2 ^ 64 * γ 0) ≤ ρ.tau * (z + 3) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  norm_num at b1 b2 k ⊢
  nlinarith

theorem floor_ge (a b : ℤ) (hb : 0 < b) : (a : ℝ) / b - 1 ≤ (a / b : ℤ) := by
  have : (a : ℝ) < ((a / b : ℤ) + 1) * b := by exact_mod_cast Int.lt_ediv_add_one_mul_self a hb
  have hb : (0 : ℝ) < b := by exact_mod_cast hb
  rw [sub_le_iff_le_add, div_le_iff₀ hb]; exact this.le
theorem reserve_real (h : ρ.In) : let ω := (model ρ x D κ S).reserve
    0 ≤ ω ∧ ω ≤ 1 / 8 ∧ 1 / (1 - ω) ≤ cover ρ / 2 ^ 64 + 1 / 2 ^ 60 := by
  obtain ⟨⟨a, b⟩, -, e, f⟩ := h.real
  obtain ⟨⟨a', b'⟩, -, e', f'⟩ := h.pos
  obtain ⟨-, c, d⟩ := h.reserve
  have c : 8 * (32 * (ρ.smooth : ℝ) ^ 2 * ρ.v₁.2) ≤ ρ.v₁.1 := by exact_mod_cast c
  have d : 8 * (1200 ^ 2 * (ρ.v₂.2 : ℝ)) ≤ ρ.v₂.1 := by exact_mod_cast d
  intro ω
  have w : ω = max (32 * (ρ.smooth : ℝ) ^ 2 * ρ.v₁.2 / ρ.v₁.1) (1200 ^ 2 * (ρ.v₂.2 : ℝ) / ρ.v₂.1) := by
    rw [← div_div_eq_mul_div (32 * _), ← div_div_eq_mul_div (1200 ^ 2)]; rfl
  have w0 : 0 ≤ ω := w ▸ le_max_of_le_left (by positivity)
  have w1 : ω ≤ 1 / 8 := w ▸ max_le (by rw [div_le_iff₀ b]; linarith) (by rw [div_le_iff₀ f]; linarith)
  refine ⟨w0, w1, ?_⟩
  have r : 2 ^ 64 * ω - 1 ≤ reserve ρ := by
    have p := floor_ge (32 * ρ.smooth ^ 2 * ρ.v₁.2 * 2 ^ 64) _ b'
    have q := floor_ge (1200 ^ 2 * ρ.v₂.2 * 2 ^ 64) _ f'
    rw [reserve, Int.tdiv_eq_ediv_of_nonneg (by positivity), Int.tdiv_eq_ediv_of_nonneg (by positivity), Int.cast_max, w,
      mul_max_of_nonneg _ _ (by positivity), ← max_sub_sub_right]
    push_cast at p q
    refine max_le_max (le_trans (le_of_eq ?_) p) (le_trans (le_of_eq ?_) q) <;> ring
  obtain ⟨r0, r1⟩ := reserve_le h
  obtain ⟨c0, c1⟩ := cover_le h
  have k : (2 ^ 64 * 2 ^ 64 : ℝ) ≤ (cover ρ + 1) * (2 ^ 64 - reserve ρ) := by
    have := Int.lt_ediv_add_one_mul_self (2 ^ 64 * 2 ^ 64) (show 0 < 2 ^ 64 - reserve ρ by omega)
    rw [← Int.tdiv_eq_ediv_of_nonneg (by positivity)] at this
    exact_mod_cast this.le
  have c0 : (2 ^ 64 : ℝ) ≤ cover ρ := by exact_mod_cast c0
  have c1 : (cover ρ : ℝ) ≤ 5 * 2 ^ 62 := by exact_mod_cast c1
  have k2 := k.trans (mul_le_mul_of_nonneg_left (show (2 ^ 64 - reserve ρ : ℝ) ≤ 2 ^ 64 * (1 - ω) + 1 by linarith) (by linarith))
  rw [div_le_iff₀ (by linarith)]
  norm_num at k2 c1 ⊢
  nlinarith

/-- The target lies near S times the root of the larger of a and 2^-20. -/
theorem target_ge (h : ρ.In) (w : weight g ≤ 2 ^ 58) (hS : |ρ.scale / 2 ^ 64 - S| ≤ 1 / 2 ^ 10) (z : ℕ) {L ι : ℝ} (L0 : 0 ≤ L)
    (near : 2 ^ 48 * (2 ^ 64 * L) - 2 ^ 63 ≤ atRoot g z) (hι : ι ≤ cover ρ / 2 ^ 64 + 1 / 2 ^ 60) :
    0 < S ∧ S / 2 ^ 10 - 1 / 2 ≤ target ρ g z / 2 ^ 32 ∧ S * √(L * ι) - 1 / 2 ≤ target ρ g z / 2 ^ 32 := by
  obtain ⟨c0, c1⟩ := cover_le h
  have c0 : (2 ^ 64 : ℝ) ≤ cover ρ := by exact_mod_cast c0
  have c1 : (cover ρ : ℝ) ≤ 5 * 2 ^ 62 := by exact_mod_cast c1
  have top : (atRoot g z : ℝ) ≤ (2 ^ 48 + 19) * 2 ^ 58 := by
    exact_mod_cast (abs_le.1 ((atRoot_le g z).trans (mul_le_mul_of_nonneg_left w (by norm_num)))).2
  have y := floor_ge (atRoot g z) (2 ^ 48) (by norm_num)
  have q1 := (abs_le.1 (square_le h w z)).2
  have q2 := (abs_le.1 (rounded_near (atRoot g z / 2 ^ 48 * cover ρ) 64 (by norm_num))).1
  rw [target]
  generalize atRoot g z / 2 ^ 48 = Y at *
  generalize rounded (Y * cover ρ) 64 = T at *
  have q2 : -2 ^ 63 ≤ 2 ^ 64 * (T : ℝ) - Y * cover ρ := by exact_mod_cast q2
  have y' : 2 ^ 64 * L - 2 ^ 16 ≤ Y := by push_cast at y; norm_num at y near ⊢; linarith
  have L1 : L ≤ 1 := by norm_num at near top; linarith
  have m1 := mul_le_mul_of_nonneg_right y' (show (0 : ℝ) ≤ cover ρ by linarith)
  have m2 := mul_le_mul_of_nonneg_left hι L0
  have a : L * ι ≤ T / 2 ^ 64 + 1 / 2 ^ 46 := by norm_num at m1 m2 q2 c1 ⊢; nlinarith
  have Q1 : T ≤ max T (2 ^ 44) ∧ 2 ^ 44 ≤ max T (2 ^ 44) ∧ max T (2 ^ 44) ≤ 2 ^ 60 := by omega
  generalize max T (2 ^ 44) = Q at *
  have r1 := sqrt_lt (Q * 2 ^ 64)
  have r2 : 2 ^ 54 ≤ (Q * 2 ^ 64).sqrt + 1 := (abs_le_of_sq_le_sq' (by omega) (by have := Int.sqrt_nonneg (Q * 2 ^ 64); omega)).2
  have r3 : (Q * 2 ^ 64).sqrt ≤ 2 ^ 62 := sqrt_le (by norm_num) (by omega)
  generalize (Q * 2 ^ 64).sqrt = r at *
  have t := floor_ge (ρ.scale / 2 ^ 20 * r) (2 ^ 76) (by norm_num)
  have s := floor_ge ρ.scale (2 ^ 20) (by norm_num)
  obtain ⟨-, -, -, -, n0, n1⟩ := h.numbers
  have n0 : (2 ^ 82 : ℝ) ≤ ρ.scale := by exact_mod_cast n0
  have n1 : (ρ.scale : ℝ) < 2 ^ 85 := by exact_mod_cast n1
  generalize ρ.scale / 2 ^ 20 = s' at *
  generalize s' * r / 2 ^ 76 = t' at *
  have r1 : (Q : ℝ) * 2 ^ 64 ≤ (r + 1) ^ 2 := by exact_mod_cast r1.le
  have r2 : (2 ^ 54 : ℝ) ≤ r + 1 := by exact_mod_cast r2
  have r3 : (r : ℝ) ≤ 2 ^ 62 := by exact_mod_cast r3
  have Q0 : (T : ℝ) ≤ Q := by exact_mod_cast Q1.1
  obtain ⟨S0, S1⟩ := abs_le.1 hS
  have Sp : 1 ≤ S ∧ S ≤ 2 ^ 22 := by norm_num at S0 S1 n0 n1 ⊢; constructor <;> linarith
  have root : √(L * ι) ≤ (r + 1) / 2 ^ 64 + 1 / 2 ^ 36 := Real.sqrt_le_iff.2
    ⟨by norm_num at r2 ⊢; linarith, by norm_num at a r1 r2 ⊢; nlinarith⟩
  have m3 := mul_le_mul_of_nonneg_right (show 2 ^ 44 * S - 2 ^ 35 ≤ (s' : ℝ) by push_cast at s; norm_num at s S0 ⊢; linarith)
    (show (0 : ℝ) ≤ r by linarith)
  have m4 := mul_le_mul_of_nonneg_left root (show 0 ≤ S by linarith)
  have m5 := mul_le_mul_of_nonneg_left r2 (show 0 ≤ S by linarith)
  push_cast at t
  norm_num at t m3 m4 m5 r3 Sp ⊢
  refine ⟨by linarith, by nlinarith, by nlinarith⟩

/-- The coefficients of kappa below 128. -/
def lifted (ρ : Row) (g : ℕ → ℤ) (t : ℕ) : ℤ := if t = 0 then cut ρ g 0 +
  (1 - ((range 128).inf' (by simp) fun z => atRoot (cut ρ g) z - 2 ^ 16 * target ρ g z) / 2 ^ 48) else cut ρ g t
theorem kappa_get (t : ℕ) (ht : t < 128) : (kappa ρ g)[t]! = lifted ρ g t := by
  rw [kappa, KeyCheck.selfAdjoint, ofFn_get _ t (by omega), if_pos ht, getElem!_pos _ t (by simpa using ht)]
  simp only [List.getElem_map, List.getElem_range, lifted]
theorem lifted_ge (z : ℕ) (hz : z < 128) : 2 ^ 16 * target ρ g z + 2 ^ 48 ≤ atRoot (lifted ρ g) z := by
  have a := inf'_le (fun z => atRoot (cut ρ g) z - 2 ^ 16 * target ρ g z) (mem_range.2 hz)
  have e : ∑ t ∈ Ico 1 128, lifted ρ g t * cosine t z = ∑ t ∈ Ico 1 128, cut ρ g t * cosine t z :=
    sum_congr rfl fun t ht => by rw [lifted, if_neg (by have := mem_Ico.1 ht; omega)]
  rw [atRoot, e, lifted, if_pos rfl]
  conv at a => rhs; rw [atRoot]
  omega
theorem first (h : ρ.In) (w : weight g ≤ 2 ^ 58) (k0 : ¬ (29524 : ℤ) < |(kappa ρ g)[0]!|) : K1 (kappa ρ g) := by
  refine ⟨by rw [getElem!_pos _ 0 (by norm_num)] at k0; exact not_lt.1 k0, fun t ht => ?_⟩
  have t0 : t.val ≠ 0 := fun e => ht (Fin.ext e)
  have := t.isLt
  have c (u : ℕ) (h0 : u ≠ 0) : |lifted ρ g u| ≤ 364 := by rw [lifted, if_neg h0]; exact (cut_le h w).2 u h0
  by_cases a : t.val < 128
  · rw [get_fin, kappa_get _ a]; exact c _ t0
  · have := c (256 - t.val) (by omega)
    rw [kappa, KeyCheck.selfAdjoint, Fin.getElem_fin, Vector.getElem_ofFn, if_neg a]
    split
    · norm_num
    · rename_i b
      have b : t.val ≠ 128 := b
      rw [abs_neg, getElem!_pos _ (256 - t.val) (by simp; omega)]
      simpa only [List.getElem_map, List.getElem_range, lifted] using this

theorem passes : Passes := by
  intro ρ x D κ g S h _ hD e hS M near
  simp only [check] at e
  split_ifs at e with k4 k0 k3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e)
  have g0 := (abs_nonneg _).trans (gamma_le (x := x) h hD 0 (by norm_num))
  have w := weight_le h g0 k4
  have k1 := first h w k0
  obtain ⟨w0, w1, w2⟩ := reserve_real (x := x) (D := D) (κ := kappa ρ ((gamma ρ x D)[·]!)) (S := S) h
  have adj : SelfAdjoint M.kappa := KeyCheck.adjoint_of _ S
  have main (j) : 0 < S ∧ (2 : ℝ)⁻¹ ^ 10 ≤ (value M.kappa j).re ∧ √(M.load j * (1 / (1 - M.reserve))) ≤ (value M.kappa j).re := by
    obtain ⟨z, hz, both⟩ := at_root j
    have a := both (exact_adjoint (x := x) (D := D) h)
    rw [value_exact (κ := kappa ρ ((gamma ρ x D)[·]!)) (S := S) h, Complex.ofReal_re] at a
    have b := (abs_le.1 (atRoot_near ((gamma ρ x D)[·]!) (fun t => 2 ^ 64 * co (exact ρ x D) t) 3 (gamma_near h hD) z)).1
    simp only [mul_assoc (2 ^ 64 : ℝ), ← mul_sum] at b
    rw [mul_left_comm 2 (2 ^ 64 : ℝ), ← mul_add, ← a] at b
    have w' : (weight ((gamma ρ x D)[·]!) : ℝ) ≤ 2 ^ 58 := by exact_mod_cast w
    obtain ⟨S0, t1, t2⟩ := target_ge h w hS z (L := M.load j) (sum_nonneg fun _ _ => by positivity)
      (by norm_num at b w' ⊢; linarith) w2
    have c := (abs_le.1 (atRoot_near (lifted ρ ((gamma ρ x D)[·]!)) (fun t => S * co M.kappa t) 0 (fun t ht => by
      rw [show co M.kappa t = M.kappa ⟨t, by omega⟩ from co_val _ ⟨t, _⟩, ← kappa_get t ht]
      show |_ - S * (_ / S)| ≤ 0
      rw [mul_div_cancel₀ _ S0.ne', get_fin, sub_self, abs_zero]) z)).2
    simp only [mul_assoc S, ← mul_sum] at c
    rw [mul_left_comm 2 S, ← mul_add, ← both adj] at c
    have d : (2 ^ 16 * target ρ ((gamma ρ x D)[·]!) z + 2 ^ 48 : ℝ) ≤ atRoot (lifted ρ ((gamma ρ x D)[·]!)) z := by exact_mod_cast lifted_ge z hz
    have f : (weight (lifted ρ ((gamma ρ x D)[·]!)) : ℝ) ≤ 2 ^ 17 := by
      have : ∑ t ∈ Ico 1 128, |lifted ρ ((gamma ρ x D)[·]!) t| ≤ 127 * 364 := (sum_le_card_nsmul _ _ 364 fun t ht => by
        have := mem_Ico.1 ht
        rw [lifted, if_neg (by omega)]; exact (cut_le h w).2 t (by omega)).trans (by simp)
      rw [kappa_get 0 (by norm_num)] at k0
      exact_mod_cast show weight _ ≤ 2 ^ 17 by rw [weight]; omega
    refine ⟨S0, le_of_mul_le_mul_left ?_ S0, le_of_mul_le_mul_left ?_ S0⟩ <;> norm_num at c d f t1 t2 ⊢ <;> linarith
  have S0 := (main 0).1
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩ := h.pos
  have sz := h.sizes
  have p := KeyCheck.pads ρ.toRow x D ((List.range 128).map (lifted ρ ((gamma ρ x D)[·]!))) S M.reserve ⟨by omega, by omega, by omega, by omega, b, a, f, e⟩ S0
  refine ⟨k1, k3, ⟨fun j => ?_, w0, by linarith, div_nonneg (by exact_mod_cast h.numbers.1) S0.le⟩, adj, fun j => (main j).2.1,
    fun j => ?_, p.2.1 k3, (leaves h hD k4).trans ?_⟩
  · obtain ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩ := h.real
    show 0 < if j.val < ρ.l then √((ρ.v₁.1 : ℝ) / ρ.v₁.2) else if j.val = ρ.l then √((ρ.v₀.1 : ℝ) / ρ.v₀.2) else √((ρ.v₂.1 : ℝ) / ρ.v₂.2)
    split_ifs
    exacts [Real.sqrt_pos.2 (div_pos b a), Real.sqrt_pos.2 (div_pos d c), Real.sqrt_pos.2 (div_pos f e)]
  · rw [div_eq_mul_one_div]
    exact (Real.sqrt_le_iff.1 (main j).2.2).2
  · linarith [(abs_le.1 near).2]

end Refine.Glaze.Listed
