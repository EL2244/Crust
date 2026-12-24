import Refine.Glaze.Statement.Parts.Listed
import Refine.Glaze.Proof.KeyCheck.Model
import Refine.Glaze.Proof.Rotation.Cosine
/-! # Sizes in the key check -/
noncomputable section
namespace Refine.Glaze.Listed
open Rust glaze Classical Finset
open Fips204 (R)
open Mldsa (intProduct)
open KeyCheck (part selfAdjoint K1 K3 product_zero)
open Nonce (adjoint get_fin ofFn_get sq_range)

theorem cos_at (a b : ℕ) (ha : a < 512) :
    |((Rotation.cossin (2 ^ 39 * a)).1 : ℝ) - 2 ^ 48 * Real.cos (Real.pi * (512 * b + a) / 256)| ≤ 19 := by
  have h := (Rotation.Cosine.cossin_err (v := 2 ^ 39 * a) (by omega)).1
  have e : Real.pi * (512 * b + a) / 256 = 2 * Real.pi * ((2 ^ 39 * a : ℕ) : ℝ) / 2 ^ 48 + b * (2 * Real.pi) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
  rw [e, Real.cos_add_nat_mul_two_pi]
  exact h
theorem cos_err (t z : ℕ) : |(cosine t z : ℝ) - 2 ^ 48 * Real.cos (Real.pi * t * (2 * z + 1) / 256)| ≤ 19 := by
  have e : (t : ℝ) * (2 * z + 1) = 512 * (t * (2 * z + 1) / 512 : ℕ) + (t * (2 * z + 1) % 512 : ℕ) := by
    exact_mod_cast (Nat.div_add_mod _ 512).symm
  have h := cos_at (t * (2 * z + 1) % 512) (t * (2 * z + 1) / 512) (Nat.mod_lt _ (by norm_num))
  rw [← e, ← mul_assoc] at h
  unfold cosine
  with_reducible exact h
theorem cos_le (t z : ℕ) : |cosine t z| ≤ 2 ^ 48 + 19 := by
  have h := abs_le.1 (cos_err t z)
  have a := Real.cos_le_one (Real.pi * t * (2 * z + 1) / 256)
  have b := Real.neg_one_le_cos (Real.pi * t * (2 * z + 1) / 256)
  have : |(cosine t z : ℝ)| ≤ 2 ^ 48 + 19 := abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  exact_mod_cast this
/-- The mass of a self-adjoint element. -/
def weight (p : ℕ → ℤ) : ℤ := |p 0| + 2 * ∑ t ∈ Ico 1 128, |p t|
theorem atRoot_le (p : ℕ → ℤ) (z : ℕ) : |atRoot p z| ≤ (2 ^ 48 + 19) * weight p := by
  have : |∑ t ∈ Ico 1 128, p t * cosine t z| ≤ (2 ^ 48 + 19) * ∑ t ∈ Ico 1 128, |p t| := by
    rw [mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (cos_le t z) (abs_nonneg _))
  have a := abs_nonneg (p 0)
  rw [atRoot, weight]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_two, abs_of_pos (by norm_num : (0 : ℤ) < 2 ^ 48)]
  linarith

theorem part_zero (x : List R) (a b : ℕ) : part x a b 0 = ∑ j ∈ Ico a b, Glaze.sq x[j]!.toList :=
  sum_congr rfl fun _ _ => product_zero _
theorem part_nonneg (x : List R) (a b : ℕ) : 0 ≤ part x a b 0 := by
  rw [part_zero]; exact sum_nonneg fun _ _ => Nonce.sq_nonneg' _
theorem part_le (x : List R) (a b : ℕ) (i : Fin 256) : |part x a b i| ≤ part x a b 0 := by
  rw [part_zero, part]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have := Nonce.mass_le (a := x[j]!) (b := adjoint x[j]!) (s := 1) i i.isLt (Nonce.sq_nonneg' x[j]!)
    (by rw [Nonce.sq_adjoint]; ring_nf; rfl)
  rw [get_fin]
  exact (Nonce.product_le _ _ _ i.isLt).trans (by linarith)
theorem tdiv_le {a b c d : ℤ} (h : |a| ≤ b) (hc : 0 ≤ c) (hd : 0 < d) : |(a * c).tdiv d| ≤ (b * c).tdiv d := by
  have b0 := (abs_nonneg a).trans h
  rw [Fx.abs_tdiv _ _ (a * c).natAbs d.natAbs (Int.natCast_natAbs _) (Int.natCast_natAbs _), Int.natCast_div, Int.natCast_natAbs,
    Int.natCast_natAbs, abs_of_pos hd, Int.tdiv_eq_ediv_of_nonneg (by positivity), abs_mul, abs_of_nonneg hc]
  exact Int.ediv_le_ediv hd (mul_le_mul_of_nonneg_right h hc)

variable {ρ : Row} {x : List R} {D : ℤ} {g : ℕ → ℤ}
theorem Row.In.pos (h : ρ.In) : (0 < ρ.v₁.2 ∧ 0 < ρ.v₁.1) ∧ (0 < ρ.v₀.2 ∧ 0 < ρ.v₀.1) ∧ 0 < ρ.v₂.2 ∧ 0 < ρ.v₂.1 := by
  have a := h.variances ρ.v₁ (by simp)
  have b := h.variances ρ.v₀ (by simp)
  have c := h.variances ρ.v₂ (by simp)
  omega
theorem gamma_le (h : ρ.In) (hD : 0 < D) (i : ℕ) (hi : i < 256) : |(gamma ρ x D)[i]!| ≤ (gamma ρ x D)[0]! := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩ := h.pos
  rw [gamma, ofFn_get _ i hi, ofFn_get _ 0 (by norm_num)]
  refine (abs_add_three _ _ _).trans (add_le_add (add_le_add ?_ ?_) ?_) <;>
    exact tdiv_le (part_le ..) (by positivity) (by positivity)
/-- Lemma N6 (c): a long entry leaves no room. -/
theorem long_room (h : ρ.In) (hD : 0 < D) (hD' : D ≤ 2520) {j : ℕ} (hj : j < ρ.l + ρ.k) {v} (hv : v ∈ x[j]!) (long : 2 ^ 21 ≤ |v|) :
    room ρ ((gamma ρ x D)[·]!) < 0 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩ := h.pos
  have big : 2 ^ 42 ≤ Glaze.sq x[j]!.toList := by
    obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem hv
    rw [sq_range]
    refine le_trans ?_ (single_le_sum (f := fun e => (x[j]!)[e]! ^ 2) (fun _ _ => by positivity) (mem_range.2 hi))
    rw [getElem!_pos _ i hi, ← sq_abs]; nlinarith
  have one {p q : ℕ} {w : ℤ × ℤ} (hw : w ∈ [ρ.v₁, ρ.v₀, ρ.v₂]) : 0 ≤ (part x p q 0 * (w.2 * 2 ^ 64)).tdiv (w.1 * D ^ 2) ∧
      (j ∈ Ico p q → 2 * ρ.half < ρ.tau * (part x p q 0 * (w.2 * 2 ^ 64)).tdiv (w.1 * D ^ 2)) := by
    obtain ⟨w1, -, w2, -, w4⟩ := h.variances w hw
    have w0 : 0 < w.1 := by omega
    have p0 := part_nonneg x p q
    rw [Int.tdiv_eq_ediv_of_nonneg (by positivity)]
    refine ⟨by positivity, fun m => w4.trans_le (mul_le_mul_of_nonneg_left ?_ (by have := h.sizes; omega))⟩
    have : 2 ^ 42 ≤ part x p q 0 := by
      rw [part_zero]; exact big.trans (single_le_sum (f := fun j => Glaze.sq x[j]!.toList) (fun _ _ => Nonce.sq_nonneg' _) m)
    refine Int.le_ediv_of_mul_le (by positivity) ?_
    calc _ ≤ 2 ^ 42 * (w.2 * 2 ^ 64) / (w.1 * 2520 ^ 2) * (w.1 * 2520 ^ 2) := by gcongr
      _ ≤ 2 ^ 42 * (w.2 * 2 ^ 64) := Int.ediv_mul_le _ (by positivity)
      _ ≤ _ := by gcongr
  have t0 : 0 ≤ ρ.tau := by have := h.sizes; omega
  obtain ⟨a1, a2⟩ := one (p := 0) (q := ρ.l) (w := ρ.v₁) (by simp)
  obtain ⟨b1, b2⟩ := one (p := ρ.l) (q := ρ.l + 1) (w := ρ.v₀) (by simp)
  obtain ⟨c1, c2⟩ := one (p := ρ.l + 1) (q := ρ.l + ρ.k) (w := ρ.v₂) (by simp)
  have a3 := mul_nonneg t0 a1
  have b3 := mul_nonneg t0 b1
  have c3 := mul_nonneg t0 c1
  rw [room, gamma, ofFn_get _ 0 (by norm_num), mul_add, mul_add]
  simp only [mem_Ico] at a2 b2 c2
  simp only [Fin.mk_zero'] at *
  omega

theorem sqrt_lt (n : ℤ) : n < (n.sqrt + 1) ^ 2 := by
  have := Nat.lt_succ_sqrt' n.toNat
  exact (Int.self_le_toNat n).trans_lt (by rw [Int.sqrt]; exact_mod_cast this)
theorem sqrt_le {n m : ℤ} (hm : 0 ≤ m) (h : n ≤ m ^ 2) : n.sqrt ≤ m := by
  have : n.sqrt ^ 2 ≤ m ^ 2 := by
    have := Nat.sqrt_le' n.toNat
    have : n.sqrt ^ 2 ≤ n.toNat := by rw [Int.sqrt]; exact_mod_cast this
    have : (0 : ℤ) ≤ m ^ 2 := by positivity
    omega
  exact (abs_le_of_sq_le_sq' this hm).2
theorem room_le (h : ρ.In) (g0 : 0 ≤ g 0) (r : 0 ≤ room ρ g) : g 0 ≤ 2 ^ 54 ∧ room ρ g ≤ 2 ^ 59 := by
  have := h.sizes
  have := h.numbers
  have : 32 * g 0 ≤ ρ.tau * g 0 := mul_le_mul_of_nonneg_right (by omega) g0
  rw [room] at r ⊢
  omega
theorem weight_le (h : ρ.In) (g0 : 0 ≤ g 0) (k : K4 ρ g) : weight g ≤ 2 ^ 58 := by
  obtain ⟨a, b⟩ := room_le h g0 k.1
  have c := k.2
  have d := sqrt_lt (2 * ∑ t ∈ Ico 1 128, g t ^ 2)
  have s0 := Int.sqrt_nonneg (2 * ∑ t ∈ Ico 1 128, g t ^ 2)
  generalize (2 * ∑ t ∈ Ico 1 128, g t ^ 2).sqrt = s at c d s0
  have : 2 ^ 12 * s ≤ ρ.spread * s := mul_le_mul_of_nonneg_right h.sizes.2.2.2.2.1 s0
  have e := sq_sum_le_card_mul_sum_sq (s := Ico 1 128) (f := fun t => |g t|)
  simp only [sq_abs, Nat.card_Ico] at e
  have f : ∑ t ∈ Ico 1 128, |g t| ≤ 8 * (s + 1) := (abs_le_of_sq_le_sq' (by
    have := sq_nonneg (s + 1)
    rw [show ((128 - 1 : ℕ) : ℤ) = 127 from rfl] at e
    rw [mul_pow]
    linarith) (by positivity)).2
  rw [weight, abs_of_nonneg g0]
  linarith
theorem reserve_le (h : ρ.In) : 0 ≤ reserve ρ ∧ reserve ρ ≤ 2 ^ 61 := by
  obtain ⟨⟨a, b⟩, -, e, f⟩ := h.pos
  obtain ⟨-, c, d⟩ := h.reserve
  rw [reserve, Int.tdiv_eq_ediv_of_nonneg (by positivity), Int.tdiv_eq_ediv_of_nonneg (by positivity)]
  exact ⟨le_max_of_le_left (by positivity), max_le (Int.ediv_le_of_le_mul b (by linarith)) (Int.ediv_le_of_le_mul f (by linarith))⟩
theorem cover_le (h : ρ.In) : 2 ^ 64 ≤ cover ρ ∧ cover ρ ≤ 5 * 2 ^ 62 := by
  obtain ⟨a, b⟩ := reserve_le h
  rw [cover, Int.tdiv_eq_ediv_of_nonneg (by positivity)]
  exact ⟨Int.le_ediv_of_mul_le (by omega) (by omega), Int.ediv_le_of_le_mul (by omega) (by omega)⟩
theorem square_le (h : ρ.In) (w : weight g ≤ 2 ^ 58) (z : ℕ) :
    |rounded (atRoot g z / 2 ^ 48 * cover ρ) 64| ≤ 6 * 2 ^ 56 := by
  have a := abs_le.1 ((atRoot_le g z).trans (mul_le_mul_of_nonneg_left w (by norm_num)))
  obtain ⟨c, d⟩ := cover_le h
  have b : |atRoot g z / 2 ^ 48| ≤ 2 ^ 58 + 2 ^ 16 := abs_le.2 ⟨by omega, by omega⟩
  have e : |atRoot g z / 2 ^ 48 * cover ρ| ≤ (2 ^ 58 + 2 ^ 16) * (5 * 2 ^ 62) := by
    rw [abs_mul, abs_of_nonneg (by omega : 0 ≤ cover ρ)]; gcongr
  have f := abs_le.1 (rounded_near (atRoot g z / 2 ^ 48 * cover ρ) 64 (by norm_num))
  rw [abs_le] at e ⊢
  omega
theorem root_le (h : ρ.In) (w : weight g ≤ 2 ^ 58) (z : ℕ) :
    (max (rounded (atRoot g z / 2 ^ 48 * cover ρ) 64) (2 ^ 44) * 2 ^ 64).sqrt ≤ 3 * 2 ^ 60 :=
  sqrt_le (by norm_num) (by have := (abs_le.1 (square_le h w z)).2; omega)
theorem target_le (h : ρ.In) (w : weight g ≤ 2 ^ 58) (z : ℕ) : 0 ≤ target ρ g z ∧ target ρ g z ≤ 2 ^ 51 := by
  have a := root_le h w z
  have b := Int.sqrt_nonneg (max (rounded (atRoot g z / 2 ^ 48 * cover ρ) 64) (2 ^ 44) * 2 ^ 64)
  have := h.numbers
  have c : 0 ≤ ρ.scale / 2 ^ 20 ∧ ρ.scale / 2 ^ 20 ≤ 2 ^ 65 := by omega
  have d := mul_le_mul c.2 a b (by norm_num)
  have e := mul_nonneg c.1 b
  rw [target]
  omega
theorem sum_le (h : ρ.In) (w : weight g ≤ 2 ^ 58) (t n : ℕ) : |∑ z ∈ range n, target ρ g z * cosine t z| ≤ n * 2 ^ 100 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ 100) fun z _ => ?_).trans (by simp))
  obtain ⟨a, b⟩ := target_le h w z
  rw [abs_mul, abs_of_nonneg a]
  exact (mul_le_mul b (cos_le t z) (abs_nonneg _) (by norm_num)).trans (by norm_num)
theorem cut_le (h : ρ.In) (w : weight g ≤ 2 ^ 58) : |cut ρ g 0| ≤ 2 ^ 21 ∧ ∀ t, t ≠ 0 → |cut ρ g t| ≤ 364 := by
  have := abs_le.1 (sum_le h w 0 128)
  refine ⟨?_, fun t ht => ?_⟩
  · rw [cut, if_pos rfl, abs_le]; omega
  · rw [cut, if_neg ht, abs_le]; omega
theorem gap_le (h : ρ.In) (w : weight g ≤ 2 ^ 58) (z : ℕ) : |atRoot (cut ρ g) z| ≤ 2 ^ 71 := by
  obtain ⟨a, b⟩ := cut_le h w
  have : ∑ t ∈ Ico 1 128, |cut ρ g t| ≤ 127 * 364 :=
    (sum_le_card_nsmul _ _ 364 fun t ht => b t (by have := mem_Ico.1 ht; omega)).trans (by simp)
  exact (atRoot_le _ z).trans ((mul_le_mul_of_nonneg_left (show weight _ ≤ 2 ^ 22 by rw [weight]; omega) (by norm_num)).trans (by norm_num))

end Refine.Glaze.Listed
