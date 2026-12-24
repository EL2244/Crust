import LatticeFold.Tail
/-! Values at the roots: Parseval's identity for real coefficients, and the noise of an independent half. -/
open Finset Matrix Real
noncomputable section
namespace LatticeFold
open Classical

/-- The real (b = 0) or imaginary (b = 1) part. -/
def part (b : Fin 2) (z : ℂ) : ℝ := if b = 0 then z.re else z.im
theorem part_sq (z : ℂ) : ∑ b, part b z ^ 2 = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm]; simp [part, Complex.normSq_apply, pow_two]
theorem part_sum {ι : Type} [Fintype ι] (b : Fin 2) (v : ι → ℝ) (z : ι → ℂ) :
    ∑ i, part b (z i) * v i = part b (∑ i, v i * z i) := by
  unfold part; split_ifs <;> simp [mul_comm]
theorem cs {ι : Type} [Fintype ι] (x y : ι → ℂ) : ‖∑ i, x i * y i‖ ^ 2 ≤ (∑ i, ‖x i‖ ^ 2) * ∑ i, ‖y i‖ ^ 2 :=
  le_trans (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq (by simp)) 2)
    (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖x i‖) fun i => ‖y i‖)
theorem of_gram {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {a : ℝ} (z : κ → ι → ℂ)
    (gram : ∀ i j, ∑ k, (z k i * (starRingEnd ℂ) (z k j)).re = if i = j then a else 0) (v : ι → ℝ) :
    ∑ k, ‖∑ i, v i * z k i‖ ^ 2 = a * ∑ i, v i ^ 2 := by
  have : ∀ k, ‖∑ i, v i * z k i‖ ^ 2 = ∑ i, ∑ j, v i * v j * (z k i * (starRingEnd ℂ) (z k j)).re := fun k => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj, map_sum, sum_mul_sum,
      Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  simp only [this]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, gram]
  simp [pow_two, mul_comm]

namespace Cyc
variable {R Rp : Type} [CommRing R] [CommRing Rp] {p h f Q : ℕ} (c : Cyc R Rp p h f Q) {m n t : ℕ} {γ : ℝ}

/-- The value at root k of the element with real coefficients v. -/
def emb (k : Fin h) (v : Fin (2 * h) → ℝ) : ℂ := ∑ i, v i * c.ζ k (c.b i)
def co (x : R) : Fin (2 * h) → ℝ := fun i => c.b.repr x i
theorem emb_co (k : Fin h) (x : R) : c.emb k (c.co x) = c.ζ k x := by
  conv_rhs => rw [← c.b.sum_repr x]
  simp [emb, co]
include c in
theorem hpos : (0 : ℝ) < h := by exact_mod_cast c.h0
theorem gram (i j : Fin (2 * h)) :
    ∑ k, (c.ζ k (c.b i) * (starRingEnd ℂ) (c.ζ k (c.b j))).re = if i = j then (h : ℝ) else 0 := by
  have u : ∀ k i, Complex.normSq (c.ζ k (c.b i)) = 1 := fun k i => by rw [Complex.normSq_eq_norm_sq, c.unit]; simp
  split_ifs with e
  · simp [e, Complex.mul_conj, u]
  · have := c.parseval (c.b i + c.b j)
    have l : ∑ l, (c.b.repr (c.b i + c.b j) l : ℝ) ^ 2 = 2 := by
      have : ∀ l, (c.b.repr (c.b i + c.b j) l : ℝ) ^ 2 = (if i = l then 1 else 0) + if j = l then 1 else 0 := fun l => by
        by_cases a : i = l <;> by_cases b : j = l <;> simp_all [Finsupp.single_apply]
      simp only [this, sum_add_distrib]; simp; norm_num
    simp only [l, map_add (c.ζ _), ← Complex.normSq_eq_norm_sq, Complex.normSq_add, u, sum_add_distrib, ← mul_sum] at this
    rw [eq_div_iff c.hpos.ne'] at this
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
theorem parsevalR (v : Fin (2 * h) → ℝ) : ∑ k, ‖c.emb k v‖ ^ 2 = h * ∑ i, v i ^ 2 := of_gram _ c.gram v
theorem sq_eq (x : R) : ∑ k, ‖c.ζ k x‖ ^ 2 = h * c.sq x := by
  rw [sq, c.parseval, mul_div_cancel₀ _ c.hpos.ne']

/-- The vector (−x₂, x₁) that a row of secret and noise meets. -/
def side (x : Idx m n t → R) : Fin n ⊕ Fin m → R := Sum.elim (fun i => -x (.inr (.inl i))) fun j => x (.inl j)
theorem noise_eq (χ : Noise γ) (σ : Fin t → Row χ h m n) (x : Idx m n t → R) (r : Fin t) :
    c.noise χ σ x r = ∑ j, c.el χ (σ r) j * side x j := by
  simp [noise, side, Fintype.sum_sum_type, sub_eq_neg_add]
theorem side_le (x : Idx m n t → R) (k : Fin h) : ∑ j, ‖c.ζ k (side x j)‖ ^ 2 ≤ ∑ j, ‖c.ζ k (x j)‖ ^ 2 := by
  have : 0 ≤ ∑ r, ‖c.ζ k (x (.inr (.inr r)))‖ ^ 2 := by positivity
  simp only [side, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_neg, norm_neg]; linarith
theorem el_emb (χ : Noise γ) (ρ : Row χ h m n) (j : Fin n ⊕ Fin m) (k : Fin h) :
    c.ζ k (c.el χ ρ j) = c.emb k fun i => χ.val (ρ (j, i)) := by simp [el, emb]

theorem loud_le' (P : Par p h Q t γ) (χ : Noise γ) (x : Idx m n t → R) :
    mean (roww χ) (fun σ : Fin t → Row χ h m n => if P.ϱ1 ^ 2 < c.rel x (c.noise χ σ x) then 1 else 0) ≤ exp (-P.u) := by
  let D : Fin h → ℝ := fun k => ∑ j, ‖c.ζ k (x j)‖ ^ 2
  have D0 : ∀ k, 0 ≤ D k := fun k => by positivity
  have h0 := c.hpos
  let L : Matrix (Fin t × Fin h × Fin 2) (Fin t × (Fin n ⊕ Fin m) × Fin (2 * h)) ℝ := fun a b =>
    if a.1 = b.1 then part a.2.2 (c.ζ a.2.1 (c.b b.2.2) * c.ζ a.2.1 (side x b.2.1)) / √(D a.2.1 * h) else 0
  have e : ∀ v, ∑ a, (L *ᵥ v) a ^ 2
      = ∑ r, ∑ k, ‖∑ j, c.emb k (fun i => v (r, j, i)) * c.ζ k (side x j)‖ ^ 2 / (D k * h) := fun v => by
    simp only [Fintype.sum_prod_type, ← part_sq, sum_div]
    refine sum_congr rfl fun r _ => sum_congr rfl fun k _ => sum_congr rfl fun b _ => ?_
    rw [← sq_sqrt (mul_nonneg (D0 k) h0.le), ← div_pow]
    congr 1
    simp only [mulVec, dotProduct, L, ite_mul, zero_mul]
    rw [Fintype.sum_prod_type]
    simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, if_true, div_mul_eq_mul_div, ← sum_div]
    rw [part_sum, Fintype.sum_prod_type]
    simp only [emb, sum_mul, mul_assoc]
  have T := tail P.γ0 P.u0 χ (N := t * (2 * h)) (Nat.mul_pos P.t0 (by have := c.h0; omega))
    (by simp [mul_comm]) L fun v => by
      rw [e, Fintype.sum_prod_type]
      refine sum_le_sum fun r _ => ?_
      calc _ ≤ ∑ k, (∑ j, ‖c.emb k fun i => v (r, j, i)‖ ^ 2) / h := sum_le_sum fun k _ => by
            rcases (D0 k).eq_or_lt with z | z
            · rw [← z, zero_mul, div_zero]; positivity
            · rw [div_le_div_iff₀ (by positivity) h0, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right ((cs _ _).trans (mul_le_mul_of_nonneg_left (c.side_le x k) (by positivity))) h0.le
        _ = _ := by
            rw [← sum_div, sum_comm]
            simp only [parsevalR, ← mul_sum]
            rw [mul_div_cancel_left₀ _ h0.ne', Fintype.sum_prod_type]
  refine le_trans ?_ T
  rw [mean, mean, ← (Equiv.curry _ _ _).sum_comp]
  refine sum_le_sum fun σ _ => mul_le_mul (le_of_eq ?_) ?_ (by split_ifs <;> norm_num) (prodw_nn χ.w0 _)
  · simp [roww, prodw, Fintype.prod_prod_type (α₁ := Fin t)]
  · have : c.rel x (c.noise χ (Equiv.curry _ _ _ σ) x) = ∑ a, (L *ᵥ fun i => (χ.val (σ i) : ℝ)) a ^ 2 := by
      rw [e, sum_comm, rel, sum_div]
      refine sum_congr rfl fun k _ => ?_
      rw [div_div, sum_div]
      simp [noise_eq, el_emb, D]
    have b := pow_le_pow_left₀ (mul_nonneg P.γ0.le (sqrt_nonneg _)) P.tail 2
    rw [mul_pow, sq_sqrt (by have := P.u0; positivity)] at b
    rw [this]
    split_ifs with a a'
    exacts [le_rfl, absurd (b.trans_lt a) a', zero_le_one, le_rfl]
end Cyc
end LatticeFold
