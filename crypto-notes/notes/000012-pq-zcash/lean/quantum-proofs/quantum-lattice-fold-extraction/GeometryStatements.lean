import LatticeFold.Geometry
import LatticeFold.Parameters
/-! The two estimates behind the theorem on views. -/
open Finset Matrix Real
noncomputable section
namespace LatticeFold
open Classical

/-- Point count.  ĝ = g has values at least gm and geometric mean at most gb, and N = td with d = 2h.  A uniform element
of J_s^t has a representative y with |y/ĝ| ≤ r with probability at most cnt(r·gb)/p^N. -/
theorem point_count {R Rp : Type} [CommRing R] [CommRing Rp] {p h f Q t : ℕ} (c : Cyc R Rp p h f Q) {lam r gm gb : ℝ}
    (hl : c.Short lam) (l0 : 0 ≤ lam) (t0 : 0 < t) (s : Fin f) (g : Fin h → ℝ) (gm0 : 0 < gm) (hg : ∀ k, gm ≤ g k)
    (gb0 : 0 ≤ gb) (hb : ∏ k, g k ≤ gb ^ h) (r0 : 0 < r)
    (wide : lam * √(log (4 * (t * (2 * h) : ℕ)) / π) ≤ r * √(2 * π / (t * (2 * h) : ℕ)) * gm) :
    unif (fun Δ : Fin t → c.F s => if ∃ y : Fin t → R, (∀ i, c.red (y i) = c.inJ s (Δ i)) ∧
        (∑ k, (∑ i, ‖c.ζ k (y i)‖ ^ 2) / g k ^ 2) / h ≤ r ^ 2 then 1 else 0)
      ≤ cnt (t * (2 * h)) (r * gb) / p ^ (t * (2 * h)) := by
  convert c.near_le hl l0 t0 s g gm0 hg gb0 hb r0 wide using 3
  congr

/-- Tail.  x has independent coordinates from χ, and L has N rows and operator norm at most 1. -/
theorem tail_bound {γ u : ℝ} (γ0 : 0 < γ) (u0 : 0 < u) (χ : Noise γ) {M N : ℕ} (N0 : 0 < N) (L : Matrix (Fin N) (Fin M) ℝ)
    (hL : ∀ v, ∑ k, (L *ᵥ v) k ^ 2 ≤ ∑ i, v i ^ 2) :
    mean (prodw χ.w) (fun x : Fin M → χ.C =>
      if γ ^ 2 * (N + 2 * √(N * u) + 2 * u) < ∑ k, (L *ᵥ fun i => (χ.val (x i) : ℝ)) k ^ 2 then 1 else 0) ≤ exp (-u) :=
  tail γ0 u0 χ N0 (Fintype.card_fin N) L hL

/-- The condition on the width is needed: the probability is at least Q^(−t) for every radius, since 0 represents 0. -/
theorem point_count_floor {R Rp : Type} [CommRing R] [CommRing Rp] {p h f Q t : ℕ} (c : Cyc R Rp p h f Q) (s : Fin f)
    (g : Fin h → ℝ) (r : ℝ) : 1 / (Q : ℝ) ^ t ≤ unif (fun Δ : Fin t → c.F s => if ∃ y : Fin t → R,
      (∀ i, c.red (y i) = c.inJ s (Δ i)) ∧ (∑ k, (∑ i, ‖c.ζ k (y i)‖ ^ 2) / g k ^ 2) / h ≤ r ^ 2 then 1 else 0) := by
  rw [unif, Fintype.card_fun, c.card, Fintype.card_fin, Nat.cast_pow]
  refine div_le_div_of_nonneg_right
    (le_trans ?_ (single_le_sum (fun _ _ => by positivity) (mem_univ (0 : Fin t → c.F s)))) (by positivity)
  rw [if_pos ⟨0, fun i => by simp [Cyc.inJ], by simpa using sq_nonneg r⟩]

/-- The bound on the operator norm is needed: it fails for the matrix (10) at u = 1. -/
theorem tail_needs_norm : exp (-1) < mean (prodw binomial.w) (fun x : Fin 1 → binomial.C =>
    if (1 : ℝ) ^ 2 * ((1 : ℕ) + 2 * √((1 : ℕ) * 1) + 2 * 1) < ∑ k, (!![(10 : ℝ)] *ᵥ fun i => (binomial.val (x i) : ℝ)) k ^ 2
    then 1 else 0) := by
  have : exp (-1) < 5 / 8 := by
    rw [Real.exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]; linarith [add_one_lt_exp one_ne_zero]
  refine this.trans_eq ?_
  rw [mean, ← (Equiv.funUnique (Fin 1) binomial.C).symm.sum_comp]
  show _ = ∑ x : Fin 5, (∏ _i : Fin 1, binomial.w x) * if (1 : ℝ) ^ 2 * ((1 : ℕ) + 2 * √((1 : ℕ) * 1) + 2 * 1)
    < ∑ k, (!![(10 : ℝ)] *ᵥ fun _ => (binomial.val x : ℝ)) k ^ 2 then 1 else 0
  simp [Fin.sum_univ_succ, binomial, mulVec, dotProduct]
  norm_num

/-- For every prime p = 5 modulo 8 and d = 2^(a+1), the ring ℤ[X]/(X^d + 1) has two slots of size p^(d/2), and any λ ≥ √p
bounds a nonzero representative of each J_s. -/
theorem two_slots (p a : ℕ) [hp : Fact p.Prime] (h8 : p % 8 = 5) {lam : ℝ} (hl : p ≤ lam ^ 2) :
    ∃ (r : ZMod p) (hr : r ^ 2 = -1), (twoSlots a h8 hr).Short lam := by
  obtain ⟨u, v, e⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have z : (u : ZMod p) ^ 2 + v ^ 2 = 0 := by
    exact_mod_cast (congrArg (Nat.cast (R := ZMod p)) e).trans (ZMod.natCast_self p)
  have v0 : (v : ZMod p) ≠ 0 := fun k => by
    have u0 : (u : ZMod p) = 0 := by simpa [k] using z
    obtain ⟨x, rfl⟩ := (ZMod.natCast_eq_zero_iff _ _).1 k
    obtain ⟨y, rfl⟩ := (ZMod.natCast_eq_zero_iff _ _).1 u0
    have : p * (y ^ 2 + x ^ 2) = 1 := Nat.eq_of_mul_eq_mul_left hp.out.pos (by linarith)
    exact hp.out.ne_one (Nat.eq_one_of_mul_eq_one_right this)
  refine ⟨u / v, by field_simp; linear_combination z, twoSlots_short a h8 _ (u := u) (v := v)
    (fun k => v0 (by rw [Int.natCast_eq_zero.1 k, Nat.cast_zero])) (by push_cast; field_simp) (le_of_eq_of_le ?_ hl)⟩
  exact_mod_cast e

/-- The two parameter sets meet the conditions, for d = 64, p = 67694954581 and the binomial noise, and their error
terms are small. -/
theorem parameter_sets : ring₀.Short smaller.lam ∧ ring₀.Short larger.lam ∧ exp (-smaller.u) = 1 / 2 ^ 64 ∧
    exp (-larger.u) = 1 / 2 ^ 64 ∧ smaller.δ ≤ 1 / 2 ^ 180 ∧ larger.δ ≤ 1 / 2 ^ 71 :=
  ⟨ring₀_short, ring₀_short, exp_u, exp_u, smaller_δ, larger_δ⟩

end LatticeFold
