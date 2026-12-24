import Pingo.Powers.Proof.Sums
import Pingo.Powers.Proof.Algebra
/-! # Controls on values

Identities on values, with no run of the game. A control drops one rule and shows false replies with `D = 0`, or a value that is
a known multiple of `λ`. -/
noncomputable section
namespace Pingo.Powers.Witness
open Common Finset Function Classical Setting Proof
open scoped ENNReal
open MvPolynomial
variable {G : Setting} {L : G.Lay} {ε : ℕ → G.Msg} {a : G.Ser}

theorem factor_eq (ε : ℕ → G.Msg) (a : G.Ser) (k : Fin 29) :
    factor ε a k = C (ε 1 (some a)) * wire ε a (k + 1) - C (ε (k + 2) (some a)) * X none := by
  rw [factor, show wire ε a (k + 2) = wire ε a (k + 1) * X (some a) + C (ε (k + 2) (some a)) from rfl,
    show wire ε a 1 = X none * X (some a) + C (ε 1 (some a)) from rfl]
  ring

/-- With true replies in round 1, `D` is a known multiple of `λ` plus the last error. -/
theorem multiple (h : ∀ a ∈ L.series, ε 1 (some a) = 0) (ϑ : G.Ser → Fin 29 → G.F) :
    check L ε ϑ = C (-∑ a ∈ L.series, ∑ k : Fin 29, ϑ a k * ε (k + 2) (some a)) * X none + C (ε 31 none) := by
  rw [check, map_neg, map_sum, ← sum_neg_distrib, sum_mul]
  refine congrArg (· + _) (sum_congr rfl fun a ha => ?_)
  rw [map_sum, ← sum_neg_distrib, sum_mul]
  refine sum_congr rfl fun k _ => (congrArg _ (factor_eq ε a k)).trans ?_
  rw [h a ha, map_zero, map_mul]
  ring

/-- **Weights known before the replies.** For all weights some false replies leave `D` zero for all secrets. -/
theorem weightsFirst (ha : a ∈ L.series) (ϑ : G.Ser → Fin 29 → G.F) : ∃ ε, EarlyError L ε ∧ check L ε ϑ = 0 := by
  obtain ⟨x, y, ne, z⟩ : ∃ x y : G.F, (x ≠ 0 ∨ y ≠ 0) ∧ ϑ a 0 * x + ϑ a 1 * y = 0 := by
    by_cases k : ϑ a 0 = 0
    · exact ⟨1, 0, .inl one_ne_zero, by simp [k]⟩
    · exact ⟨ϑ a 1, -ϑ a 0, .inr (neg_ne_zero.2 k), by ring⟩
  refine ⟨fun r p => if p = some a then (if r = 2 then x else if r = 3 then y else 0) else 0, ?_, ?_⟩
  · rcases ne with k | k
    · exact ⟨a, ha, 2, by omega, by omega, by simpa using k⟩
    · exact ⟨a, ha, 3, by omega, by omega, by simpa using k⟩
  · rw [multiple fun b _ => by simp, sum_eq_single a (fun b _ ne => by simp [ne]) fun n => absurd ha n,
      Fin.sum_univ_succ, Fin.sum_univ_succ, sum_eq_zero fun k _ => by simp]
    simp [z]

/-- **Products with `z` and 1 in place of `μ₁` and `λ`.** The sum is then a known value, which the last reply cancels. -/
theorem knownError (L : G.Lay) (ε : ℕ → G.Msg) (ϑ : G.Ser → Fin 29 → G.F) :
    ∑ a ∈ L.series, ∑ k : Fin 29, C (ϑ a k) * (X (some a) * wire ε a (k + 1) - 1 * wire ε a (k + 2)) +
      C (∑ a ∈ L.series, ∑ k : Fin 29, ϑ a k * ε (k + 2) (some a)) = 0 := by
  simp only [map_sum, ← sum_add_distrib]
  refine sum_eq_zero fun a _ => sum_eq_zero fun k _ => ?_
  rw [show wire ε a (k + 2) = wire ε a (k + 1) * X (some a) + C (ε (k + 2) (some a)) from rfl, map_mul]
  ring

/-- **No mask in round 31.** After true replies in round 1 the true reply of the sum is a known multiple of `λ`. -/
theorem noMask {v : G.Seen} {I : G.Inputs} (h : ∀ a ∈ L.series, errors L v I 1 (some a) = 0) (z : I.mask 31 none = 0) :
    truth L 31 v I none = -(∑ a ∈ L.series, ∑ k : Fin 29, weight v a k * errors L v I (k + 2) (some a)) * I.secret none := by
  have := delta_eq L v I
  rw [multiple h, delta, z, map_add, map_mul, eval_C, eval_C, eval_X, errors, Pi.sub_apply] at this
  linear_combination this

/-- The value of Verdict with no blind. -/
def unblinded (L : G.Lay) (v : G.View) (t : G.Table) (w j : Fin G.T) : G.F :=
  G.place.weight j * delta v.seen (points L j t v.pid) + ∑ l ∈ univ.erase j, padTo L v t w j l

/-- **No blind.** The values toward a target sum to `D` itself, which is a known multiple of `λ` on such a view. -/
theorem noBlind (ok : G.Ok) (L : G.Lay) (v : G.View) (t : G.Table) (w : Fin G.T) :
    ∑ j, unblinded L v t w j = delta v.seen (values L t v.pid) := by
  simp only [unblinded, sum_add_distrib]
  rw [Seeds.Proof.shares_weight (shares_delta (spread_points L t v.pid) v.seen) (by have := ok.majority; omega),
    sum_symm _ (padTo_swap L v t w), add_zero]

/-- **One blind for all targets.** A cheater `w` reads `b D` from the messages toward it, and with it forms the value that an honest
holder `j` keeps, from messages and known streams alone. -/
theorem oneBlind (ok : G.Ok) (L : G.Lay) (v : G.View) (t : G.Table) {w j : Fin G.T} (hj : Honest L j)
    (h : t (.blind v.now w) = t (.blind v.now j)) :
    toward L v t j j = (∑ l with Honest L l, toward L v t w l - kappaTo L v t w) + kappaTo L v t j -
      ∑ l ∈ (univ.filter (Honest L)).erase j, toward L v t j l := by
  have a := (sums G ok L v t).2.2.2.1
  have b : blindValue L v t w = blindValue L v t j := by simp only [blindValue, h]
  rw [a w, b, add_sub_cancel_right, ← a j, ← add_sum_erase _ _ (show j ∈ univ.filter (Honest L) by simpa using hj),
    add_sub_cancel_right]

/-- **The degree.** `D` has degree at most 30, and an error in round 1 reaches it. -/
theorem degree (ha : a ∈ L.series) : (∀ ε ϑ, (check L ε ϑ).totalDegree ≤ 30) ∧ ∃ ε ϑ, (check L ε ϑ).totalDegree = 30 := by
  have le : ∀ ε ϑ, (check L ε ϑ).totalDegree ≤ 30 := fun ε ϑ => by
    refine (totalDegree_add _ _).trans (max_le (totalDegree_finsetSum_le fun a _ => totalDegree_finsetSum_le fun k _ => ?_)
      (by rw [totalDegree_C]; omega))
    refine (totalDegree_mul _ _).trans ?_
    have := wire_degree ε a (k + 1)
    have := k.2
    rw [totalDegree_C, zero_add, ← factor, factor_eq]
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_)) <;>
      rw [totalDegree_C]
    · omega
    · rw [totalDegree_X]; omega
  let ε : ℕ → G.Msg := fun r _ => if r = 1 then 1 else 0
  have w : ∀ u, wire ε a (u + 1) = X none * X (some a) ^ (u + 1) + X (some a) ^ u := fun u => by
    induction u with
    | zero => simp [wire, ε]
    | succ u ih => rw [wire, ih]; simp only [ε, add_eq_right, Nat.succ_ne_zero, if_false, map_zero]; ring
  let m : G.Place →₀ ℕ := Finsupp.single none 1 + Finsupp.single (some a) 29
  have m0 : m ≠ 0 := fun e => by simpa [m] using DFunLike.congr_fun e none
  refine ⟨le, ε, fun b k => if b = a ∧ k = 28 then 1 else 0, le_antisymm (le ..) (le_trans (le_of_eq ?_) (le_totalDegree (s := m) ?_))⟩
  · simp [m, Finsupp.sum_add_index']
  · rw [mem_support_iff, coeff_check m0, sum_eq_single a (fun b _ ne => by simp [ne]) fun n => absurd ha n,
      sum_eq_single 28 (fun k _ ne => by simp [ne]) (by simp), factor_eq, show ((28 : Fin 29) : ℕ) + 1 = 28 + 1 from rfl, w,
      X_pow_eq_monomial, X_pow_eq_monomial, X, monomial_mul]
    have : Finsupp.single (some a) 28 ≠ m := fun e => by simpa [m] using DFunLike.congr_fun e none
    simp [ε, coeff_monomial, this, m]

end Pingo.Powers.Witness
