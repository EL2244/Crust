import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Circuit.Statement.MessageRows

open Finset Polynomial

namespace Aggregate.Circuit.Unregistered.Link

open Aggregate.Circuit.Rounds.Circ.Slot.Each (eqN)

variable {E : Type} [Field E]

noncomputable def eqP (N k : ℕ) : E[X] := ∏ i ∈ range N, if k.testBit i then X ^ 2 ^ i else 1 - X ^ 2 ^ i

theorem eval_eqP (N k : ℕ) (u : E) : (eqP N k).eval u = eqN N (fun i => u ^ 2 ^ i) k := by
  unfold eqP eqN
  rw [eval_prod]
  exact prod_congr rfl fun i _ => by split_ifs <;> simp

theorem eqP_degree (N k : ℕ) : (eqP N k : E[X]).natDegree < 2 ^ N := by
  induction N with
  | zero => simp [eqP]
  | succ N ih =>
    have h1 : (if k.testBit N then (X : E[X]) ^ 2 ^ N else 1 - X ^ 2 ^ N).natDegree ≤ 2 ^ N := by
      split_ifs
      · simp
      · exact (natDegree_sub_le _ _).trans (by simp)
    have h2 := natDegree_mul_le (p := (eqP N k : E[X])) (q := if k.testBit N then X ^ 2 ^ N else 1 - X ^ 2 ^ N)
    rw [eqP, prod_range_succ, ← eqP, pow_succ]
    omega

theorem eqP_low (N k : ℕ) : ∃ g : E[X], eqP N k = X ^ (k % 2 ^ N) * g ∧ g.coeff 0 = 1 := by
  induction N with
  | zero => exact ⟨1, by simp [eqP, Nat.mod_one], by simp⟩
  | succ N ih =>
    obtain ⟨g, hg, h0⟩ := ih
    have hm : k % 2 ^ (N + 1) = k % 2 ^ N + 2 ^ N * (k.testBit N).toNat := by
      rw [Nat.mod_pow_succ, Nat.toNat_testBit]
    rw [eqP, prod_range_succ, ← eqP, hg, hm]
    cases h : k.testBit N
    · refine ⟨g * (1 - X ^ 2 ^ N), by simp [mul_assoc], ?_⟩
      rw [mul_coeff_zero, h0]
      simp [coeff_X_pow, (Nat.two_pow_pos N).ne]
    · exact ⟨g, by simp [pow_add]; ring, h0⟩

theorem eqP_coeff (N k m : ℕ) (hk : k < 2 ^ N) (hm : m ≤ k) : (eqP N k : E[X]).coeff m = if m = k then 1 else 0 := by
  obtain ⟨g, hg, h0⟩ := eqP_low (E := E) N k
  rw [hg, Nat.mod_eq_of_lt hk, coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · rw [h2, Nat.sub_self, h0]
  · omega
  · omega
  · rfl

theorem few_roots (N : ℕ) (c : ℕ → E) (h : ∃ k < 2 ^ N, c k ≠ 0) :
    ∃ S : Finset E, S.card < 2 ^ N ∧ ∀ u, ∑ k ∈ range (2 ^ N), c k * eqN N (fun i => u ^ 2 ^ i) k = 0 → u ∈ S := by
  classical
  set Q : E[X] := ∑ k ∈ range (2 ^ N), C (c k) * eqP N k with hQ
  have hk0 := Nat.find_spec h
  have hmin := fun m (hm : m < Nat.find h) => Nat.find_min h hm
  have hne : Q ≠ 0 := by
    intro hz
    have e : Q.coeff (Nat.find h) = c (Nat.find h) := by
      rw [hQ, finset_sum_coeff, sum_eq_single (Nat.find h)]
      · rw [coeff_C_mul, eqP_coeff N _ _ hk0.1 le_rfl, if_pos rfl, mul_one]
      · intro k hk hkn
        rw [coeff_C_mul]
        rcases Nat.lt_or_gt_of_ne hkn with hl | hl
        · have : c k = 0 := by
            by_contra hc
            exact hmin k hl ⟨mem_range.1 hk, hc⟩
          rw [this, zero_mul]
        · rw [eqP_coeff N _ _ (mem_range.1 hk) hl.le, if_neg hl.ne, mul_zero]
      · exact fun hn => absurd (mem_range.2 hk0.1) hn
    rw [hz, coeff_zero] at e
    exact hk0.2 e.symm
  have hdeg : Q.natDegree < 2 ^ N := by
    have : Q.natDegree ≤ 2 ^ N - 1 := natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (natDegree_C_mul_le _ _).trans (Nat.le_sub_one_of_lt (eqP_degree N k))
    have := Nat.two_pow_pos N
    omega
  refine ⟨Q.roots.toFinset, lt_of_le_of_lt ((Multiset.toFinset_card_le _).trans (card_roots' Q)) hdeg, fun u hu => ?_⟩
  rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, hQ, eval_finset_sum]
  simpa only [eval_mul, eval_C, eval_eqP] using hu

end Aggregate.Circuit.Unregistered.Link
