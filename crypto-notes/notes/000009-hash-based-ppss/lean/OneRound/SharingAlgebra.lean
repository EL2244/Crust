import OneRound.Sharing
import OneRound.Play

/-! The linear algebra of the one-round protocol. -/

open scoped BigOperators Classical
open Finset Polynomial

namespace OneRound.Sharing

variable {X : Type} {Y : X → Type} {Server F V Key : Type} [Fintype Server] [Field F] (π : Params Y Server F)

/-- The sign of the term of the pair `{i, k}` in `ζ_k`. -/
noncomputable def sign (k i : Server) : F := if π.index k < π.index i then 1 else -1

/-- The value `r_k` from the shares and a table of the values of the PRFs at the label. -/
noncomputable def val (S : Finset Server) (tab : Name π → F) (k : Server) (s p x : F) : F :=
  β π S k * (s + (∑ A : Sets Server π.f₀ with k ∉ A.1, φ π A.1 k * tab (.inl A)) * (p - x)) +
    ∑ i ∈ S.erase k, sign π k i * tab (.inr s(i, k))

omit [Fintype Server] in
theorem sign_swap {i k : Server} (h : i ≠ k) : sign π i k = - sign π k i := by
  have : π.index i ≠ π.index k := π.index.injective.ne h
  unfold sign
  split_ifs <;> first | omega | simp

omit [Fintype Server] in
theorem sign_sq (k i : Server) : sign π k i * sign π k i = 1 := by unfold sign; split_ifs <;> simp

/-- A server that holds the keys of the set-up computes `val`. -/
theorem run_value (O : Oracle (Value π V Key)) (k : Server) (s p : F) (C : V) (key : Name π → Key) (ℓ : Label π) (x : F) :
    (value π k ⟨s, p, C, fun n => if Holds π k n then some (key n) else none⟩ ℓ x).run O =
      val π ℓ.1.1 (fun n => O (.prf n (key n) ℓ)) k s p x := by
  simp only [value, val, Alg.run_bind', Alg.run_each, Alg.run_pure]
  congr 1
  · congr 3
    refine sum_congr rfl fun A hA => ?_
    have : Holds π k (.inl A) := (mem_filter.1 hA).2
    simp [eval, this, prf]
  · have term (i : Server) : (if i ∈ ℓ.1.1.erase k then eval π (⟨s, p, C, fun n => if Holds π k n then some (key n) else none⟩ :
        Stored π V Key) ℓ (.inr s(i, k)) else pure 0).run O =
        if i ∈ ℓ.1.1.erase k then O (.prf (.inr s(i, k)) (key (.inr s(i, k))) ℓ) else 0 := by
      split_ifs with hi
      · have : Holds π k (.inr s(i, k)) := ⟨by simp, by simpa using (mem_erase.1 hi).1⟩
        simp [eval, this, prf]
      · rfl
    simp only [term, sum_filter, ← sum_sub_distrib]
    rw [← sum_subset (erase_subset k ℓ.1.1) fun i hi hi' => by simp [hi']]
    refine sum_congr rfl fun i hi => ?_
    have : π.index i ≠ π.index k := π.index.injective.ne (mem_erase.1 hi).1
    simp only [hi, sign, ite_true]
    split_ifs <;> first | omega | simp

/-- The value of a server reads only the keys that it holds. -/
theorem val_congr {S : Finset Server} {tab tab' : Name π → F} {k : Server} (h : ∀ n, Holds π k n → tab n = tab' n)
    (s p x : F) : val π S tab k s p x = val π S tab' k s p x := by
  unfold val
  congr 1
  · congr 3
    exact sum_congr rfl fun A hA => by rw [h (.inl A) (mem_filter.1 hA).2]
  · exact sum_congr rfl fun i hi => by rw [h (.inr s(i, k)) ⟨by simp, by simpa using (mem_erase.1 hi).1⟩]

omit [Fintype Server] in
/-- Interpolation at 0. -/
theorem sum_β {S : Finset Server} {h : F[X]} (low : h.natDegree < #S) :
    ∑ k ∈ S, β π S k * h.eval (π.point k) = h.eval 0 := by
  conv_rhs => rw [Lagrange.eq_interpolate (s := S) π.point.injective.injOn
    (degree_le_natDegree.trans_lt (Nat.cast_lt.2 low))]
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, Lagrange.basis, eval_prod,
    Lagrange.basisDivisor, eval_sub, eval_X]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_comm, β]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [← neg_sub (π.point i), inv_neg, div_eq_inv_mul]
  ring

/-- The polynomial `φ_A`. -/
noncomputable def phi (A : Finset Server) : F[X] := ∏ i ∈ A, (1 - C (π.point i)⁻¹ * Polynomial.X)

omit [Fintype Server] in
theorem phi_point (A : Finset Server) (k : Server) : (phi π A).eval (π.point k) = φ π A k := by
  simp [phi, φ, eval_prod, div_eq_inv_mul]

omit [Fintype Server] in
theorem phi_zero (A : Finset Server) : (phi π A).eval 0 = 1 := by simp [phi, eval_prod]

omit [Fintype Server] in
theorem phi_degree (A : Finset Server) : (phi π A).natDegree ≤ #A := by
  refine (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp))
  compute_degree

omit [Fintype Server] in
theorem φ_mem (nonzero : ∀ k, π.point k ≠ 0) {A : Finset Server} {k : Server} (h : k ∈ A) : φ π A k = 0 :=
  prod_eq_zero h (by rw [div_self (nonzero k), sub_self])

/-- The polynomial whose values are the shares. -/
noncomputable def through {d : ℕ} (c : Poly F d) (x : F) : F[X] := c.1 + C (x - c.1.eval 0)

omit [Fintype Server] in
theorem through_point {d : ℕ} (c : Poly F d) (x : F) (k : Server) : (through c x).eval (π.point k) = share π c x k := by
  simp [through, share]; ring

theorem through_zero {d : ℕ} (c : Poly F d) (x : F) : (through c x).eval 0 = x := by simp [through]

theorem through_degree {d : ℕ} (c : Poly F d) (x : F) : (through c x).natDegree ≤ d := by
  rw [through, natDegree_add_C]; exact Poly.natDegree_le _ c

omit [Fintype Server] in
theorem sum_ζ (S : Finset Server) (μ : Sym2 Server → F) : ∑ k ∈ S, ∑ i ∈ S.erase k, sign π k i * μ s(i, k) = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have split (k) (hk : k ∈ S) : ∑ i ∈ (insert j S).erase k, sign π k i * μ s(i, k) =
        sign π k j * μ s(j, k) + ∑ i ∈ S.erase k, sign π k i * μ s(i, k) := by
      rw [erase_insert_of_ne (by rintro rfl; exact hj hk), sum_insert fun h => hj (mem_of_mem_erase h)]
    rw [sum_insert hj, erase_insert hj, sum_congr rfl split, sum_add_distrib, ih, add_zero, ← sum_add_distrib]
    refine sum_eq_zero fun k hk => ?_
    rw [sign_swap π (show k ≠ j by rintro rfl; exact hj hk), Sym2.eq_swap]
    ring

/-- The prescribed values add up to `s + a (pw - pw')`. -/
theorem sum_val (high : 2 * π.f₀ < π.T) (nonzero : ∀ k, π.point k ≠ 0) (S : Sets Server π.T) (tab : Name π → F)
    (cs : Poly F (π.T - 1)) (cp cx : Poly F π.f₀) (s pw pw' : F) :
    ∑ k ∈ S.1, val π S.1 tab k (share π cs s k) (share π cp pw k) (share π cx pw' k) =
      s + (∑ A, tab (.inl A)) * (pw - pw') := by
  let a : F[X] := ∑ A : Sets Server π.f₀, C (tab (.inl A)) * phi π A.1
  have low : a.natDegree ≤ π.f₀ := natDegree_sum_le_of_forall_le _ _ fun A _ =>
    (natDegree_C_mul_le _ _).trans ((phi_degree π _).trans A.2.le)
  have deg : (through cs s + a * (through cp pw - through cx pw')).natDegree < #S.1 := by
    have := through_degree cs s
    have := through_degree cp pw
    have := through_degree cx pw'
    have := natDegree_sub_le (through cp pw) (through cx pw')
    have := natDegree_mul_le (p := a) (q := through cp pw - through cx pw')
    have := natDegree_add_le (through cs s) (a * (through cp pw - through cx pw'))
    rw [S.2]
    omega
  have := sum_β π deg
  simp only [eval_add, eval_mul, eval_sub, through_point, through_zero, a, eval_finsetSum, eval_C, phi_point, phi_zero,
    mul_one] at this
  simp only [val, sum_add_distrib, sum_ζ π S.1 fun e => tab (.inr e), add_zero]
  rw [← this]
  refine sum_congr rfl fun k _ => ?_
  congr 3
  rw [sum_filter]
  exact sum_congr rfl fun A _ => by
    split_ifs with h
    · simp [φ_mem π nonzero h]
    · ring

end OneRound.Sharing
