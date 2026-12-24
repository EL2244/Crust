import DealtWrap.Protocol.Proof.Views
/-! # The sharing of the key: `T` points give the key, and fewer are uniform -/
noncomputable section
namespace DealtWrap.Protocol
open Common Finset Classical Polynomial
open Function hiding eval
open scoped ENNReal
variable {S : Setting}

theorem weight_pow (v : S.Valid) (members : Finset (Party S)) {e : ℕ} (he : e < #members) :
    ∑ i ∈ members, weight members i * S.number i ^ e = 0 ^ e := by
  have h := congrArg (eval 0) (Lagrange.eq_interpolate (f := (X : Fq[X]) ^ e) (s := members) v.1.injOn
    (by rw [degree_X_pow]; exact_mod_cast he))
  rw [Lagrange.interpolate_apply, eval_finsetSum] at h
  simp only [eval_pow, eval_X, eval_mul, eval_C] at h
  rw [h]
  refine sum_congr rfl fun i _ => (mul_comm _ _).trans (congrArg _ ?_)
  rw [Lagrange.basis, eval_prod, weight]
  refine prod_congr rfl fun l _ => ?_
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, zero_sub]
  rw [← neg_sub (S.number l), inv_neg]; ring

theorem joins (v : S.Valid) {s : Pair} {points} (h : points ∈ (sharing S s).support) (members : Finset (Party S))
    (hm : #members = S.T) : ∑ i ∈ members, weight members i • points i = modq s.1 := by
  obtain ⟨f, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  have T1 : 0 < S.T := lt_of_le_of_lt (Nat.zero_le _) v.2.2
  have one := weight_pow v members (e := 0) (by omega)
  simp only [pow_zero, mul_one] at one
  simp only [smul_add, sum_add_distrib, smul_sum, smul_smul]
  rw [← sum_smul, one, one_smul, sum_comm, sum_eq_zero fun k _ => ?_, add_zero]
  rw [← sum_smul]
  exact (congrArg (· • f k) (weight_pow v members (e := k + 1) (by have := k.2; omega))).trans (by simp)

theorem reaches (v : S.Valid) (u : Party S → Vec 5 Fq) : ∃ f : Fin (S.T - 1) → Vec 5 Fq, ∀ i ∈ S.corrupt,
    ∑ e : Fin (S.T - 1), S.number i ^ (e.val + 1) • f e = u i := by
  let p (k : Fin (5 * 256)) : Fq[X] := Lagrange.interpolate S.corrupt S.number fun i => u i k / S.number i
  refine ⟨fun e k => (p k).coeff e, fun i hi => funext fun k => ?_⟩
  have hd : (p k).degree < (S.T - 1 : ℕ) := (Lagrange.degree_interpolate_lt _ v.1.injOn).trans_le (by have := v.2.2; exact_mod_cast (by omega))
  have h1 : (p k).eval (S.number i) = u i k / S.number i := Lagrange.eval_interpolate_at_node _ v.1.injOn hi
  have h2 : (p k).eval (S.number i) = ∑ e : Fin (S.T - 1), (p k).coeff e * S.number i ^ e.val := by
    by_cases z : p k = 0
    · simp [z]
    · rw [eval_eq_sum_range' ((natDegree_lt_iff_degree_lt z).2 hd), Finset.sum_range]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← mul_div_cancel₀ (u i k) (v.2.1 i), ← h1, h2, mul_sum]
  exact sum_congr rfl fun e _ => by ring

/-- The points of the corrupt parties are uniform, whatever the key is. -/
theorem leaked_uniform (v : S.Valid) (s : Pair) (φ : (Party S → Option (Vec 5 Fq)) → ℝ≥0∞) :
    mean (sharing S s) (fun p => φ (leaked p)) = mean (unif (Party S → Vec 5 Fq)) fun p => φ (leaked p) := by
  choose F hF using reaches v
  let P (f : Fin (S.T - 1) → Vec 5 Fq) (i : Party S) := modq s.1 + ∑ e : Fin (S.T - 1), S.number i ^ (e.val + 1) • f e
  have shift (u f) : leaked (P (f + F u)) = leaked (P f + u) := funext fun i => by
    unfold leaked
    split_ifs with h
    · simp only [P, Pi.add_apply, smul_add, sum_add_distrib, hF u i h, add_assoc]
    · rfl
  calc mean (sharing S s) (fun p => φ (leaked p)) = mean (unif _) fun f => φ (leaked (P f)) := mean_map ..
    _ = mean (unif (Party S → Vec 5 Fq)) fun u => mean (unif _) fun f => φ (leaked (P f + u)) := by
      refine (mean_const _ _).symm.trans (congrArg _ (funext fun u => ?_))
      rw [← mean_unif_equiv (Equiv.addRight (F u))]
      exact congrArg _ (funext fun f => congrArg φ (shift u f))
    _ = _ := by
      rw [mean_comm]
      refine (congrArg _ (funext fun f => ?_)).trans (mean_const _ _)
      exact mean_unif_equiv (Equiv.addLeft (P f)) fun p => φ (leaked p)

/-- The simulator reads the points of the corrupt parties alone. -/
theorem simulate_leaked {Q : Type} {R : Q → Type} (H a₀ t) (points : Party S → Vec 5 Fq) :
    (simulate H a₀ t points : (x : Call S) → Sim S → Code Q R _) = simulate H a₀ t fun i => (leaked points i).getD 0 := by
  funext x σ
  cases x with
  | set n members holds known =>
    have : ∑ i ∈ members ∩ S.corrupt, weight members i • points i =
        ∑ i ∈ members ∩ S.corrupt, weight members i • (leaked points i).getD 0 :=
      sum_congr rfl fun i hi => by rw [leaked, if_pos (mem_inter.1 hi).2]; rfl
    simp only [simulate, this]
  | _ => rfl
end DealtWrap.Protocol
