import Potluck.Spec.Marked
import Faest.Proof.BitsLin
import Faest.Spec.Tables.All
/-! `W_tree` is injective for the regenerated tables: Gaussian elimination in the kernel. -/
namespace Faest
namespace BlackBox.Pred

/-- Clear bit `b` of `x` by adding `v`. -/
def clear (v b x : Nat) : Nat := Nat.xor x (Nat.mul v (Nat.mod (Nat.shiftRight x b) 2))

/-- The vectors `f 0, …, f (n-1)` are independent. The matches make the kernel evaluate each pivot once. -/
noncomputable def indep (n : Nat) : (Nat → Nat) → Bool :=
  Nat.rec (fun _ => true) (fun n rest f =>
    match f n with
    | 0 => false
    | v + 1 => match Nat.add (v + 1).log2 1 with
      | 0 => false
      | b + 1 => (v + 1).testBit b && rest fun j => clear (v + 1) b (f j)) n

theorem clear_eq (v b x) : clear v b x = x ^^^ if x.testBit b then v else 0 := by
  show x ^^^ v * (x >>> b % 2) = _
  rw [Nat.shiftRight_eq_div_pow, ← Nat.toNat_testBit]
  cases x.testBit b <;> simp

theorem clear_xor (v b x y) : clear v b (x ^^^ y) = clear v b x ^^^ clear v b y := by
  simp only [clear_eq, Nat.testBit_xor]
  refine Nat.eq_of_testBit_eq fun i => ?_
  cases x.testBit b <;> cases y.testBit b <;> simp <;> grind

theorem indep_spec {n f} (h : indep n f = true) (c : Nat → Bool) (e : xorNat n (fun j => if c j then f j else 0) = 0) :
    ∀ j, j < n → c j = false := by
  induction n generalizing f with
  | zero => exact fun _ h => nomatch h
  | succ n ih =>
    obtain ⟨b, hb, hr⟩ : ∃ b, (f n).testBit b = true ∧ indep n (fun j => clear (f n) b (f j)) = true := by
      unfold indep at h
      dsimp only at h
      cases hf : f n with
      | zero => rw [hf] at h; cases h
      | succ v => rw [hf] at h; exact ⟨_, Bool.and_eq_true_iff.1 h⟩
    have z : clear (f n) b 0 = 0 := by simp [clear_eq]
    have v : clear (f n) b (f n) = 0 := by simp [clear_eq, hb]
    have e' := congrArg (clear (f n) b) e
    rw [map_xorNat _ z (clear_xor _ _), xorNat_succ] at e'
    simp only [apply_ite (clear (f n) b), z, v, ite_self, Nat.xor_zero] at e'
    have lo := ih hr e'
    rw [xorNat_succ, xorNat_eq_zero fun j hj => by simp [lo j hj], Nat.zero_xor] at e
    intro j hj
    by_cases hn : j < n
    · exact lo j hn
    rw [show j = n by omega]
    cases hc : c n
    · rfl
    · simp only [hc, ite_true] at e; simp [e] at hb

theorem wtree_of_indep (r : RawTables) (P : Params) {n m} (hn : P.nD = n) (hm : P.lam = m)
    (h : indep n (fun j => r.Wtree.getD j 0 % 2 ^ m) = true) (x y)
    (e : matVec (r.toTables P).Wtree x = matVec (r.toTables P).Wtree y) : x = y := by
  subst hn hm
  have z := congrArg BitVec.toNat (bv_xor_eq_zero_iff.2 e)
  rw [← matVec_xor, matVec_eq_bvSum, toNat_bvSum] at z
  refine bv_xor_eq_zero_iff.1 (bv_ext fun i hi => ?_)
  rw [indep_spec h (x ^^^ y).getLsbD (Eq.trans (xorNat_congr fun j hj => ?_) z) i hi, BitVec.getLsbD_zero]
  simp only [RawTables.toTables, getD_ofFn _ j hj]
  split <;> simp

theorem indep128_11_7 : indep 121 (fun j => t128_11_7.Wtree.getD j 0 % 2 ^ 128) = true := by decide +kernel
theorem indep128_17_8 : indep 120 (fun j => t128_17_8.Wtree.getD j 0 % 2 ^ 128) = true := by decide +kernel
theorem indep192_16_12 : indep 180 (fun j => t192_16_12.Wtree.getD j 0 % 2 ^ 192) = true := by decide +kernel
theorem indep192_24_8 : indep 184 (fun j => t192_24_8.Wtree.getD j 0 % 2 ^ 192) = true := by decide +kernel
theorem indep256_22_6 : indep 250 (fun j => t256_22_6.Wtree.getD j 0 % 2 ^ 256) = true := by decide +kernel
theorem indep256_33_8 : indep 248 (fun j => t256_33_8.Wtree.getD j 0 % 2 ^ 256) = true := by decide +kernel
theorem indep192_16_8 : indep 184 (fun j => t192_16_8.Wtree.getD j 0 % 2 ^ 192) = true := by decide +kernel
theorem indep192_25_8 : indep 184 (fun j => t192_25_8.Wtree.getD j 0 % 2 ^ 192) = true := by decide +kernel

end BlackBox.Pred
open BlackBox.Pred

theorem regenTables_wtree (s : ParamSet) (b : Bool) : (faest s s.regenTables b).WtreeInjective := by
  cases s
  · exact wtree_of_indep t128_11_7 ParamSet.f128s.params rfl rfl indep128_11_7
  · exact wtree_of_indep t128_17_8 ParamSet.f128f.params rfl rfl indep128_17_8
  · exact wtree_of_indep t192_16_12 ParamSet.f192s.params rfl rfl indep192_16_12
  · exact wtree_of_indep t192_24_8 ParamSet.f192f.params rfl rfl indep192_24_8
  · exact wtree_of_indep t256_22_6 ParamSet.f256s.params rfl rfl indep256_22_6
  · exact wtree_of_indep t256_33_8 ParamSet.f256f.params rfl rfl indep256_33_8
  · exact wtree_of_indep t128_11_7 ParamSet.em128s.params rfl rfl indep128_11_7
  · exact wtree_of_indep t128_17_8 ParamSet.em128f.params rfl rfl indep128_17_8
  · exact wtree_of_indep t192_16_8 ParamSet.em192s.params rfl rfl indep192_16_8
  · exact wtree_of_indep t192_25_8 ParamSet.em192f.params rfl rfl indep192_25_8
  · exact wtree_of_indep t256_22_6 ParamSet.em256s.params rfl rfl indep256_22_6
  · exact wtree_of_indep t256_33_8 ParamSet.em256f.params rfl rfl indep256_33_8

end Faest
