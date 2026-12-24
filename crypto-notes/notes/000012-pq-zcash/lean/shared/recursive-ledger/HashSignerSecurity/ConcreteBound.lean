import HashSignerSecurity.WordForgeryGame
import HashSignerSecurity.PoissonBounds
/-! The bound at the set 77,84,8,26,11,(5,5,6)^4: up to 2^46 keys, of which up to 2^30 sign 2^64 messages and the others up to 32. -/
open Classical Finset BigOperators
namespace QuantumVerifier
open TowerField Leaf CompiledCircuits HashSigs HashSigs.OracleWorlds HashSigs.Cover
open WordSigSet (L std)
set_option exponentiation.threshold 30000
theorem fit_std (c ctx) : Fit (WordSigSet.Set.of c ctx std) := ⟨(WordSigSet.std_ok ctx).1, (by decide : 0 < 84), (by decide : 12 ≤ 1024), (by decide : 0 < 8 ∧ 8 ≤ 10), (by decide : 26 ≤ 32),
  (by decide : ∀ l < 12, 0 < [5, 5, 6, 5, 5, 6, 5, 5, 6, 5, 5, 6].getD l 0)⟩
variable {S : WordSigSet.Set} [F : Fact (Fit S)] {U : Type} [Fintype U]
theorem cov_le {Q} (h : S.hs.sum = 64) (l : Fin Q → Dig S) : (abs S U).cov l ≤ share l := pr_mono fun D a i => by
  have n : ∀ D, ixb S D = ChainSigSet.bitsOf D.1 := fun D => List.take_of_length_le (by simp [ChainSigSet.bitsOf, h])
  obtain ⟨j, _, -, e⟩ := a ⟨.fs (ixb S D) i (lvD S D i), by simp [n, ChainSigSet.bitsOf, h], i.2, by simp [lvD]⟩ ⟨i, i.2, rfl⟩
  obtain ⟨x, rfl, y⟩ := Sc.fs.inj e
  simp only [n, lvD, i.2, dite_true, List.ofFn_inj] at x y
  exact ⟨j, BitVec.eq_of_getLsbD_eq fun i h => by simpa [ChainSigSet.bitsOf, h] using congrArg (·[i]?) x.symm, y.symm⟩
theorem X1_26 : X1 (2 ^ 64) (1 / 2 ^ 64) 256 26 ≤ 21 / 100 / 2 ^ 141 := by
  have := X1_le 1 26 60 (by norm_num) (by norm_num) (by norm_num) (21 / 100 / 2 ^ 141) (by decide +kernel)
  rw [one_mul] at this; push_cast at this; exact_mod_cast this
theorem X2_26 : X2 (2 ^ 64) (1 / 2 ^ 64) 256 26 ≤ 1 / 2 ^ 253 := by
  have := X2_le 26 (1 / 2 ^ 253) (by decide +kernel)
  push_cast at this; exact_mod_cast this
omit F in
/-- n digests cover at most n^k -/
theorem share_few {I J : Type} [Fintype I] [Fintype J] {k n} (h : 0 < k) (l : Fin n → I × (Fin k → J)) : share l ≤ n ^ k / (crd I * crd J ^ k) :=
  (pr_mono (F := fun D => ∃ f : Fin k → Fin n, D = ((l (f ⟨0, h⟩)).1, fun i => (l (f i)).2 i)) fun D a => by
    choose f a using a; exact ⟨f, Prod.ext (a _).1.symm (funext fun i => (a i).2.symm)⟩).trans ((pr_exists _).trans (by simp [pr_eq, crd, div_eq_mul_inv]))
/-- the keys in B sign up to 2^64 messages, the others up to 32 -/
theorem eps2_le {Q : U → ℕ} (B : Finset U) (hQ : ∀ u, if u ∈ B then Q u = 2 ^ 64 else Q u ≤ 32) (hB : B.card ≤ 2 ^ 30) (hU : crd U ≤ 2 ^ 46) (h : S.hs.sum = 64) (v : S.v = 77) (a : S.a = 8) (k : S.k = 26) (z : S.z = 11) :
    𝔼 l : (u : U) → Fin (Q u) → Dig S, eps2 (abs S U) (1 / 2 ^ (2 * (S.v - 1))) l ≤ 101 / 100 / 2 ^ 152 := by
  have I : crd K = 2 ^ 64 := by simp [crd, card_K]; norm_num
  have J : crd (Fin S.a → Bool) = 256 := by simp [crd, a]
  have x := X1_26; have y := X2_26
  have w : ∀ u ∈ B, 𝔼 l : (u : U) → Fin (Q u) → Dig S, (share (l u) - X1 (2 ^ 64) (1 / 2 ^ 64) 256 26) ^ 2 ≤ 1 / 2 ^ 64 * (1 / 2 ^ 253) := fun u m => by
    have := var_share (I := K) (J := Fin S.a → Bool) (Q := Q u) (k := S.k); have e := hQ u; rw [if_pos m] at e
    rw [show X1 (Q u) _ _ _ = X1 (2 ^ 64) (1 / 2 ^ 64) 256 26 by rw [I, J, e, k], show X2 (Q u) _ _ _ = X2 (2 ^ 64) (1 / 2 ^ 64) 256 26 by rw [I, J, e, k], I] at this
    exact ((⟨(· u), fun l => Function.update l u, by simp, by simp⟩ : Lens ((u : U) → Fin (Q u) → Dig S) _).expect_get fun l => (share l - _) ^ 2).trans_le (this.trans (mul_le_mul_of_nonneg_left y (by positivity)))
  generalize X1 _ _ _ _ = X at x w
  refine (expect_le_expect (g := fun l => 1 / 2 ^ 11 * (1 / 2 ^ 141 + (∑ u ∈ B, (share (l u) - X) ^ 2) * (100 / 316 * 2 ^ 141))) fun l _ => ?_).trans ?_
  · have p : 0 ≤ (∑ u ∈ B, (share (l u) - X) ^ 2) * (100 / 316 * 2 ^ 141) := by positivity
    refine max_le (le_trans (b := 1 / 2 ^ 152) (max_le ?_ (max_le (by rw [v]) ?_)) (by linarith)) (mul_le_mul (z ▸ pr_zero) (Real.iSup_le (fun u => (cov_le h _).trans ?_) (by positivity)) (Real.iSup_nonneg fun _ => pr_nonneg _) (by positivity))
    · simp only [crd, card_L]; norm_num
    · rw [show crd (ty S U).Out = 2 ^ 256 by simp only [crd, card_D]; norm_num, div_le_iff₀ (by positivity)]; exact hU.trans (by norm_num)
    · have e := hQ u; split at e
      · have := single_le_sum (f := fun u => (share (l u) - X) ^ 2) (fun _ _ => sq_nonneg _) ‹_›
        nlinarith [sq_nonneg ((share (l u) - X) * 2 ^ 141 - 158 / 100)]
      · refine (share_few (by omega) _).trans (le_trans ?_ (le_add_of_nonneg_right p))
        rw [I, J, k]; exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 e) _) (by positivity)).trans (by norm_num)
  · rw [← mul_expect, expect_add_distrib, Fintype.expect_const, ← expect_mul, expect_sum_comm]
    have := (sum_le_card_nsmul _ _ _ w).trans (nsmul_le_nsmul_left (by positivity) hB)
    rw [nsmul_eq_mul] at this; push_cast at this; linarith
theorem eps1_le (hU : crd U ≤ 2 ^ 46) : eps1 (ty S U) ≤ 1 / 2 ^ 176 := by
  have : crd U / crd Dg ≤ 1 / 2 ^ 176 := by rw [show crd Dg = 2 ^ 256 by simp only [crd, card_D]; norm_num, div_le_iff₀ (by positivity)]; exact hU.trans (by norm_num)
  exact max_le (by simp only [crd, card_L, Fintype.card_fin]; norm_num) (max_le this this)
instance (c ctx) : Fact (Fit (WordSigSet.Set.of c ctx std)) := ⟨fit_std c ctx⟩
end QuantumVerifier
