import Moulin.Proof.Lines.Chain.Spec
open Common
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.OneKey
open Classical Finset Shared.Games Moulin.Proof.Lines.Chain
open Shared.Gauss (times conj)

theorem size_le {n m : ℕ} {v : Fin n → ℤ} : size v ≤ m ↔ ∀ i, |v i| ≤ m := by
  simp only [size, Finset.sup_le_iff, mem_univ, true_imp_iff]
  exact forall_congr' fun i => by rw [Int.abs_eq_natAbs, Int.ofNat_le]
theorem key_range (s : Pair) (h : s ∈ keyLaw.support) : InRange s := by
  obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  refine ⟨size_le.2 fun i => ?_, size_le.2 fun i => ?_⟩
  · have := (e.1 i).2
    simp only [keyOf, abs_le]
    omega
  · have := (e.2 i).2
    simp only [keyOf, abs_le]
    omega

theorem conj_sq (a : Fin 256 → ℤ) (e : Fin 256) : conj a e ^ 2 = a (-e) ^ 2 := by
  unfold conj; split_ifs with h
  · rw [h, neg_zero]
  · rw [neg_sq]
theorem sum_neg_sq (a : Fin 256 → ℤ) : ∑ e, a (-e) ^ 2 = ∑ e, a e ^ 2 := Equiv.sum_comp (Equiv.neg _) fun e => a e ^ 2
theorem auto_zero (a : Fin 256 → ℤ) : times a (conj a) 0 = ∑ e, a e ^ 2 := by
  rw [← sum_neg_sq]
  refine sum_congr rfl fun e _ => ?_
  unfold conj
  by_cases h : e = 0
  · subst h; simp [sq]
  · rw [if_neg (by simpa using h), if_neg h, zero_sub]; ring
theorem auto_le (a : Fin 256 → ℤ) (k : Fin 256) : |times a (conj a) k| ≤ times a (conj a) 0 := by
  have one (e : Fin 256) : 2 * |(if e ≤ k then a (k - e) else -a (k - e)) * conj a e| ≤ a (k - e) ^ 2 + a (-e) ^ 2 := by
    have : |(if e ≤ k then a (k - e) else -a (k - e))| = |a (k - e)| := by split_ifs <;> simp
    rw [abs_mul, this, ← conj_sq, ← sq_abs (a _), ← sq_abs (conj a e)]
    nlinarith [sq_nonneg (|a (k - e)| - |conj a e|)]
  have := sum_le_sum fun e (_ : e ∈ univ) => one e
  rw [← mul_sum, sum_add_distrib, sum_neg_sq,
    show ∑ e, a (k - e) ^ 2 = ∑ e, a e ^ 2 from Equiv.sum_comp (Equiv.subLeft k) fun e => a e ^ 2] at this
  have := abs_sum_le_sum_abs (fun e => (if e ≤ k then a (k - e) else -a (k - e)) * conj a e) univ
  rw [auto_zero]; unfold times; linarith
def selfSum {n : ℕ} (v : Vec n ℤ) (k : Fin 256) : ℤ := ∑ j, times (part v j) (conj (part v j)) k
theorem selfSum_le {n : ℕ} (v : Vec n ℤ) (k : Fin 256) : |selfSum v k| ≤ selfSum v 0 :=
  (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => auto_le ..)
theorem selfSum_zero {n : ℕ} {v : Vec n ℤ} {m : ℕ} (h : size v ≤ m) : selfSum v 0 ≤ n * (256 * m ^ 2) := by
  unfold selfSum
  refine (sum_le_card_nsmul _ _ (256 * (m : ℤ) ^ 2) fun j _ => ?_).trans (by simp)
  rw [auto_zero]
  refine (sum_le_card_nsmul _ _ ((m : ℤ) ^ 2) fun e _ => ?_).trans (by simp)
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (size_le.1 h _) 2
theorem gram'_eq (cls : Class) (s : Pair) : ∃ ρ : ℤ, 0 ≤ ρ ∧ ρ ≤ 36 ∧ cls.row.cap0 ≤ 250040 ∧
    ∀ k, gram' cls.row s k = selfSum s.1 k + ρ * selfSum s.2 k := by
  rcases Class.stock_cases cls with ⟨w, d, e⟩ | ⟨w, d, e⟩ <;> rw [e]
  · refine ⟨16, by norm_num, by norm_num, by simp [Class.stock], fun k => ?_⟩
    show ((5 : ℕ) ^ 2 * selfSum s.1 k + (20 : ℕ) ^ 2 * selfSum s.2 k) / (5 : ℕ) ^ 2 = _
    push_cast; omega
  · refine ⟨16, by norm_num, by norm_num, by simp [Class.stock], fun k => ?_⟩
    show ((6 : ℕ) ^ 2 * selfSum s.1 k + (24 : ℕ) ^ 2 * selfSum s.2 k) / (6 : ℕ) ^ 2 = _
    push_cast; omega
theorem val_small {x : ℤ} (h : 0 ≤ x) (h' : x < P) : ((x : Fp).val : ℤ) = x := by
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h h']
theorem passes_of_bits (cls : Class) {s : Pair} (hs : InRange s) (hb : bits cls.row s = (true, true)) : Passes cls.row s := by
  obtain ⟨ρ, ρ0, ρ1, cap, e⟩ := gram'_eq cls s
  have x0 := selfSum_le s.1 0; have y0 := selfSum_le s.2 0
  have x1 := selfSum_zero hs.1; have y1 := selfSum_zero hs.2
  have x2 := (abs_nonneg _).trans x0; have y2 := (abs_nonneg _).trans y0
  have le (k : Fin 256) : |gram' cls.row s k| ≤ gram' cls.row s 0 := by
    rw [e, e]
    refine (abs_add_le ..).trans (add_le_add (selfSum_le ..) ?_)
    rw [abs_mul, abs_of_nonneg ρ0]; exact mul_le_mul_of_nonneg_left (selfSum_le ..) ρ0
  have g0 := (abs_nonneg _).trans (le 0)
  have g1 : gram' cls.row s 0 < P := by
    rw [e]; push_cast at x1 y1 ⊢; nlinarith
  simp only [bits, Prod.mk.injEq, decide_eq_true_eq] at hb
  have first : gram' cls.row s 0 ≤ cls.row.cap0 := by rw [← val_small g0 g1]; exact_mod_cast hb.1
  have s0 : 0 ≤ sides (gram' cls.row s · ^ 2) := sum_nonneg fun _ _ => sq_nonneg _
  have s1 : sides (gram' cls.row s · ^ 2) < P := by
    have c : (cls.row.cap0 : ℤ) ≤ 250040 := by exact_mod_cast cap
    have b (k : Fin 256) : gram' cls.row s k ^ 2 ≤ 250040 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((le k).trans (first.trans c)) 2
    refine ((sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => sq_nonneg _).trans
      (sum_le_card_nsmul _ _ _ fun k _ => b k)).trans_lt (by simp)
  exact ⟨first, by rw [← val_small s0 s1]; exact_mod_cast hb.2⟩

def wide (A : Mat) (s : Pair) (c : Fin (6 * 256)) : ℤ :=
  ∑ j, ringMul (fun k => (A c.divNat j k).valMinAbs) s.1 j c.modNat + s.2 c
theorem wide_le (A : Mat) {s : Pair} (hs : InRange s) (c : Fin (6 * 256)) : |wide A s c| ≤ 9601 * q := by
  have one (j : Fin 5) : |ringMul (fun k => (A c.divNat j k).valMinAbs) s.1 j c.modNat| ≤ 256 * (4190208 * 15) := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (4190208 * 15) fun e _ => ?_).trans (by simp))
    have a (k : Fin 256) : |(A c.divNat j k).valMinAbs| ≤ 4190208 := by
      have := ZMod.natAbs_valMinAbs_le (A c.divNat j k); rw [Int.abs_eq_natAbs]; exact_mod_cast this
    rw [abs_mul]
    refine mul_le_mul ?_ ((size_le.1 hs.1 _).trans (by norm_num)) (abs_nonneg _) (by norm_num)
    split_ifs
    exacts [a _, by rw [abs_neg]; exact a _]
  have := (abs_sum_le_sum_abs ..).trans (sum_le_card_nsmul univ _ _ fun j _ => one j)
  have := size_le.1 hs.2 c
  refine (abs_add_le ..).trans ?_
  simp at *; linarith
theorem wide_cast (A : Mat) (s : Pair) (c : Fin (6 * 256)) : (wide A s c : Fq) = Common.image A s c := by
  simp [wide, Common.image, Mat.app, ringMul, modq, apply_ite (Int.cast : ℤ → Fq)]
theorem opened_val (A : Mat) {s : Pair} (hs : InRange s) (qm : Quotient) (c : Fin (6 * 256))
    (h : (opened A s qm c).val < 2 ^ 20 * q) : ((opened A s qm c).val : ℤ) = wide A s c + q * (qm c).val := by
  have e : ((opened A s qm c).val : ℤ) = (wide A s c + q * (qm c).val) % P := ZMod.val_intCast _
  have := abs_le.1 (wide_le A hs c)
  have := (qm c).2
  have h' : ((opened A s qm c).val : ℤ) < 2 ^ 20 * q := by exact_mod_cast h
  push_cast at *
  omega
theorem opened_live (A : Mat) {s : Pair} (hs : InRange s) : ∃ φ : Quotient → Quotient,
    (∀ qm, (∀ c, (opened A s qm c).val < 2 ^ 20 * q) →
      reduced (opened A s qm) = Common.image A s ∧ opened A s qm = raised (Common.image A s) (φ qm)) ∧
    ∀ a b, (∀ c, (opened A s a c).val < 2 ^ 20 * q) → (∀ c, (opened A s b c).val < 2 ^ 20 * q) → φ a = φ b → a = b := by
  let φ (qm : Quotient) : Quotient := fun c => ⟨(opened A s qm c).val / q % 2 ^ 20, Nat.mod_lt _ (by norm_num)⟩
  have main (qm) (h : ∀ c, (opened A s qm c).val < 2 ^ 20 * q) :
      reduced (opened A s qm) = Common.image A s ∧ opened A s qm = raised (Common.image A s) (φ qm) := by
    have e : reduced (opened A s qm) = Common.image A s := funext fun c => by
      have := congrArg (Int.cast : ℤ → Fq) (opened_val A hs qm c (h c))
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast q, ZMod.natCast_self, zero_mul, add_zero, Int.cast_natCast] at this
      exact this.trans (wide_cast ..)
    refine ⟨e, funext fun c => ?_⟩
    have lt : (opened A s qm c).val / q < 2 ^ 20 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h c)
    simp only [raised, ← e, reduced, φ, ZMod.val_natCast, Nat.mod_eq_of_lt lt, Nat.mod_add_div, ZMod.natCast_zmod_val]
  refine ⟨φ, main, fun a b ha hb e => funext fun c => Fin.ext ?_⟩
  have := opened_val A hs a c (ha c)
  rw [(main a ha).2, e, ← (main b hb).2, opened_val A hs b c (hb c)] at this
  push_cast at this
  omega
end Moulin.Proof.Lines.OneKey
