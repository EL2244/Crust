import Graupel.Adaptive.Statement.Shares
import Common.Tools.Mean
import Graupel.LockHides.Proof.Each
/-! # Shamir shares modulo Q: interpolation, and a fresh point is uniform -/
noncomputable section
namespace Graupel.Adaptive
open Classical Finset Function Common Polynomial
open scoped ENNReal

theorem vanish {R ι : Type} [CommRing R] [Nontrivial R] (x : ι → R) (S : Finset ι) : ∀ p : R[X],
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsUnit (x i - x j)) → p.degree < #S → (∀ i ∈ S, p.eval (x i) = 0) → p = 0 := by
  induction S using Finset.induction_on with
  | empty => exact fun p _ h _ => degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 (by simpa using h))
  | insert a S ha ih =>
    intro p hu hd hz
    by_contra p0
    have e := mul_divByMonic_eq_iff_isRoot.2 (hz a (mem_insert_self ..))
    refine p0 (e.symm.trans (mul_eq_zero_of_right _
      (ih _ (fun i hi j hj => hu i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)) ?_ fun i hi => ?_)))
    · rw [card_insert_of_notMem ha, degree_eq_natDegree p0, Nat.cast_lt] at hd
      refine (degree_divByMonic_lt p _ p0 (by rw [degree_X_sub_C]; norm_num)).trans_le ?_
      rw [degree_eq_natDegree p0]
      exact_mod_cast Nat.lt_succ_iff.1 hd
    · have := hz i (mem_insert_of_mem hi)
      rw [← e, eval_mul, eval_sub, eval_X, eval_C] at this
      exact (hu i (mem_insert_of_mem hi) a (mem_insert_self ..) fun q => ha (q ▸ hi)).mul_right_eq_zero.1 this

def point (j : Party) : ZQ := (j.val + 1 : ℕ)
theorem small_unit {n : ℕ} (h0 : 0 < n) (h : n ≤ 128) : IsUnit (n : ZQ) :=
  (ZMod.isUnit_iff_coprime n Q).2 ((by decide +kernel : ∀ n < 129, 0 < n → Nat.Coprime n Q) n (by omega) h0)
theorem point_unit (j : Party) : IsUnit (point j) := small_unit (by omega) (by omega)
theorem gap_unit {i j : Party} (h : i ≠ j) : IsUnit (point i - point j) := by
  have key {i j : Party} (h : j < i) : IsUnit (point i - point j) := by
    have : point i - point j = ((i.val - j.val : ℕ) : ZQ) := by rw [Nat.cast_sub h.le, point, point]; push_cast; ring
    exact this ▸ small_unit (Nat.sub_pos_of_lt h) (by omega)
  rcases lt_or_gt_of_ne h with l | l
  · simpa using (key l).neg
  · exact key l
instance : Nontrivial ZQ := ZMod.nontrivial_iff.2 (by decide +kernel)

theorem lagrange_pow (S : Finset Party) {e : ℕ} (he : e < #S) : ∑ j ∈ S, lagrange S j * point j ^ e = 0 ^ e := by
  let b (j : Party) : ZQ[X] := ∏ k ∈ S.erase j, (X - C (point k)) * C (Ring.inverse (point j - point k))
  have z := vanish point S (∑ j ∈ S, b j * C (point j ^ e) - X ^ e) (fun i _ j _ => gap_unit) (by
    refine (degree_le_natDegree).trans_lt (Nat.cast_lt.2 ((natDegree_sub_le ..).trans_lt (max_lt ?_ (by simpa using he))))
    refine (natDegree_sum_le_of_forall_le _ _ (n := #S - 1) fun j hj => (natDegree_mul_C_le ..).trans
      ((natDegree_prod_le ..).trans ?_)).trans_lt (by omega)
    refine (sum_le_sum fun k _ => (natDegree_mul_C_le ..).trans (natDegree_X_sub_C_le _)).trans ?_
    simp [card_erase_of_mem hj]) fun i hi => by
      rw [eval_sub, eval_finsetSum, sum_eq_single i (fun j _ h => ?_) (fun h => absurd hi h)]
      · simp only [b, eval_mul, eval_prod, eval_sub, eval_X, eval_C, eval_pow]
        rw [prod_eq_one fun k hk => Ring.mul_inverse_cancel _ (gap_unit (ne_of_mem_erase hk).symm), one_mul, sub_self]
      · simp only [b, eval_mul, eval_prod]
        rw [prod_eq_zero (mem_erase.2 ⟨h.symm, hi⟩) (by simp), zero_mul]
  have := congrArg (Polynomial.eval (0 : ZQ)) (sub_eq_zero.1 z)
  simp only [b, eval_finsetSum, eval_mul, eval_prod, eval_sub, eval_X, eval_C, eval_pow] at this
  exact this

theorem lagrange_shares {M : Type} [AddCommGroup M] [Module ZQ M] {T : ℕ} (hT : 1 ≤ T) (key : M) (a : Fin (T - 1) → M)
    {S : Finset Party} (h : T ≤ #S) : ∑ j ∈ S, lagrange S j • (key + ∑ k, point j ^ (k.val + 1) • a k) = key := by
  have one := lagrange_pow S (e := 0) (by omega)
  simp only [pow_zero, mul_one] at one
  simp only [smul_add, sum_add_distrib, smul_sum, smul_smul]
  rw [← sum_smul, one, one_smul, sum_comm, sum_eq_zero fun k _ => ?_, add_zero]
  rw [← sum_smul]
  exact (congrArg (· • a k) (lagrange_pow S (e := k + 1) (by have := k.2; omega))).trans (by simp)

theorem lagrange_offsets {M : Type} [AddCommGroup M] [Module ZQ M] {T : ℕ} (hT : 1 ≤ T) (key : M) (a : Fin (T - 1) → M)
    (v : Party → M) {S : Finset Party} (h : T ≤ #S) :
    ∑ j ∈ S, lagrange S j • (key + ∑ k, point j ^ (k.val + 1) • a k + v j) = key + ∑ j ∈ S, lagrange S j • v j := by
  rw [sum_congr rfl fun j _ => smul_add .., sum_add_distrib, lagrange_shares hT key a h]

theorem parts_sum {T : ℕ} (hT : 1 ≤ T) (key : RQ) (a : Fin (T - 1) → RQ) (x : Opening) (h : T ≤ #x.S) :
    ∑ j ∈ x.S, x.part j (shares T key a j) = x.phase key := by
  have ne : x.S.Nonempty := card_pos.1 (by omega)
  simp only [Opening.part, sum_add_distrib]
  rw [← map_sum, Opening.phase, show ∑ j ∈ x.S, lagrange x.S j • (shares T key a j + x.offset j) = _ from
    lagrange_offsets hT key a x.offset h, sum_eq_single (x.S.min' ne) (fun j _ q => if_neg fun l => q (l.unique (isLeast_min' ..)))
    (fun q => absurd (min'_mem ..) q), if_pos (isLeast_min' ..)]

/-! ## A polynomial with uniform coefficients, read at a fresh point -/
variable {M : Type} [AddCommGroup M] [Module ZQ M] [Fintype M]
def ev : (n : ℕ) → (Fin n → M) → ZQ → M
  | 0, _, _ => 0
  | n + 1, a, x => a 0 + x • ev n (Fin.tail a) x
omit [Fintype M] in
theorem ev_eq : ∀ (n : ℕ) (a : Fin n → M) (x : ZQ), x • ev n a x = ∑ k, x ^ (k.val + 1) • a k
  | 0, _, _ => by simp [ev]
  | n + 1, a, x => by
    rw [ev, smul_add, ev_eq, Fin.sum_univ_succ, smul_sum]
    simp [smul_smul, pow_succ', Fin.tail]
omit [Module ZQ M] in
theorem mean_cons (n : ℕ) (F : (Fin (n + 1) → M) → ℝ≥0∞) :
    mean (unif _) F = mean (unif M) fun v => mean (unif (Fin n → M)) fun a => F (Fin.cons v a) := by
  rw [Lock.unif_each, Lock.unif_each, Lock.each_cons]; simp only [mean_bind, mean_map]
theorem newton (c : ZQ) : ∀ (n : ℕ) (F : (ZQ → M) → ℝ≥0∞), mean (unif _) (fun a => F (ev (n + 1) a)) =
    mean (unif M) fun v => mean (unif _) fun a => F fun x => v + (x - c) • ev n a x
  | 0, F => by
    rw [mean_cons]
    refine congrArg _ (funext fun v => congrArg _ (funext fun a => congrArg F (funext fun x => by simp [ev])))
  | n + 1, F => by
    have e (v : M) (a : Fin (n + 1) → M) : ev (n + 2) (Fin.cons v a) = fun x => v + x • ev (n + 1) a x := rfl
    rw [mean_cons]
    simp only [e, fun v => newton c n fun g => F fun x => v + x • g x]
    conv_rhs => simp only [mean_cons n]
    rw [mean_comm, mean_comm (unif M) (unif M) fun v w => mean _ fun a => F fun x => v + (x - c) • ev (n + 1) (Fin.cons w a) x]
    refine congrArg _ (funext fun w => ?_)
    rw [← mean_unif_equiv (Equiv.subRight (c • w))]
    refine congrArg _ (funext fun v => congrArg _ (funext fun a => congrArg F (funext fun x => ?_)))
    simp only [ev, Equiv.subRight_apply, Fin.cons_zero, Fin.tail_cons]
    module
def line (b : Party → M) (φ : Party → ZQ) (w : ZQ → M) (j : Party) : M := b j + φ j • w (point j)
theorem fresh (i : Party) (n : ℕ) (b : Party → M) (φ : Party → ZQ) (hφ : IsUnit (φ i)) (K : M → (Party → M) → ℝ≥0∞)
    (L : M → ℝ≥0∞) (h : ∀ v b', mean (unif _) (fun a => K v (line b' (fun j => φ j * (point j - point i)) (ev n a))) = L v) :
    mean (unif _) (fun a => K (line b φ (ev (n + 1) a) i) (line b φ (ev (n + 1) a))) = mean (unif M) L := by
  refine (newton (point i) n fun w => K (line b φ w i) (line b φ w)).trans ?_
  obtain ⟨w, hw⟩ := hφ
  rw [← mean_unif_equiv ((MulAction.toPerm w).trans (Equiv.addLeft (b i))) L]
  refine congrArg _ (funext fun v => Eq.trans (congrArg _ (funext fun a => ?_)) (h _ fun j => b j + φ j • v))
  congr 1
  · simp [line, ← hw, Units.smul_def]
  · funext j; simp only [line]; module
theorem shares_eq (T : ℕ) (key : RQ) (a : Fin (T - 1) → RQ) : shares T key a = line (fun _ => key) point (ev _ a) :=
  funext fun j => congrArg (key + ·) (ev_eq _ a (point j)).symm

end Graupel.Adaptive
