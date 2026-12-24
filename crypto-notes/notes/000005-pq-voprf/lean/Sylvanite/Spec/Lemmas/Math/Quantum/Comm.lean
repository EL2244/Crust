import Sylvanite.Spec.Lemmas.Math.Quantum.Hybrid
import Sylvanite.Spec.Lemmas.Math.Quantum.Den
import Sylvanite.Spec.Lemmas.Math.Quantum.Block
import Sylvanite.Spec.Lemmas.Math.Quantum.Dephase
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.Dephase
/-! Signs that depend little on each register nearly commute with the compressed oracle. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Quantum
open Function
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q}

/-- Signs that depend on the database. -/
noncomputable abbrev sign (s : Db R M → Bool) : Lin (Bas R M) := flip fun b => s b.2

/-- An entry in the register of `x` changes the sign with probability at most `e`. -/
def Calm (s : Db R M → Bool) (x : M.D) (e : ℝ≥0∞) : Prop :=
  ∀ db, Pr (unif R x.1) (fun u => s (update db x (some u)) ≠ s (update db x none)) ≤ e

/-- The sign as a number. -/
def pm (b : Bool) : ℂ := if b then -1 else 1

theorem sign_apply (s : Db R M → Bool) (ψ : Vec (Bas R M)) (b) : sign s ψ b = pm (s b.2) * ψ b := by
  cases h : s b.2 <;> simp [flip, pm, h]

theorem nsq_sign (s : Db R M → Bool) (ψ : Vec (Bas R M)) : nsq (sign s ψ) = nsq ψ :=
  Finset.sum_congr rfl fun b _ => by cases h : s b.2 <;> simp [flip, h]

theorem sign_sign (s s' : Db R M → Bool) (ψ : Vec (Bas R M)) :
    sign s' (sign s ψ) = sign (fun db => xor (s db) (s' db)) ψ := by
  funext b; cases h : s b.2 <;> cases h' : s' b.2 <;> simp [flip, h, h']

theorem sign_false (ψ : Vec (Bas R M)) : sign (fun _ => false) ψ = ψ := by
  funext b; simp [flip]

theorem enorm_dot_sq {ι : Type} [Fintype ι] (a b : ι → ℂ) :
    ‖∑ i, a i * b i‖ₑ ^ 2 ≤ nsq a * nsq b := by
  have h : ‖∑ i, a i * b i‖₊ ^ 2 ≤ (∑ i, ‖a i‖₊ ^ 2) * ∑ i, ‖b i‖₊ ^ 2 := by
    refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    gcongr
    exact (nnnorm_sum_le _ _).trans (by simp)
  simp only [nsq, enorm_eq_nnnorm]
  exact_mod_cast h

theorem nsq_vec (q : Q) : nsq (vec (R := R) q) = 2 := by
  have : (Fintype.card (R q) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [nsq, Fintype.sum_option]
  simp only [enorm_vec_some, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [ENNReal.mul_inv_cancel this (by simp)]
  simp [vec]; norm_num

theorem nsq_vec_pm {q : Q} (m : Option (R q) → Bool) {e}
    (h : Pr (unif R q) (fun u => m (some u) ≠ m none) ≤ e) :
    nsq (fun o => vec q o * (pm (m o) - pm (m none))) ≤ 4 * e := by
  classical
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h 4)
  rw [nsq, Fintype.sum_option, Pr, PMF.toOuterMeasure_apply_fintype, Finset.mul_sum]
  simp only [sub_self, mul_zero, enorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [enorm_mul, mul_pow, enorm_vec_some, mul_comm, Set.indicator_apply]
  have h4 : ‖(2 : ℂ)‖ₑ ^ 2 = 4 := by
    rw [← ofReal_norm, ← ofReal_pow (norm_nonneg _)]; norm_num
  have h1 : (-1 - 1 : ℂ) = -2 := by norm_num
  have h2 : (1 + 1 : ℂ) = 2 := by norm_num
  simp only [Set.mem_ofPred_eq]
  split_ifs with hh <;> revert hh <;> cases m (some u) <;> cases m none <;> simp [pm, h1, h2, h4]

/-- The commutator on one register. -/
theorem comm_one {q : Q} (m : Option (R q) → Bool) {e}
    (h : Pr (unif R q) (fun u => m (some u) ≠ m none) ≤ e) (a : Option (R q) → ℂ) :
    nsq (fun o => pm (m o) * (a o - vec q o * ∑ o', vec q o' * a o') -
      (pm (m o) * a o - vec q o * ∑ o', vec q o' * (pm (m o') * a o'))) ≤ 32 * e * nsq a := by
  set u : Option (R q) → ℂ := fun o => vec q o * (pm (m o) - pm (m none)) with hu
  have hn : nsq u ≤ 4 * e := nsq_vec_pm m h
  have key : (fun o => pm (m o) * (a o - vec q o * ∑ o', vec q o' * a o') -
      (pm (m o) * a o - vec q o * ∑ o', vec q o' * (pm (m o') * a o'))) =
      (∑ o', u o' * a o') • vec q + (-∑ o', vec q o' * a o') • u := by
    funext o
    have : ∑ o', u o' * a o' = ∑ o', vec q o' * (pm (m o') * a o') -
        pm (m none) * ∑ o', vec q o' * a o' := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by simp only [hu]; ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, this]
    simp only [hu]; ring
  have h₁ : nsq ((∑ o', u o' * a o') • vec (R := R) q) ≤ 8 * e * nsq a := by
    rw [nsq_smul, nsq_vec (R := R) q]
    calc _ ≤ 4 * e * nsq a * 2 :=
          mul_le_mul' ((enorm_dot_sq _ _).trans (mul_le_mul' hn le_rfl)) le_rfl
      _ = _ := by ring
  have h₂ : nsq ((-∑ o', vec q o' * a o') • u) ≤ 8 * e * nsq a := by
    rw [nsq_smul, enorm_neg]
    calc _ ≤ 2 * nsq a * (4 * e) := by
          rw [← nsq_vec (R := R) q]; exact mul_le_mul' (enorm_dot_sq _ _) hn
      _ = _ := by ring
  rw [key]
  refine (le_sq_of_rt_le ((rt_nsq_add _ _).trans (add_le_add (rt_mono h₁) (rt_mono h₂)))).trans_eq ?_
  rw [← two_mul, mul_pow, rt_sq]; ring

theorem comm_swap_at (t : M.W → Option M.D) {s : Db R M → Bool} {e}
    (h : ∀ w x, t w = some x → Calm s x e) (ψ : Vec (Bas R M)) :
    nsq (fun b => (t b.1).elim 0 fun x => sign s (swap x ψ) b - swap x (sign s ψ) b)
      ≤ 32 * e * nsq ψ := by
  classical
  have split : ∀ F : Bas R M → ℝ≥0∞, ∑ b, F b = ∑ w, ∑ b : Bas R M, if b.1 = w then F b else 0 :=
    fun F => by rw [Finset.sum_comm]; simp
  rw [nsq, nsq, split, split fun b => ‖ψ b‖ₑ ^ 2, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  cases hw : t w with
  | none =>
    refine (Finset.sum_eq_zero fun b _ => ?_).trans_le zero_le
    split_ifs with hb
    · simp [hb, hw]
    · rfl
  | some x =>
    rw [sum_fibre x, sum_fibre x fun b => if b.1 = w then _ else 0, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : b.1 = w
    · split_ifs
      · have := comm_one (fun o => s (update b.2 x o)) (h w x hw b.2) fun o => ψ (put b x o)
        simp only [hb, hw, Option.elim, sign_apply, swap_put]
        exact this
      · simp
    · simp [hb]

theorem comm_swap {s : Db R M → Bool} {x e} (h : Calm s x e) (ψ : Vec (Bas R M)) :
    nsq (sign s (swap x ψ) - swap x (sign s ψ)) ≤ 32 * e * nsq ψ :=
  comm_swap_at (fun _ => some x) (fun _ _ e => by cases e; exact h) ψ

variable {L : Log Q R} {q : Query R M}

theorem comm_swapAt {s : Db R M → Bool} {e} (h : ∀ w x, target L q w = some x → Calm s x e)
    (ψ : Vec (Bas R M)) :
    nsq (sign s (swapAt L q ψ) - swapAt L q (sign s ψ)) ≤ 32 * e * nsq ψ := by
  refine le_trans (le_of_eq ?_) (comm_swap_at _ h ψ)
  congr 1; funext b
  cases ht : target L q b.1 with
  | none => simp [sign_apply, swapAt_of_none ht]
  | some x => simp [sign_apply, swapAt_of_some ht]

theorem sign_ctrl (s : Db R M → Bool) (ψ : Vec (Bas R M)) :
    sign s (ctrl L q ψ) = ctrl L q (sign s ψ) := by
  funext b; simp only [sign_apply, ctrl, LinearMap.funLeft_apply]

theorem sign_onW (s : Db R M → Bool) (K) (ψ : Vec (Bas R M)) :
    sign s (onW K ψ) = onW K (sign s ψ) := by
  funext b
  simp only [sign_apply, onW, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, mul_left_comm]

theorem sign_proj (s : Db R M → Bool) (p) (ψ : Vec (Bas R M)) :
    sign s (proj p ψ) = proj p (sign s ψ) := by
  classical
  funext b; by_cases h : p b <;> simp [sign_apply, proj_apply, h]

theorem sign_take (s : Db R M → Bool) (x r) (ψ : Vec (Bas R M)) :
    sign (fun db => s (update db x (some r))) (take x r ψ) = take x r (sign s ψ) := by
  funext b; cases h : b.2 x <;> simp [sign_apply, take_apply, h]

theorem rt_32 (e n : ℝ≥0∞) : rt (32 * e * n) = 4 * rt (2 * e) * rt n := by
  rw [show 32 * e * n = 4 ^ 2 * (2 * e) * n by ring, rt_mul, rt_mul, rt_of_sq]

/-- The commutator with a query, for signs only. DFMS (2021/280, Theorem 3.1) treat a unitary that writes the
outcome; here a dropped measurement is a random sign (`dephase`). -/
theorem comm_cquery {s : Db R M → Bool} {e} (h : ∀ w x, target L q w = some x → Calm s x e)
    (ψ : Vec (Bas R M)) :
    rt (nsq (sign s (cquery L q ψ) - cquery L q (sign s ψ))) ≤ 8 * rt (2 * e) * rt (nsq ψ) := by
  have : sign s (cquery L q ψ) - cquery L q (sign s ψ) =
      (sign s (swapAt L q (ctrl L q (swapAt L q ψ))) - swapAt L q (sign s (ctrl L q (swapAt L q ψ))))
      + swapAt L q (ctrl L q (sign s (swapAt L q ψ) - swapAt L q (sign s ψ))) := by
    simp only [cquery_eq, map_sub, sign_ctrl]; abel
  rw [this]
  refine (rt_nsq_add _ _).trans ?_
  rw [nsq_swapAt, nsq_ctrl]
  refine (add_le_add (rt_mono (comm_swapAt h _)) (rt_mono (comm_swapAt h _))).trans_eq ?_
  rw [nsq_ctrl, nsq_swapAt, rt_32]; ring

theorem sum_nsq_take (x : M.D) (ψ : Vec (Bas R M)) : ∑ r, nsq (take x r ψ) ≤ nsq ψ := by
  simp only [← wsq_one]
  exact le_self_add.trans_eq (wsq_take x (fun _ _ => rfl) ψ)

theorem comm_read {s : Db R M → Bool} {x e} (h : Calm s x e) (ψ : Vec (Bas R M)) :
    rt (∑ r, nsq (sign (fun db => s (update db x (some r))) (take x r (swap x ψ)) -
      take x r (swap x (sign s ψ)))) ≤ 4 * rt (2 * e) * rt (nsq ψ) := by
  simp only [sign_take, ← map_sub]
  exact (rt_mono ((sum_nsq_take x _).trans (comm_swap h ψ))).trans_eq (rt_32 _ _)

end Sylvanite.Quantum
