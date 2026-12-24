import Sylvanite.Proof.Math.Uc.NoShort
import Sylvanite.Proof.Math.Privacy.Ideal
/-! Any public key, honest or not, has one PRF key when its matrix A has no short relation. -/
open Matrix ENNReal
namespace Sylvanite
open _root_.Sylvanite.Neg

theorem Neg.nsq_sub_le {N : ℕ} [NeZero N] (a b : Neg ℤ N) : nsq (a - b) ≤ 2 * nsq a + 2 * nsq b := by
  simp only [nsq, Finset.mul_sum, ← Finset.sum_add_distrib, map_sub, Pi.sub_apply]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (coeff a i + coeff b i)]

namespace Params
variable {P : Params}

theorem col_le {ι : Type} [Fintype ι] (M M' : Matrix ι P.Col P.Rz) (c : P.Col) :
    nsqV (fun a => M a c - M' a c) ≤ 2 * ∑ a, ∑ j, nsq (M a j) + 2 * ∑ a, ∑ j, nsq (M' a j) := by
  rw [nsqV, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => (nsq_sub_le _ _).trans (by
    have := nsq_le_nsqV (M a) c
    have := nsq_le_nsqV (M' a) c
    simp only [nsqV] at *
    linarith)

theorem key_eq_of_noShort [Nonempty (Fin P.m)] {K : P.FullKey} {F0 F1 F2 : ℕ} {σ₁ σv : ℝ}
    (hA : NoShort (4 * F0) K.A) (hq : (nsq P.t + 1) * (4 * F1 + 4 * F2) < (P.q : ℤ) ^ 2)
    {w w' : P.PkWit} (h : w.Encrypts K) (h' : w'.Encrypts K)
    (g : Privacy.K1s F0 F1 F2 σ₁ σv w) (g' : Privacy.K1s F0 F1 F2 σ₁ σv w') : w.key = w'.key := by
  funext b
  obtain ⟨i⟩ := ‹Nonempty (Fin P.m)›
  have a0 : ∑ i, ∑ c, nsq (w.Pr i c) + ∑ i, ∑ c, nsq (w.Pu i c) ≤ F0 := by exact_mod_cast g.1
  have a0' : ∑ i, ∑ c, nsq (w'.Pr i c) + ∑ i, ∑ c, nsq (w'.Pu i c) ≤ F0 := by exact_mod_cast g'.1
  have a1 : ∑ i, ∑ c, nsq (w.Pv i c) ≤ F1 := by exact_mod_cast g.2.1
  have a1' : ∑ i, ∑ c, nsq (w'.Pv i c) ≤ F1 := by exact_mod_cast g'.2.1
  have a2 : ∑ b, nsq (w.kt b) ≤ F2 := by exact_mod_cast g.2.2.1
  have a2' : ∑ b, nsq (w'.kt b) ≤ F2 := by exact_mod_cast g'.2.2.1
  have hr := (hA (fun a => w.Pr a (b, i) - w'.Pr a (b, i)) (fun a => w.Pu a (b, i) - w'.Pu a (b, i))
    (by have := col_le w.Pr w'.Pr (b, i); have := col_le w.Pu w'.Pu (b, i); linarith) (by
      funext j
      have := congrFun (congrFun (h.1.symm.trans h'.1) j) (b, i)
      simp only [Matrix.add_apply, mul_apply, map_apply, transpose_apply] at this
      simp only [Pi.add_apply, mulVec, dotProduct, transpose_apply, Function.comp, map_sub,
        mul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
      linear_combination this)).1
  have hr' : ∀ a, w.Pr a (b, i) = w'.Pr a (b, i) := fun a => sub_eq_zero.1 (congrFun hr a)
  have hd : ∀ v : P.PkWit, v.diag i (b, i) = P.incl (v.kt b) := fun v => by simp [PkWit.diag]
  have hv := congrFun (congrFun (h.2.symm.trans h'.2) i) (b, i)
  simp only [Matrix.add_apply, mul_apply, map_apply, transpose_apply, Matrix.smul_apply, hr', hd,
    smul_eq_mul] at hv
  have h0 : P.tz * (w.Pv i (b, i) - w'.Pv i (b, i)) + 1 * P.incl (w.kt b - w'.kt b) = 0 := by
    refine Neg.eq_zero_of_cast (q := P.q) ?_ fun k => ?_
    · have e : Neg.cast (ZMod P.q) P.tz = P.tq := rfl
      simp only [map_add, map_mul, map_sub, map_one, e]
      linear_combination P.tq * hv - (P.red (P.incl (w.kt b)) - P.red (P.incl (w'.kt b))) *
        P.tq_mul_tinv
    · have cs := coeff_sum_mul_sq_le ![P.tz, 1]
        ![w.Pv i (b, i) - w'.Pv i (b, i), P.incl (w.kt b - w'.kt b)] k
      simp only [nsqV, Fin.sum_univ_two, cons_val_zero, cons_val_one, nsq_one, P.nsq_tz,
        P.nsq_incl] at cs
      have b1 := (nsq_le_nsqV (fun a => w.Pv a (b, i) - w'.Pv a (b, i)) i).trans
        (col_le w.Pv w'.Pv (b, i))
      have b2 := nsq_sub_le (w.kt b) (w'.kt b)
      have b3 : nsq (w.kt b) ≤ ∑ b, nsq (w.kt b) := nsq_le_nsqV w.kt b
      have b4 : nsq (w'.kt b) ≤ ∑ b, nsq (w'.kt b) := nsq_le_nsqV w'.kt b
      refine lt_of_le_of_lt (cs.trans (mul_le_mul_of_nonneg_left (by linarith) ?_)) hq
      have := nsq_nonneg P.t
      linarith
  have hs : 0 < P.s := Neg.s_pos P.hN
  have one : piSlot (P := P) ⟨0, hs⟩ (ofSlots P.hN fun _ => 1) = 1 := by
    simp [piSlot, slot_ofSlots]
  have h2 := congrArg (fun x => piSlot ⟨0, hs⟩ (x * ofSlots P.hN fun _ => 1)) h0
  simp only [one_mul, add_mul, mul_assoc, map_add, piSlot_tz_mul, piSlot_incl_mul, one, zero_add,
    mul_one, zero_mul, map_zero] at h2
  exact sub_eq_zero.1 (by rw [← h2, map_sub]; rfl)

end Params

namespace Suite
variable {S : Suite}

/-- Matrices in Nice make the key unique, and a fresh expansion is outside Nice with probability
at most ε. -/
structure KeyBound (S : Suite) (Good : S.P.PkWit → Prop) (Nice : S.P.MatA → Prop) (ε : ℝ≥0∞) :
    Prop where
  unique : ∀ (K : S.P.FullKey) w w', Nice K.A → w.Encrypts K → Good w → w'.Encrypts K → Good w' →
    w.key = w'.key
  rare : Pr (PMF.uniformOfFintype S.H.RA) (fun r => ∃ A, S.H.toA r = some A ∧ ¬ Nice A) ≤ ε

theorem KeyBound.keyOf {Good Nice ε} (h : S.KeyBound Good Nice ε) {K : S.P.FullKey} {w}
    (hK : Nice K.A) (e : w.Encrypts K) (g : Good w) : S.keyOf Good K = w.key := by
  have ex : ∃ w : S.P.PkWit, w.Encrypts K ∧ Good w := ⟨w, e, g⟩
  rw [Suite.keyOf, dif_pos ex]
  exact h.unique K _ _ hK ex.choose_spec.1 ex.choose_spec.2 e g

theorem ExpandsUniformly.pr_le {c} (h : S.ExpandsUniformly c) (E : S.P.MatA → Prop) :
    Pr (PMF.uniformOfFintype S.H.RA) (fun r => ∃ A, S.H.toA r = some A ∧ E A) ≤
      Pr (PMF.uniformOfFintype S.P.MatA) E := by
  classical
  simp only [pr_eq_ex, Ex]
  calc _ ≤ ∑' r, ∑' A, PMF.uniformOfFintype S.P.MatA A * (if E A then 1 else 0) * c A r := by
        refine ENNReal.tsum_le_tsum fun r => ?_
        split_ifs with hr
        · obtain ⟨A, hA, hE⟩ := hr
          refine le_trans ?_ (ENNReal.le_tsum A)
          rw [if_pos hE, mul_one, mul_one]; exact h r A hA
        · simp
    _ = _ := by
        rw [ENNReal.tsum_comm]
        simp only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

end Suite
end Sylvanite
