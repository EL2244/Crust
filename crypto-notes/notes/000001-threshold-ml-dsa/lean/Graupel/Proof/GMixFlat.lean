import Graupel.Proof.GMixLin
import Graupel.Proof.GMixSlots
noncomputable section
namespace Graupel.Proof.Plan
open Classical Finset Function Mldsa.LawG Mldsa.LawG.VG
open Graupel (Site)
open Graupel.Proof.Run (Place)
open Graupel.Rejection.Abstract (rho)
open Graupel.Proof.Gate (Hidden source)
set_option synthInstance.maxSize 2048

def Reach (k : ℕ) (s r : Spot) : Prop := (k ≤ 8 → s.1.val / 10 = r.1.val / 10) ∧ (k ≤ 7 → s.2.val / 128 = r.2.val / 128) ∧
  (r.2.val + 128 - s.2.val % 128) % 128 < 2 ^ k
theorem reach_step (k : Fin 9) (s r : Spot) :
    (Reach (k + 1) s r ↔ Reach k s r ∨ Reach k (partner k s) r) ∧ ¬(Reach k s r ∧ Reach k (partner k s) r) := by
  obtain ⟨q, a⟩ := s; obtain ⟨q', a'⟩ := r
  have := q.2; have := q'.2; have := a.2; have := a'.2
  fin_cases k <;> simp [Reach, partner, rotate, Fin.val_add] <;> omega
def Units (live : Prop) (r : Spot) (k : ℕ) (m : ArrayPair) : Prop :=
  ∀ s, m.1 s ^ 2 = (if live ∧ Reach k s r then 1 else 0) ∧ m.2 s ^ 2 = if live ∧ Reach k s r then 1 else 0
theorem square_join {x y : ℤ} {live P Q R : Prop} (h : (R ↔ P ∨ Q) ∧ ¬(P ∧ Q)) (a : x ^ 2 = if live ∧ P then 1 else 0)
    (b : y ^ 2 = if live ∧ Q then 1 else 0) :
    (x + y) ^ 2 = (if live ∧ R then 1 else 0) ∧ (x - y) ^ 2 = if live ∧ R then 1 else 0 := by
  by_cases live <;> by_cases P <;> by_cases Q <;> simp_all
theorem unit_fold {live : Prop} {r : Spot} (k : Fin 9) {m : ArrayPair} (h : Units live r k m) : Units live r (k + 1) (butterfly m k) :=
  fun s => square_join (reach_step k s r) (h s).1 (h (partner k s)).2
theorem square_cycle (c : Fin 10 → ℤ) (live : Prop) (h : ∀ z, c z ^ 2 = if live then 1 else 0) (s r : Spot) :
    (∑ z, c z * if shiftRow z s = r then 1 else 0) ^ 2 = if live ∧ Reach 0 s r then 1 else 0 := by
  obtain ⟨q, a⟩ := s; obtain ⟨q', a'⟩ := r
  have := q.2; have := q'.2; have := a.2; have := a'.2
  have e (z : Fin 10) : shiftRow z (q, a) = (q', a') ↔
      z = ⟨(q'.val + 10 - q.val % 10) % 10, by omega⟩ ∧ Reach 0 (q, a) (q', a') := by
    have := z.2
    simp [shiftRow, Reach, Fin.ext_iff]; omega
  by_cases R : Reach 0 (q, a) (q', a') <;> simp [e, R, h]
theorem golay_sq : ∀ z, golay0 z ^ 2 = 1 ∧ golay1 z ^ 2 = 1 := by decide
theorem unit_spread (x : Fin 4 × Spot) (w w' : Fin 4) (h : w ≠ w') :
    Units (w = x.1 ∨ w' = x.1) x.2 0 (golayStage (point x w, point x w')) := fun s => by
  have a := square_cycle (fun z => if w = x.1 then golay0 z else if w' = x.1 then golay1 z else 0) (w = x.1 ∨ w' = x.1)
    (fun z => by by_cases w = x.1 <;> by_cases w' = x.1 <;> simp_all [golay_sq]) s x.2
  have b := square_cycle (fun z => if w = x.1 then -golay1 (-z) else if w' = x.1 then golay0 (-z) else 0) (w = x.1 ∨ w' = x.1)
    (fun z => by by_cases w = x.1 <;> by_cases w' = x.1 <;> simp_all [golay_sq]) s x.2
  refine ⟨Eq.trans (congrArg (· ^ 2) ?_) a, Eq.trans (congrArg (· ^ 2) ?_) b⟩ <;>
  · simp only [golayStage]
    refine sum_congr rfl fun z _ => ?_
    clear a b
    simp only [point, Prod.ext_iff (y := x)]
    by_cases w = x.1 <;> by_cases w' = x.1 <;> by_cases shiftRow z s = x.2 <;> simp_all
theorem unit_half (x : Fin 4 × Spot) (w w' : Fin 4) (h : w ≠ w') :
    Units (w = x.1 ∨ w' = x.1) x.2 9 (half (point x w, point x w')) :=
  unit_fold 8 (unit_fold 7 (unit_fold 6 (unit_fold 5 (unit_fold 4 (unit_fold 3 (unit_fold 2 (unit_fold 1
    (unit_fold 0 (unit_spread x w w' h)))))))))
theorem reach_all (s r : Spot) : Reach 9 s r := by simp [Reach]; omega
theorem mixed_sq (x : Fin 4 × Spot) (w : Fin 4) (s : Spot) : mix (point x) w s ^ 2 = 1 := by
  have a := unit_half x 0 1 (by decide) s
  have b := unit_half x 2 3 (by decide) s
  have h : (True ↔ (0 = x.1 ∨ 1 = x.1) ∨ (2 = x.1 ∨ 3 = x.1)) ∧ ¬((0 = x.1 ∨ 1 = x.1) ∧ (2 = x.1 ∨ 3 = x.1)) := by
    generalize x.1 = v; revert v; decide
  simp only [reach_all, and_true] at a b
  have c := square_join (live := True) h (by simpa using a.1) (by simpa using b.1)
  have d := square_join (live := True) h (by simpa using a.2) (by simpa using b.2)
  simp only [and_self, if_true] at c d
  rw [mixed_eq]
  fin_cases w
  exacts [c.1, d.1, c.2, d.2]

theorem mixes : Mixes := by
  have root : √20480 * √20480 = (20480 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have entry (i j : Co) : mixer i j = (mix (point (co j)) (co i).1 (co i).2 : ℝ) / √20480 := rfl
  refine ⟨Matrix.ext fun j j' => ?_, fun i j => ?_⟩
  · have e := inner_mixed (point (co j)) (point (co j'))
    have p : ∑ x : Fin 4 × Spot, point (co j) x.1 x.2 * point (co j') x.1 x.2 = if j = j' then 1 else 0 := by
      simp only [point, Prod.mk.eta, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true, co.apply_eq_iff_eq]
    rw [p, ← co.sum_comp] at e
    simp only [Matrix.mul_apply, Matrix.transpose_apply, entry, div_mul_div_comm, root, ← sum_div, Matrix.one_apply]
    rw [div_eq_iff (by norm_num), mul_comm]
    exact_mod_cast e
  · rw [entry, div_pow, card_co, sq (√_), root]
    congr 1
    exact_mod_cast mixed_sq _ _ _
end Graupel.Proof.Plan
