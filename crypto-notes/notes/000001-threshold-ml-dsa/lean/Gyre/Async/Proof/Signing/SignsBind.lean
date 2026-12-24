import Gyre.Async.Proof.Runs.RunTrue
import Gyre.Async.Proof.Signing.SignsOk
open Common
noncomputable section
namespace Gyre.Async.Base.Wit
open Gyre.Async.Arith Gyre.Async.JoinRun Classical

theorem bits_inj : ∀ (n : ℕ) (a b : Fin n → ℕ), (∀ j, a j ≤ 1) → (∀ j, b j ≤ 1) →
    ∑ j, 2 ^ j.val * a j = ∑ j, 2 ^ j.val * b j → a = b
  | 0, _, _, _, _, _ => Subsingleton.elim _ _
  | n + 1, a, b, ha, hb, h => by
    simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ, mul_right_comm _ 2,
      ← Finset.sum_mul] at h
    have h0 := ha 0; have h1 := hb 0
    have ih := bits_inj n (fun j => a j.succ) (fun j => b j.succ) (fun j => ha _) (fun j => hb _) (by omega)
    funext j
    refine Fin.cases (by omega) (fun j => congrFun ih j) j

theorem ringMul_const {S : Type} [AddCommGroup S] [Module Fq S] (a : Fin 256 → Fq) (x : Fq)
    (ha : ∀ e, a e = if e = 0 then x else 0) (v : Vec 14 S) (j : Fin 14) (k : Fin 256) :
    Arith.ringMul a v j k = x • v (finProdFinEquiv (j, k)) := by
  unfold Arith.ringMul
  rw [Finset.sum_eq_single k (fun e _ he => ?_) (by simp)]
  · simp [ha]
  · have : k - e ≠ 0 := fun h => he (sub_eq_zero.1 h).symm
    simp [ha, this]

end Gyre.Async.Base.Wit
