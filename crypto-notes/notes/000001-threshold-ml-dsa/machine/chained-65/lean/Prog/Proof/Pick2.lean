import Prog.Proof.Pick1
/-! Pick on tables: sums of the score, and the least score with its first index. -/
namespace Threshold.Code
open Threshold.Lang Threshold.Pf Threshold.Spec
open E2E (Y bytesOf Rho Mat Wv ofFin tab rhoBytes polysQ polyQ wOfA upd)
open Vecs (T48 cut48)
open Sig.Assemble (Rq coef toq ofInts matVec)
theorem sumTo_sumN (n : Nat) (f : Nat → Nat) : Sig.sumTo n (fun j => (f j : Int)) = (Num.sumN n f : Nat) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Sig.sumTo_succ, ih, sumN_succ]; omega
theorem sumN_add3 (n : Nat) (f g h : Nat → Nat) :
    Num.sumN n (fun j => f j + g j + h j) = Num.sumN n f + Num.sumN n g + Num.sumN n h := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN_succ, ih]; omega

section
/-- After m offsets: the least score and its first index. -/
def Best (S : Nat → Nat) (m best k : Nat) : Prop :=
  (m = 0 ∧ best = 4294967296 ∧ k = 0) ∨ (k < m ∧ best = S k ∧ ∀ i, i < m → S k < S i ∨ (S k = S i ∧ k ≤ i))
theorem Best.step {S : Nat → Nat} {m best k s : Nat} (h : Best S m best k) (hs : s = S m) (hl : s < 4294967296) :
    Best S (m + 1) (if s < best then s else best) (if s < best then m else k) := by
  right
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨h1, h2, h3⟩
  · rw [if_pos hl, if_pos hl]
    exact ⟨by omega, hs, fun i hi => by rw [show i = 0 by omega]; omega⟩
  · split
    · refine ⟨by omega, hs, fun i hi => ?_⟩
      by_cases c : i = m
      · subst c; omega
      · have := h3 i (by omega); omega
    · refine ⟨by omega, h2, fun i hi => ?_⟩
      by_cases c : i = m
      · subst c; omega
      · exact h3 i (by omega)
end
end Threshold.Code
