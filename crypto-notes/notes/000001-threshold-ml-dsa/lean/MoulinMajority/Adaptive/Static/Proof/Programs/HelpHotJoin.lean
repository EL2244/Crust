-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.HelpHotJoin`.
import MoulinMajority.Adaptive.Static.Proof.Programs.MakeB1
open Moulin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Prog
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)

def bset (s : ℕ) : Finset (Fin 7) := univ.filter fun i => s.testBit i
def prodB (b : Fin 7 → Fp) (s : ℕ) : Fp := ∏ i ∈ bset s, b i
theorem prodB_or (b : Fin 7 → Fp) {s t : ℕ} (h : s &&& t = 0) : prodB b (s ||| t) = prodB b s * prodB b t := by
  have e : bset (s ||| t) = bset s ∪ bset t := by ext i; simp [bset]
  have d : Disjoint (bset s) (bset t) := by
    rw [Finset.disjoint_left]; intro i hs ht
    simp only [bset, mem_filter, mem_univ, true_and] at hs ht
    have := congrArg (fun n => n.testBit i) h
    simp [hs, ht] at this
  rw [prodB, e, prod_union d]; rfl
theorem joinV_holds (b : Fin 7 → Fp) (stage : List (ℕ × ℕ)) (mv : ℕ → Fp) (Q : ℕ → Prop)
    (hS : ∀ p ∈ joinSets stage, p.1 &&& p.2 = 0 ∧ Q p.1 ∧ Q p.2) (hm : ∀ s, Q s → mv s = prodB b s) :
    ∀ s, (Q s ∨ ∃ p ∈ joinSets stage, p.1 ||| p.2 = s) → joinV stage mv s = prodB b s := by
  intro s hs
  unfold joinV
  cases e : (joinSets stage).findIdx? fun p => p.1 ||| p.2 = s with
  | none =>
    rcases hs with hs | ⟨p, hp, hps⟩
    · exact hm s hs
    · rw [List.findIdx?_eq_none_iff] at e
      exact absurd (by simpa using hps) (by simpa using e p hp)
  | some i =>
    obtain ⟨hi, hsi, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
    have hmem := List.getElem_mem hi
    simp only [decide_eq_true_eq] at hsi
    simp only [Option.elim, List.getD_eq_getElem _ _ hi]
    obtain ⟨h0, q1, q2⟩ := hS _ hmem
    rw [hm _ q1, hm _ q2, ← prodB_or b h0, hsi]
def Q0 (s : ℕ) : Prop := s ∈ [0, 1, 2, 4, 8, 16, 32, 64, 6, 24, 96]
def Q1 (s : ℕ) : Prop := Q0 s ∨ ∃ p ∈ joinSets [(96, 24), (6, 1)], p.1 ||| p.2 = s
instance : DecidablePred Q0 := fun s => by unfold Q0; infer_instance
instance : DecidablePred Q1 := fun s => by unfold Q1; infer_instance
set_option maxRecDepth 200000 in
theorem stage1 : ∀ p ∈ joinSets [(96, 24), (6, 1)], p.1 &&& p.2 = 0 ∧ Q0 p.1 ∧ Q0 p.2 := by decide
set_option maxRecDepth 200000 in
theorem stage2 : ∀ p ∈ joinSets [(120, 7)], p.1 &&& p.2 = 0 ∧ Q1 p.1 ∧ Q1 p.2 := by decide
set_option maxRecDepth 200000 in
theorem covers : ∀ s < 128, Q1 s ∨ ∃ p ∈ joinSets [(120, 7)], p.1 ||| p.2 = s := by decide
end MoulinMajority.Adaptive.Prog
