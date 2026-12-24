-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.MakeB1`.
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinMajority.Adaptive.Static.Proof.Programs.MakeNum
import MoulinMajority.Adaptive.Static.Proof.Programs.MakeVal0
open Moulin Moulin.Proof.Nonce
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Prog
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {v : Dealt}

def joinSets (stage : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  stage.flatMap fun s => ((List.range 128).filter fun x => 0 < x ∧ x &&& s.1 = x).product
    ((List.range 128).filter fun x => 0 < x ∧ x &&& s.2 = x)
def joinV (stage : List (ℕ × ℕ)) (mv : ℕ → Fp) (x : ℕ) : Fp :=
  ((joinSets stage).findIdx? fun s => s.1 ||| s.2 = x).elim (mv x)
    fun i => mv ((joinSets stage).getD i 0).1 * mv ((joinSets stage).getD i 0).2
theorem sem_join (stage : List (ℕ × ℕ)) (m : ℕ → Affine) {last : List (List Fp) → Prop → (ℕ → Affine) → Prop}
    (h : ∀ (m' : ℕ → Affine) (ys : List (List Fp)) (X : Prop), X → ys.length = 1 →
      (∀ x, read v (m' x) = joinV stage (fun s => read v (m s)) x) → last ys X m') :
    (monomials stage m).Sem v last := by
  unfold monomials
  refine Program.Sem.bind (sem_times fun p ys X hX hl hp h0 => ?_)
  refine h _ _ _ ⟨trivial, hX⟩ rfl fun x => ?_
  show read v (((joinSets stage).findIdx? fun s => s.1 ||| s.2 = x).elim (m x) p) = _
  unfold joinV
  cases e : ((joinSets stage).findIdx? fun s => s.1 ||| s.2 = x) with
  | none => rfl
  | some i =>
    have hi := (List.findIdx?_eq_some_iff_getElem.1 e).1
    exact hp i hi
def hotM (x : Num Affine) (s : ℕ) : Affine := if s = 0 then 1 else if s = 6 then x.pairs 19 else if s = 24 then x.pairs 20
  else if s = 96 then x.pairs 21 else x.bits (37 + s.log2)
def hotV (mv : ℕ → Fp) (j : ℕ) : Fp :=
  ∑ s ∈ range 128 with s &&& j = j, (-1 : Fp) ^ pop (s ^^^ j) 7 * joinV [(120, 7)] (joinV [(96, 24), (6, 1)] mv) s
theorem sem_hot (x : Num Affine) {last : List (List Fp) → Prop → (ℕ → Affine) → Prop}
    (h : ∀ (hh : ℕ → Affine) (ys : List (List Fp)) (X : Prop), X → ys.length = 2 →
      (∀ j, read v (hh j) = hotV (fun s => read v (hotM x s)) j) → last ys X hh) :
    x.oneHot.Sem v last := by
  unfold Num.oneHot
  refine Program.Sem.bind (Program.Sem.bind (sem_join _ _ fun m1 ys1 X1 hX1 hl1 hv1 =>
    sem_join _ _ fun m2 ys2 X2 hX2 hl2 hv2 => ?_))
  refine h _ _ _ ⟨trivial, hX2, hX1⟩ (by simp [hl1, hl2]) fun j => ?_
  show read v (∑ s ∈ range 128 with s &&& j = j, (-1 : Fp) ^ pop (s ^^^ j) 7 • m2 s) = _
  rw [read_sum]
  unfold hotV
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [read_smul, hv2, show (fun t => read v (m1 t)) = joinV [(96, 24), (6, 1)] fun s => read v (hotM x s) from funext hv1]
end MoulinMajority.Adaptive.Prog
