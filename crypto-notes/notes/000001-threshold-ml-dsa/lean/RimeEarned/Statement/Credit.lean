import Mathlib
/-! # The credit, and the counting lemma

A *caller* is a pair of a process of the party and an account, and its name is a string of any type U. Any number of processes may run at a time, and a restart is
a process with a new name. -/
noncomputable section
namespace RimeEarned
open Classical Finset Function Relation

/-- The price D of a response, the ceiling C of a credit, and the most responses of one state. The form with earned responses has cap = 4. The form with no
credit has D = 0, cap = r and one caller. -/
structure Price where (D C cap : ℕ)
/-- Q bounds the responses after at most Qa attempts in sessions of K, if a credit was copied at most cp times. The first case is Theorem 1 at cp = 0, with
Q = ⌊Qa/D⌋, and the remark on a copied credit at cp > 0. The second case is the remark on the form with no credit. -/
def Price.Covers (pr : Price) (K Qa cp Q : ℕ) : Prop := (1 ≤ pr.D ∧ (Qa + cp * pr.C) / pr.D ≤ Q) ∨ pr.cap * (Qa / K) ≤ Q

/-! ## Credits alone -/
namespace Credit
variable {Key U : Type}
/-- A credit for each key and caller, and for each key the attempts that passed Open, the responses and the copies. -/
structure World (Key U : Type) where (credit : Key × U → ℕ) (att res copies : Key → ℕ)
/-- Each step is one act. A process may end, and then a credit is lost. A copy sets a credit to any value up to C. -/
inductive Step (K : ℕ) (pr : Price) : World Key U → World Key U → Prop
  | «open» (w k u) : Step K pr w { w with
      credit := update w.credit (k, u) (min pr.C (w.credit (k, u) + K)), att := update w.att k (w.att k + K) }
  | respond (w k u n) : n * pr.D ≤ w.credit (k, u) → Step K pr w { w with
      credit := update w.credit (k, u) (w.credit (k, u) - n * pr.D), res := update w.res k (w.res k + n) }
  | lose (w k u) : Step K pr w { w with credit := update w.credit (k, u) 0 }
  | copy (w k u v) : v ≤ pr.C → Step K pr w { w with credit := update w.credit (k, u) v, copies := update w.copies k (w.copies k + 1) }
end Credit
/-- **The counting lemma,** over all keys, processes and accounts, in any order of steps. -/
def Counting : Prop := ∀ (Key U : Type) (K : ℕ) (pr : Price) (w : Credit.World Key U), ReflTransGen (Credit.Step K pr) ⟨0, 0, 0, 0⟩ w → ∀ k,
  pr.D * w.res k ≤ w.att k + w.copies k * pr.C ∧ ∀ Qa, 1 ≤ pr.D → w.copies k = 0 → w.att k ≤ Qa → w.res k ≤ Qa / pr.D

/-! ## What a party keeps beside its states -/
/-- The caller of the Commit of each state, the attempts of each state that were answered and erased, the credits, and the game's count of copies. -/
structure Purse (K : ℕ) (U : Type) where (owner : List U) (sent : ℕ → Finset (Fin K)) (credit : U → ℕ) (copies : ℕ)
namespace Purse
variable {K : ℕ} {U : Type} (p : Purse K U) (pr : Price)
def empty : Purse K U := ⟨[], fun _ => ∅, 0, 0⟩
/-- (E0): the state h lies in the process of u, under the account of u. -/
def Owns (h : ℕ) (u : U) : Prop := p.owner[h]? = some u
/-- (E1) fails. -/
def Short (u : U) (js : List (Fin K)) : Prop := p.credit u < js.length * pr.D
/-- The list is not empty and rises, and the part of (C8′) that reads no flag holds. -/
def Room (h : ℕ) (js : List (Fin K)) : Prop := js ≠ [] ∧ js.Pairwise (· < ·) ∧ #(p.sent h) + js.length ≤ pr.cap ∧ ∀ j ∈ js, j ∉ p.sent h
/-- The changes at Commit, at Open, at Respond and at a copy. -/
def born (u : U) : Purse K U := { p with owner := p.owner ++ [u] }
def earn (u : U) : Purse K U := { p with credit := update p.credit u (min pr.C (p.credit u + K)) }
def pay (h : ℕ) (u : U) (js : List (Fin K)) : Purse K U :=
  { p with sent := update p.sent h (p.sent h ∪ js.toFinset), credit := update p.credit u (p.credit u - js.length * pr.D) }
def copy (u : U) (v : ℕ) : Purse K U := { p with credit := update p.credit u (min v pr.C), copies := p.copies + 1 }
end Purse
/-- The reply to Respond. -/
inductive Answer (α : Type) | wait | refused | sent (z : List α)
/-- What the reductions keep: the purse, and the flags that Sign showed for each state. -/
abbrev Seen (K : ℕ) (U : Type) := Purse K U × (ℕ → Fin K → Bool)
end RimeEarned
