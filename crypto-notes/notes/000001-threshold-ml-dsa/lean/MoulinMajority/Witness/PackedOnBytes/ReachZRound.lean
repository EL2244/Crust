import MoulinMajority.Witness.PackedOnBytes.ReachZPlan
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.R5
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Approvals (pubs)

theorem all_rounds {X : ℕ → Finset Sit → Prop} {N : ℕ} (step : ∀ n < N, ∀ D, ∀ j ∉ D, X n D → X n (insert j D))
    (next : ∀ n < N, X n univ → X (n + 1) ∅) (first : X 0 ∅) : ∀ n ≤ N, X n ∅ := by
  intro n
  induction n with
  | zero => exact fun _ => first
  | succ n ih =>
    refine fun u => next n u ?_
    have (D : Finset Sit) : X n D := D.induction_on (ih (by omega)) fun j D m => step n u D j m
    exact this _
def lvl (n : ℕ) (D : Finset Sit) (j : Sit) : ℕ := if j ∈ D then n + 1 else n
theorem lvl_self {n D} (j : Sit) : lvl n (insert j D) j = n + 1 := if_pos (mem_insert_self ..)
theorem lvl_out {n D} {j : Sit} (u : j ∉ D) : lvl n D j = n := if_neg u
theorem lvl_other {n D} {i j : Sit} (u : i ≠ j) : lvl n (insert j D) i = lvl n D i := by simp [lvl, u]
theorem lvl_next (n) (j : Sit) : lvl (n + 1) ∅ j = lvl n univ j := by simp [lvl]
structure Lap where
  (t : Task Tri) (B : ℕ → Sit → Message Tri) (ν : Sit → Bytes) (ct : Sit → Sit → Bytes) (parts : List Bytes) (f c : Sit → ℕ) (N : ℕ)
  (quiet : Prop) (key : KeyInfo) (st : ℕ → Prop) (P : ℕ → Finset Sit → (Sit → ℕ ⊕ ℕ) → GameState Tri → Prop)
variable {σ : Type} {o : Oracles} {h : Bytes → Dig} (L : Low σ o h) (R : Lap)
def Lap.common (n : ℕ) : Bytes := commonOf R.t (at' R.t n) (R.B n) R.ν
def Lap.move (n : ℕ) (j : Sit) : ByteMove Tri := .reply (R.c j) (R.common n) (privateOf R.t (at' R.t n) (R.B n) R.ct j)
variable (h) in
def Lap.got (n : ℕ) : Broadcast Tri := heard R.t (at' R.t n) (R.B n) R.ν (ridOf R.ν h R.parts) (if n = 0 then some R.f else none)
def Lap.own (n : ℕ) (j : Sit) : Private Tri := ⟨fun _ => none, handOf R.t (at' R.t n) (R.B n) j, ∅⟩
def Lap.After (n : ℕ) (D : Finset Sit) (j : Sit) (A : Sit → ℕ ⊕ ℕ) (z : GameState Tri) (y : Response Tri) (z' : GameState Tri) : Prop :=
  y = (if n + 1 = R.N ∧ R.quiet then .quiet else .sent (R.B (n + 1) j)) ∧
  R.P n (insert j D) (update A j (if z.2.runs.length < z'.2.runs.length then .inr z.2.runs.length else A j)) z' ∧
  if R.st n then z.2.stored.length < z'.2.stored.length ∧ (pubs z').take 1 = [(j, R.key)] else z'.2.stored.length = z.2.stored.length
def Lap.Holds (j : Sit) (n : ℕ) (a : ℕ ⊕ ℕ) (l : Link Tri) : Prop := Waits R.t R.ν R.B h R.parts j n l ∧ l.runBelow = a ∧ l.first = R.f j ∧
  (¬ (n = R.N ∧ R.quiet) → l.isOpen ∧ l.last = R.B n j) ∧ (R.t.attempts = 0 → l.seeds = [] ∧ ∀ i ≠ j, (l.sent i).1 = R.ct j i ∧ (R.ct j i).length = 1568)
def Lap.Mid (n : ℕ) (D : Finset Sit) (w : Wires Tri) (s : σ) : Prop :=
  (∃ A, R.P n D A (L.core s) ∧ ∀ j, ∃ l ∈ w.links[R.c j]?, R.Holds (h := h) j (lvl n D j) (A j) l) ∧
  ∀ c l, w.links[c]? = some l → l.nonce = R.ν l.party → c = R.c l.party
end MoulinMajority.ByteMove.PkWit.R5
