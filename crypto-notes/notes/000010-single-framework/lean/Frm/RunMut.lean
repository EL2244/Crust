import Frm.RunMutGame
namespace Frm.Mut
open Skel Arith
set_option linter.unusedSectionVars false
variable {Pt K N : Type} [Lean.Grind.CommRing K] [FinT K]

/-- All sets, and all maps that read only the named records. -/
def reads (cor : Pt → Bool) : BoxPar Pt K K := ⟨cor, fun _ => True, fun G φ => ∀ a b, (∀ g ∈ G, a g = b g) → φ a = φ b, 0⟩
abbrev NA (Pt K N : Type) := (Pt × Act Unit K) ⊕ ((N ⊕ Empty) ⊕ Empty)
abbrev NC (Pt K : Type) := Unit ⊕ ((BD Pt (Lab Unit K) K K ⊕ Empty) ⊕ Empty)
/-- Make the calls, then compute the guess from the values in the log, which the call log returns. -/
def script (log : N) (k : List K → K) : List (NA Pt K N) → Prog (NA Pt K N) (NC Pt K) K
  | [] => .ask (.inr (.inl (.inl log))) fun a => .ret (match a with | .inr (.inl (.inl (.log l))) => k (l.map (·.2.2)) | _ => 0)
  | q :: l => .ask q fun _ => script log k l
def start (i : Pt) (m : K) : NA Pt K N := .inl (i, .begin () m)
def step (i : Pt) (m : K) : NA Pt K N := .inl (i, .next () m)
def lay (q : N) : NA Pt K N := .inr (.inl (.inl q))
def echo (i : Pt) (W : List Pt) (m : K) : BN Pt (Lab Unit K) K K := .allow i ⟨((), m, 0), W, [], fun _ => 0⟩
/-- The difference of the newest value and the value n places before it. -/
def diff (n : Nat) (l : List K) : K := l.headD 0 - (l.drop n).headD 0

theorem resp_reads (m : K) : (∀ a b : Nat → K, a 1 = b 1 → a 2 = b 2 → a 2 + m * a 1 = b 2 + m * b 1) = True :=
  eq_true fun a b h h' => by rw [h, h']
theorem scal_reads (m : K) : (∀ a b : Nat → K, a 1 = b 1 → a 2 = b 2 → m * a 1 = m * b 1) = True := eq_true fun a b h _ => by rw [h]
theorem plain_reads : (∀ a b : Nat → K, a 1 = b 1 → a 2 = b 2 → a 1 = b 1) = True := eq_true fun _ _ h _ => h
theorem resp_diff (x k : K) : (x = k + 1 * x - (k + 0 * x)) = True := eq_true (by grind)
theorem scal_one (x : K) : (x = (0 + 1) * x) = True := eq_true (by grind)

end Frm.Mut
