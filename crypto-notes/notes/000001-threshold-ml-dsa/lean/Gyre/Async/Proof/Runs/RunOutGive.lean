import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Proof.Runs.RunNet
import Gyre.Async.Proof.Runs.RunTrue

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ}

def r4 : Committee ℕ := ⟨[0, 1, 2, 3], 1, 3⟩

def newProc (q life : ℕ) : Proc ℕ A := ⟨q, life, true, fun _ => [], []⟩

def giveAt (c : Ctx K A ℕ) (s : Sid ℕ A) (pub : Pub ℕ A) (j h : ℕ) : Share A :=
  c.giveVals Faults.none s pub j (c.truePt s h)

def ackOf (c : Ctx K A ℕ) (s : Sid ℕ A) (pub : Pub ℕ A) (j r : ℕ) : Signed ℕ A :=
  .ack s r (c.encryptShare (j - 1) s j r (giveAt c s pub j 0))

def GiveFact (s : Sid ℕ A) (y : Fact ℕ A) : Prop := (∃ pub, y = .used s .give 1 pub) ∨ ∃ q v, y = .given q s v

theorem openedAt_addMem {ys : List (Fact ℕ A)} {x : Proc ℕ A} {s : Sid ℕ A} {st : Step}
    (h : ∀ xs, Fact.opened s st xs ∉ ys) : (addMem ys x).openedAt s st = x.openedAt s st := by
  simp only [addMem, Proc.openedAt, List.findSome?_append]
  rw [List.findSome?_eq_none_iff.2 (fun y hm => ?_), Option.none_or]
  cases y <;> first | rfl | skip
  simp only
  split_ifs with e
  · obtain ⟨rfl, rfl⟩ := e
    exact absurd hm (h _)
  · rfl

theorem openedAll_congr {x y : Proc ℕ A} {s : Sid ℕ A} : ∀ {l : List Step},
    (∀ st ∈ l, x.openedAt s st = y.openedAt s st) → x.openedAll s l = y.openedAll s l
  | [], _ => rfl
  | a :: l, h => by
    have ih := openedAll_congr (l := l) fun st hs => h st (List.mem_cons_of_mem _ hs)
    unfold Proc.openedAll at ih ⊢
    rw [List.mapM_cons, List.mapM_cons, h a List.mem_cons_self, ih]

def givePub (D : Stmts ℕ A) (vals : List (Step × List A)) : Pub ℕ A := ⟨[D], [], none, vals⟩

end JoinRun
end Gyre.Async
