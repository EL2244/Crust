import Gyre.Async.Proof.Runs.RunOutBase
import Gyre.Async.Proof.Runs.RunOutGive
import Gyre.Async.Proof.Runs.RunRound

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun
open Gyre.Async.Opening

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ} {s : Sid ℕ A} {D : Stmts ℕ A}

structure Ripe (c : Ctx K A ℕ) (s : Sid ℕ A) (D : Stmts ℕ A) (vals : List (Step × List A)) (x : Proc ℕ A) : Prop where
  took : x.openedAll s (c.circ.reads s (shape1 c s D) .give) = some vals
  noFix : (x.lg s).decision s .fix = none
  mem : ∀ y ∈ x.mem, DealOnly y
  fresh : ∀ st ∈ [Step.coms, .rho, .pub], Fresh x s st

def trueW (c : Ctx K A ℕ) (s : Sid ℕ A) (D : Stmts ℕ A) : Wire → A :=
  c.wires Faults.none s ⟨[D], [], none, []⟩ (c.truePt s 0)

def rhoVals (c : Ctx K A ℕ) (s : Sid ℕ A) (D : Stmts ℕ A) : List A :=
  padded s.f (c.omegaOn fun k => trueW c s D (.key k))

def pubVals (c : Ctx K A ℕ) (s : Sid ℕ A) (D : Stmts ℕ A) : List A :=
  padded s.f (c.teeOn (rhoVals c s D) fun k => trueW c s D (.key k))

def shareOf (c : Ctx K A ℕ) (s : Sid ℕ A) (D : Stmts ℕ A) (vals : List (Step × List A)) (j : ℕ) : Share A :=
  c.newShare s (shape1 c s D) vals (trueW c s D) j

theorem heldDec_addMem {ys : List (Fact ℕ A)} {x : Proc ℕ A} (h : ∀ e, Fact.held e ∉ ys) (s : Sid ℕ A) (k : Dec) :
    (addMem ys x).heldDec s k = x.heldDec s k := by
  simp only [addMem, Proc.heldDec, List.findSome?_append]
  rw [List.findSome?_eq_none_iff.2 (fun y hm => ?_), Option.none_or]
  cases y <;> first | rfl | exact absurd hm (h _)

theorem openedAt_front {ys : List (Fact ℕ A)} {x : Proc ℕ A} {st : Step} {v : List A} (h : Fact.opened s st v ∈ ys)
    (hu : ∀ xs, Fact.opened s st xs ∈ ys → xs = v) : (addMem ys x).openedAt s st = some v := by
  have e0 : (addMem ys x).openedAt s st =
      (({ x with mem := ys } : Proc ℕ A).openedAt s st).or (x.openedAt s st) := by
    simp only [addMem, Proc.openedAt, List.findSome?_append]
  obtain ⟨w, hw⟩ : ∃ w, ({ x with mem := ys } : Proc ℕ A).openedAt s st = some w :=
    Option.isSome_iff_exists.1 (by unfold Proc.openedAt; exact List.findSome?_isSome_iff.2 ⟨_, h, by simp⟩)
  rw [e0, hw]
  obtain ⟨y, hy, e⟩ := List.exists_of_findSome?_eq_some hw
  cases y <;> simp only [reduceCtorEq] at e
  split_ifs at e with e'
  obtain ⟨rfl, rfl⟩ := e'
  cases e
  rw [hu _ hy]; rfl

structure Fixed (s : Sid ℕ A) (acks : Acks A) (x : Proc ℕ A) : Prop where
  held : x.heldDec s .fix = some (.fix s acks)
  noObj : ∀ q b, Fact.obj q b ∉ x.mem

structure OutOk (c : Ctx K A ℕ) (s : Sid ℕ A) (D : Stmts ℕ A) (vals : List (Step × List A)) : Prop where
  kind : s.hd.kind = .keygen ∨ s.fromBlank = true
  pre : ∀ st ∈ c.circ.reads s (shape1 c s D) .give, ∃ k, st = .pre k
  comsReads : c.circ.reads s (shape1 c s D) .coms = c.circ.reads s (shape1 c s D) .give
  give : c.circ.runs s (shape1 c s D) vals .give = true
  coms : c.circ.runs s (shape1 c s D) vals .coms = true
  binary : ∀ j ∈ positions4, binaryOpenings (shareOf c s D vals j) = true
  rhoReads : s.fromBlank = true → c.circ.reads s (shape1 c s D) .rho = c.circ.reads s (shape1 c s D) .give
  pubReads : s.fromBlank = true → c.circ.reads s (shape1 c s D) .pub = c.circ.reads s (shape1 c s D) .give ++ [.rho]
  rho : s.fromBlank = true → c.circ.runs s (shape1 c s D) vals .rho = true
  pub : s.fromBlank = true → c.circ.runs s (shape1 c s D) (vals ++ [(.rho, rhoVals c s D)]) .pub = true
  omega : s.fromBlank = true → c.circ.omega ≠ []
  tee : s.fromBlank = true → c.circ.tee (rhoVals c s D) ≠ []

structure Shown (c : Ctx K A ℕ) (τ : State ℕ A) (s : Sid ℕ A) (key : Option (A × A)) (sh : ℕ → Share A)
    (o : Out ℕ A) : Prop where
  sid : o.sid = s
  committee : o.body.committee = r4
  key : o.body.key = key
  shows : ∀ q < 4, c.auth τ q (.out o) = true
  read : ∀ j ∈ positions4, c.readShare (j - 1) o j = some (sh j)
  pass : ∀ j ∈ positions4, c.sharePass Faults.none o j (sh j) = true

theorem openedAll_keys {x : Proc ℕ A} : ∀ {l : List Step} {vals : List (Step × List A)},
    x.openedAll s l = some vals → vals.map (·.1) = l
  | [], _, h => by cases h; rfl
  | a :: l, _, h => by
    simp only [Proc.openedAll, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨xs, -, rfl⟩, rest, hrest, h⟩ := h
    cases h
    rw [List.map_cons, openedAll_keys hrest]

theorem openedAll_snoc {x : Proc ℕ A} {l : List Step} {vals : List (Step × List A)} {st : Step} {v : List A}
    (h : x.openedAll s l = some vals) (hv : x.openedAt s st = some v) :
    x.openedAll s (l ++ [st]) = some (vals ++ [(st, v)]) := by
  unfold Proc.openedAll at h ⊢
  rw [List.mapM_append, h]
  simp [hv]

end JoinRun
end Gyre.Async
