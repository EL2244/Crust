import Mathlib
import Gyre.Async.Statement.Model.Knowledge

noncomputable section
namespace Gyre.Async
namespace JoinRun

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

def Steps (c : Ctx K A P) (F : Faults) : State P A → State P A → Prop :=
  Relation.ReflTransGen fun a b => ∃ act, c.step F act a = some b

theorem Steps.reach {c : Ctx K A P} {F : Faults} {σ σ' : State P A} (h : c.Reachable F σ) (h' : Steps c F σ σ') :
    c.Reachable F σ' :=
  Relation.ReflTransGen.trans h h'

theorem Steps.act {c : Ctx K A P} {F : Faults} {σ σ' : State P A} {a : Act P A} (h : c.step F a σ = some σ') :
    Steps c F σ σ' :=
  Relation.ReflTransGen.single ⟨a, h⟩

theorem Steps.trans {c : Ctx K A P} {F : Faults} {σ σ' σ'' : State P A} (h : Steps c F σ σ') (h' : Steps c F σ' σ'') :
    Steps c F σ σ'' :=
  Relation.ReflTransGen.trans h h'

def constKeys (s : Sid P A) (v : A) : List (List A) := List.replicate s.n (v :: List.replicate s.f 0)

def IsDeal : Entry P A → Prop
  | .deal .. => True
  | _ => False

def PayOfDeal : Pay P A → Prop
  | .hello | .deal .. | .stmt _ => True
  | .echo e => IsDeal e
  | _ => False

def DealFact : Fact P A → Prop
  | .ok _ | .holds _ | .joined .. | .dealt .. | .first .. | .good .. | .pts .. | .said _ => True
  | .echoed e | .held e => IsDeal e
  | .made _ _ pay | .sent _ _ pay | .got _ _ pay => PayOfDeal pay
  | _ => False

structure DealtAt (c : Ctx K A P) (s : Sid P A) (D : Stmts P A) (j : ℕ) (x : Proc P A) : Prop where
  up : x.up = true
  party : s.party j = some x.party
  life : s.life j = some x.life
  live : ∃ sh, c.live x s = some (j, sh)
  held : x.heldDec s (.deal 1) = some (.deal s 1 D)
  heldMem : .held (.deal s 1 D) ∈ x.mem
  log : (x.lg s).decision s (.deal 1) = some (.deal s 1 D)
  noFix : (x.lg s).decision s .fix = none
  greeted : ∀ l ∈ s.members, l ≠ j → x.frames s l ≠ []
  pts : ∀ d ∈ Ctx.counted Faults.none s 1 D,
    x.ptsOn s d.1 d.2 = some ((c.layout s d.2.prev).map (c.truePt s j d.1 d.2))
  facts : ∀ y ∈ x.mem, DealFact y

structure Dealt (c : Ctx K A P) (σ : State P A) (s : Sid P A) (D : Stmts P A) (pids : List ℕ) : Prop where
  len : pids.length = s.n
  procs : ∀ j ∈ s.members, ∃ pid x, pids[j - 1]? = some pid ∧ σ.running pid = some x ∧ DealtAt c s D j x
  counted : (Ctx.counted Faults.none s 1 D).map (·.1) = s.members
  notLucky : ∀ d ∈ Ctx.counted Faults.none s 1 D, ¬ c.Lucky s d.1 d.2
  keys : ∀ d ∈ Ctx.counted Faults.none s 1 D, ∃ ks : List (List A),
    (∀ pid x, pids[d.1 - 1]? = some pid → σ.running pid = some x → x.dealtAt s 1 = some (ks, d.2)) ∧
    ∀ l ∈ s.members, l ≠ d.1 → ∀ pid x, pids[l - 1]? = some pid → σ.running pid = some x →
      ∃ key item, x.goodOn s d.1 d.2 = some (key, item) ∧ (Ctx.keyOf ks l).headD 0 = key.headD 0

end JoinRun
end Gyre.Async
