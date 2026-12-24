import NistP.GoSmall.Check.TraceActs
import Mathlib.Data.ZMod.Basic
/-!
# The meaning of a tree of calls

Data are described by lists of numbers (`Ideal.lean`).
-/
namespace NistP.GoSmall.Trace

/-- What the functions on data give, and when they may be called. -/
structure Ideal where
  fn : String → List (List ℕ) → List (List ℕ)
  pre : String → List (List ℕ) → Prop

/-- The cells of a workspace and the data of the running program. -/
structure Impl (q : ℕ) extends Layout where
  prime : p = q
  Cell : Type
  Data : Type
  zero : Cell
  rep : ℕ → List Cell → ZMod q → Prop      -- class of bounds, cells, residue
  is : Data → List ℕ → Prop
  truth : Data → Bool
  rep_mono : ∀ {c c' l v}, le c c' → rep c l v → rep c' l v
  rep_zero : ∀ c, rep c (.replicate (limbs c) zero) 0
  truth_is : ∀ {d n}, is d [n] → truth d = (n != 0)

variable {p : ℕ} (I : Impl p) (D : Ideal)

structure St where
  mem : ℕ → I.Cell
  env : ℕ → I.Data

def Arg.ideal (ι : ℕ → List ℕ) : Arg → List ℕ
  | .int i => [i.toNat] | .const n | .items n => [n]
  | .dat h | .tab h .. => ι h
  | _ => []

def Elem.srcs : Elem → List Src
  | .mul a b | .add a b | .sub a b => [a, b]
  | .scale a .. => [a]
  | .join l .. | .chain _ l _ => l
  | .lin a b => a ++ b
  | _ => []
def Out.srcs : Out → List Src
  | .get a => [a] | .table _ _ l => l | _ => []

def Ideal.cast (ι : ℕ → List ℕ) (f : String) (args : List Arg) : ZMod p := ((((D.fn f (args.map (·.ideal ι))).getD 0 []).headD 0 : ℕ) : ZMod p)
def ring (p : ℕ) : Ops (ZMod p) := ⟨0, 1, (· + ·), (· - ·), (· * ·)⟩
def Elem.value (ι : ℕ → List ℕ) (ν : Src → ZMod p) : Elem → ZMod p
  | .mul a b => ν a * ν b | .add a b => ν a + ν b | .sub a b => ν a - ν b
  | .lin a b => (a.map ν).sum - (b.map ν).sum
  | .cast f args | .join _ f args => D.cast ι f args | .scale a f args => ν a * D.cast ι f args
  | .chain c l j => (c.run (ring p) (l.map ν)).1.getD j 0
def Out.value (ι : ℕ → List ℕ) (ν : Src → ZMod p) : Out → List ℕ
  | .fn f j args => (D.fn f (args.map (·.ideal ι))).getD j []
  | .get a => [(ν a).val]
  | .table secret n l => secret :: n :: l.map fun a => (ν a).val

/-- The data that exist before the call are described by ι, the sources hold ν, and the conditions on data are met. -/
structure Before (c : Call) (a : Act) (ι : ℕ → List ℕ) (ν : Src → ZMod p) (s : St I) : Prop where
  data : ∀ h, .dat h ∈ c.args ∨ (∃ o k, .tab h o k ∈ c.args) → I.is (s.env h) (ι h)
  srcs : ∀ x ∈ a.lanes.flatMap (·.2.srcs) ++ a.outs.flatMap (·.srcs), I.rep x.cls (x.cells.map s.mem) (ν x)
  lanes : ∀ x f args, (x, Elem.cast f args) ∈ a.lanes ∨ (∃ y, (x, Elem.scale y f args) ∈ a.lanes) ∨ (∃ l, (x, Elem.join l f args) ∈ a.lanes) → D.pre f (args.map (·.ideal ι))
  outs : ∀ f j args, Out.fn f j args ∈ a.outs → D.pre f (args.map (·.ideal ι))
  parts : ∀ x l f args, (x, Elem.join l f args) ∈ a.lanes → ∀ y ∈ l, ν y = D.cast ι f args
  equal : ∀ x c l j, (x, Elem.chain c l j) ∈ a.lanes → ∀ e ∈ (c.run (ring p) (l.map ν)).2, e.1 = e.2
  needs : ∀ x ∈ a.needs, D.pre x.1 (x.2.map (·.ideal ι))

structure After (c : Call) (a : Act) (ι : ℕ → List ℕ) (ν : Src → ZMod p) (s t : St I) : Prop where
  lanes : ∀ x ∈ a.lanes, I.rep x.1.cls (x.1.cells.map t.mem) (x.2.value D ι ν)
  rest : ∀ k, k ∉ a.junk → (∀ x ∈ a.lanes, k ∉ x.1.cells) → t.mem k = s.mem k
  outs : ∀ j o, a.outs[j]? = some o → I.is (t.env (c.first + j)) (o.value D ι ν)
  old : ∀ h, h < c.first ∨ c.count = 0 → t.env h = s.env h

/-- The primitive ends, without a panic, and meets its contract. -/
def Meets (Φ : Call → St I → Option (St I)) (c : Call) : Prop :=
  ∀ known a ι ν s, I.act known c = some a → Before I D c a ι ν s → ∃ t, Φ c s = some t ∧ After I D c a ι ν s t

variable {I}
def step (Φ : Call → St I → Option (St I)) (s : St I) (c : Call) : Option (St I) :=
  match c.kind with
  | .copy d a n => some { s with mem := fun k => if d ≤ k ∧ k < d + n then s.mem (a + (k - d)) else s.mem k }
  | .zero d n => some { s with mem := fun k => if d ≤ k ∧ k < d + n then I.zero else s.mem k }
  | .skip => some s
  | .prim => Φ c s

def eval (Φ : Call → St I → Option (St I)) : Tree → St I → Option (List Arg × St I)
  | .more, _ => none
  | .ret calls vs, s => (calls.foldlM (step Φ) s).map (vs, ·)
  | .fork calls h a b, s => (calls.foldlM (step Φ) s).bind fun t => if I.truth (t.env h) then eval Φ a t else eval Φ b t

def Tree.calls : Tree → List Call
  | .more => [] | .ret l _ => l | .fork l _ a b => l ++ a.calls ++ b.calls

/-- These elements are zero. -/
def St.Kept (s : St I) (keep : List Src) : Prop := ∀ x ∈ keep, I.rep x.cls (x.cells.map s.mem) 0

def St.Has (s : St I) : Arg → List ℕ → Prop
  | .dat h, d | .tab h .., d => I.is (s.env h) d
  | a, d => a.ideal (fun _ => []) = d

variable (I)
/-- With the inputs ι and zeros at `keep`, the run ends with zeros at `out` and returns values that are described by a list with the property `Q`. -/
def Gives (t : Tree) (keep out : List Src) (inputs : List ℕ) (ι : ℕ → List ℕ) (Q : List (List ℕ) → Prop) : Prop :=
  ∀ Φ, (∀ c ∈ t.calls, Meets I D Φ c) → ∀ s : St I, s.Kept keep → (∀ h ∈ inputs, I.is (s.env h) (ι h)) →
    ∃ vs s' r, eval Φ t s = some (vs, s') ∧ s'.Kept out ∧ List.Forall₂ s'.Has vs r ∧ Q r

end NistP.GoSmall.Trace
