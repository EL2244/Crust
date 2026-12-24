import TCB.Claim
import TCB.Public
/-!
# What a call leaves in its local objects

`Run` is `Ev` with one more result, the contents of each object at the end of its lifetime. `Clears` compares two calls.
-/
namespace PQ
open NistP.Edge

/-- The contents of the blocks from number `b` on. -/
def freed (m : Mem) (b : Nat) : List (Array Cell) := (m.toList.drop b).map (·.cells)

/-- The rules of `Ev`. The last list holds what `scope` and `inside` free, latest first. -/
inductive Run (P : Program) (X : Outside) (Λ : Leak) : Task → Array Val → Mem → End → Array Val → Mem → List Event → List (Array Cell) → Prop
  | nil {v m} : Run P X Λ (.list []) v m (.ok []) v m [] []
  | cons {a r v m x v1 m1 l1 r1 e v2 m2 l2 r2} : Run P X Λ (.code a) v m (.ok [x]) v1 m1 l1 r1 → Run P X Λ (.list r) v1 m1 e v2 m2 l2 r2 →
      Run P X Λ (.list (a :: r)) v m (e.map (x :: ·)) v2 m2 (l2 ++ l1) (r2 ++ r1)
  | consJump {a r v m j v1 m1 l1 r1} : Run P X Λ (.code a) v m (.error j) v1 m1 l1 r1 → Run P X Λ (.list (a :: r)) v m (.error j) v1 m1 l1 r1
  | op {c a v m xs v1 m1 l1 r1 e v2 m2 l2} : operands c = some a → Run P X Λ (.list a) v m (.ok xs) v1 m1 l1 r1 →
      action c xs ⟨v1, m1, []⟩ = some (e, ⟨v2, m2, l2⟩) → Run P X Λ (.code c) v m (e.map ([·])) v2 m2 (l2 ++ l1) r1
  | opJump {c a v m j v1 m1 l1 r1} : operands c = some a → Run P X Λ (.list a) v m (.error j) v1 m1 l1 r1 →
      Run P X Λ (.code c) v m (.error j) v1 m1 l1 r1
  | seq {a b v m x v1 m1 l1 r1 e v2 m2 l2 r2} : Run P X Λ (.code a) v m (.ok x) v1 m1 l1 r1 → Run P X Λ (.code b) v1 m1 e v2 m2 l2 r2 →
      Run P X Λ (.code (.seq a b)) v m e v2 m2 (l2 ++ l1) (r2 ++ r1)
  | ite {c a b v m x t v1 m1 l1 r1 e v2 m2 l2 r2} : Run P X Λ (.code c) v m (.ok [x]) v1 m1 l1 r1 → x.truth = some t →
      Run P X Λ (.code (if t then a else b)) v1 m1 e v2 m2 l2 r2 → Run P X Λ (.code (.ite c a b)) v m e v2 m2 (l2 ++ .turn t :: l1) (r2 ++ r1)
  | scope {x n al body v m k v1 m1 l1 r1 e v2 m2 l2 r2} : Run P X Λ (.code n) v m (.ok [.int k]) v1 m1 l1 r1 → x < v1.size →
      Run P X Λ (.code body) (v1.setIfInBounds x (.ptr ⟨m1.size, 0, k, 0⟩)) (m1.push ⟨.replicate k .unset, true, al, none, 0⟩) e v2 m2 l2 r2 →
      Run P X Λ (.code (.scope x n al body)) v m (e.outlive m1.size) (v2.map (·.outlive m1.size)) (m2.shrink m1.size) (l2 ++ .word k :: l1)
        (freed m2 m1.size ++ (r2 ++ r1))
  | jump {c a v m j v1 m1 l1 r1} : (∃ b, c = .seq a b) ∨ (∃ b d, c = .ite a b d) ∨ (∃ x al b, c = .scope x a al b) ∨ (∃ b, c = .call a b) →
      Run P X Λ (.code a) v m (.error j) v1 m1 l1 r1 → Run P X Λ (.code c) v m (.error j) v1 m1 l1 r1
  | leave {body next v m j e v1 m1 l1 r1} : Run P X Λ (.code body) v m (.error j) v1 m1 l1 r1 → j ≠ .cont → End.leaves (.error j) = some e →
      Run P X Λ (.code (.loop body next)) v m e v1 m1 l1 r1
  | leaveNext {body next v m e1 v1 m1 l1 r1 e2 e v2 m2 l2 r2} : Run P X Λ (.code body) v m e1 v1 m1 l1 r1 → e1.isOk ∨ e1 = .error .cont →
      Run P X Λ (.code next) v1 m1 e2 v2 m2 l2 r2 → e2.leaves = some e → Run P X Λ (.code (.loop body next)) v m e v2 m2 (l2 ++ l1) (r2 ++ r1)
  | again {body next v m e1 v1 m1 l1 r1 x v2 m2 l2 r2 e v3 m3 l3 r3} : Run P X Λ (.code body) v m e1 v1 m1 l1 r1 → e1.isOk ∨ e1 = .error .cont →
      Run P X Λ (.code next) v1 m1 (.ok x) v2 m2 l2 r2 → Run P X Λ (.code (.loop body next)) v2 m2 e v3 m3 l3 r3 →
      Run P X Λ (.code (.loop body next)) v m e v3 m3 (l3 ++ (l2 ++ l1)) (r3 ++ (r2 ++ r1))
  | call {f args g v m v1 m1 l1 r1 xs v2 m2 l2 r2 e v3 m3 l3 r3} : Run P X Λ (.code f) v m (.ok [.fn g]) v1 m1 l1 r1 → closed args = true →
      Run P X Λ (.list (arguments args)) v1 m1 (.ok xs) v2 m2 l2 r2 → .unset ∉ xs → Run P X Λ (.call g xs) v2 m2 e v3 m3 l3 r3 →
      Run P X Λ (.code (.call f args)) v m e v3 m3 (l3 ++ (l2 ++ l1)) (r3 ++ (r2 ++ r1))
  | callJump {f args g v m v1 m1 l1 r1 j v2 m2 l2 r2} : Run P X Λ (.code f) v m (.ok [.fn g]) v1 m1 l1 r1 →
      Run P X Λ (.list (arguments args)) v1 m1 (.error j) v2 m2 l2 r2 → Run P X Λ (.code (.call f args)) v m (.error j) v2 m2 (l2 ++ l1) (r2 ++ r1)
  | outside {f args v m r m'} : P.funcs.lookup f = none → X f args m = some (r, m') →
      Run P X Λ (.call f args) v m (.ok [r]) v m' (Λ f args m ++ [.call f args]) []
  | inside {f args F v m e r v1 m1 l1 r1} : P.funcs.lookup f = some F → args.length = F.params → F.params ≤ F.vars →
      Run P X Λ (.code F.body) (args.toArray ++ Array.replicate (F.vars - F.params) .unset) m e v1 m1 l1 r1 → e.value = some r →
      Run P X Λ (.call f args) v m (.ok [r.outlive m.size]) v (m1.shrink m.size) (l1 ++ [.call f []]) (freed m1 m.size ++ r1)

/-! ## Routines -/

/-- The strings with the bytes `u` where they are not initialised. -/
def filled (u : Nat → Nat → UInt8) (l : List (List Cell)) : List (List Cell) :=
  l.mapIdx fun j c => c.mapIdx fun k x => if x = .unset then .byte (u j k) else x

/-- Without the bytes, up to 64, that a routine may read past the end of a string. -/
def Param.core : Param → Param
  | a@(.buffer n al [(0, k), (_, _)] [] [] pub) => if n ≤ k + 64 then .buffer n al [(0, k)] [] [] pub else a
  | a => a

def Sig.coreCells (g : Sig) : Mem → List Val → List (List Cell) := Sig.inCells { g with params := g.params.map Param.core }

/-- What a routine reads where its inputs are not initialised depends only on its arguments. What it returns and writes, and which bytes it
writes, depends only on its arguments, the places of its areas and its inputs. -/
def Local (X : Outside) (f : String) (μ : Meaning) : Prop :=
  ∃ u : List Val → Nat → Nat → UInt8, ∀ m args v n, μ.sig.Fits m args true → X f args m = some (v, n) →
    (∀ ins, filled (u args) (μ.sig.inCells m args) = ins.map cells → μ.pre ins →
      ∃ outs, μ.post ins outs ∧ outs.map (·.length) = μ.sig.outSizes ∧ μ.sig.outCells n args v = outs.map cells) ∧
    ∀ m' v' n', μ.sig.Fits m' args true → X f args m' = some (v', n') → μ.sig.touched m args = μ.sig.touched m' args →
      μ.sig.coreCells m args = μ.sig.coreCells m' args → μ.sig.outCells n args v = μ.sig.outCells n' args v' ∧
        ∀ b o, n.cell b o = n'.cell b o ∨ n.cell b o = m.cell b o ∧ n'.cell b o = m'.cell b o

/-! ## Functions -/

/-- Bytes `lo` to `hi - 1` of the object to which argument `j` points, or all from `lo` on; nothing if the buffer is empty. -/
structure Part where
  j : Nat
  lo : Nat := 0
  hi : Option Nat := none

/-- The parts of the arguments on which what a function leaves may depend: before the call, and after it. -/
structure Open where
  before : List Part := []
  after : List Part := []

def Part.Same (g : Sig) (m m' : Mem) (args : List Val) (a : Part) : Prop :=
  ∀ n al i w u pub p, (g.params.zip args)[a.j]? = some (.buffer n al i w u pub, .ptr p) → n ≠ 0 →
    ∀ o, a.lo ≤ o → a.hi.all (o < ·) → m.cell p.blk o = m'.cell p.blk o

/-- Each buffer that is not empty lies at the start of an object. -/
def Sig.First (g : Sig) (args : List Val) : Prop :=
  ∀ n al i w u pub p, (Param.buffer n al i w u pub, Val.ptr p) ∈ g.params.zip args → n ≠ 0 → p.off = 0

/-- Objects of up to eight bytes are counted among the variables. -/
def large (r : List (Array Cell)) : List (Array Cell) := r.filter (8 < ·.size)

/-- Two valid calls with the same arguments, number of blocks in memory, leakage and open parts leave the same in their local objects. -/
def Leaves (P : Program) (X : Outside) (Λ : Leak) (f : String) (μ : Meaning) (o : Open) : Prop :=
  ∀ args m ins e n l r m' ins' e' n' l' r', μ.Admits P m args ins → μ.Admits P m' args ins' → μ.sig.First args →
    m.size = m'.size → μ.seen ins = μ.seen ins' → (∀ a ∈ o.before, a.Same μ.sig m m' args) → (∀ a ∈ o.after, a.Same μ.sig n n' args) →
    Run P X Λ (.call f args) #[] m e #[] n l r → Run P X Λ (.call f args) #[] m' e' #[] n' l' r' → large r = large r'

/-- Under any round function there are local routines that satisfy the contracts, and with any such routines `Leaves` holds. -/
def Clears (P : Program) (R api : Perm → String → Meaning → Prop) (opened : String → Open) : Prop :=
  ∀ π, let Ok X Λ := ∀ f μ, R π f μ → Obeys X f μ ∧ Shows Λ f μ ∧ Local X f μ
    (∃ X Λ, Ok X Λ) ∧ ∀ X Λ, Ok X Λ → ∀ f μ, api π f μ → ∀ g, Like μ.sig g → Leaves P X Λ f { μ with sig := g } (opened f)

/-- `Build.Proved`, and `Clears` under the same contracts. -/
def Build.Cleared (B : Build) (api : Perm → String → Meaning → Prop) (opened : String → Open) : Prop :=
  ∃ (P : Bytes → Prop) (C : Bytes → Bytes → Prop) (R : Routines),
    (∀ f μ, R.at Spec.Keccak.real f μ → B.Backs P C f μ) ∧ (∀ e ∈ Top.called B.text, B.Stands P C e.1 e.2) ∧ (∀ π, Consistent (R.at π)) ∧
    Blind (Top.linked B.text) R.at api ∧ Clears (Top.linked B.text) R.at api opened

end PQ
