import NistP.Edge.Sym.Check
import NistP.Edge.Rules
import NistP.Edge.Memory
import NistP.Word.NormSound
/-!
# What symbolic states say of states, and what a summary says of a function
-/
namespace NistP.Edge.Sym
open Isa Isa.Sym NistP.Word

/-- The word of a symbolic value. -/
def den (σ : Nat → W) : SV → W
  | .c v => v
  | .p _ o => 0 + o
  | .code i => (cxOf σ).env.sym (.code i)
  | .cp i o => (cxOf σ).env.sym (.code i) + o
  | .pass _ => 0
  | .n i => σ i
  | .cat l => catEval σ l
  | .lazy o a b d => o.eval (catEval σ a) (catEval σ b) (catEval σ d)
  | .poison => 0

theorem den_is (σ : Nat → W) (v : SV) : v.Is (cxOf σ) (den σ v) := by cases v <;> first | rfl | trivial
theorem den_of {σ : Nat → W} {v : SV} {w : W} (h : v.Is (cxOf σ) w) (p : isPoison v = false) : den σ v = w := by
  cases v <;> first | exact h.symm | cases p

def Num.Is (σ : Nat → W) (a : Num) (n : Nat) : Prop := n = (den σ a.v).toNat ∧ n ≤ a.most

/-- The number `n` lies in `ew` bytes. -/
def Has (m : Mem) (b o ew n : Nat) : Prop :=
  n < 256 ^ ew ∧ ∀ i, i < ew → m.cell b (o + i) = .byte (UInt8.ofNat (n >>> (8 * i)))

def shape (m : Mem) (b : Nat) := m[b]?.map fun x => (x.cells.size, x.writable, x.align, x.addr)

/-- Blocks below `m.size` keep their form, and their bytes outside `out`. -/
def Frame (m m' : Mem) (out : Nat → Nat → Prop) : Prop :=
  ∀ b, b < m.size → shape m' b = shape m b ∧ ∀ o, ¬out b o → m'.cell b o = m.cell b o

/-! ## Summaries -/

def Words (m : Mem) (p : Ptr) (ew : Nat) (l : List W) : Prop :=
  ∀ i (w : W), l[i]? = some w → Has m p.blk (p.off + ew * i) ew w.toNat

/-- The arguments fit, and those that are read hold `x`. -/
def Ins (m : Mem) (objs : List Shape) : List Param → List Val → List W → Prop
  | [], [], x => x = []
  | .word :: ps, v :: vs, x => ∃ w r, x = w :: r ∧ v = .int w.toNat ∧ Ins m objs ps vs r
  | .num n :: ps, v :: vs, x => v = .int n ∧ Ins m objs ps vs x
  | .arr i reads writes :: ps, v :: vs, x => ∃ h p l r, objs[i]? = some h ∧ v = .ptr p ∧ m.ok p h.len h.ew = true ∧
      (h.out = true → m.opened p.blk = true) ∧ (writes = true → h.out = true) ∧
      l.length = (if reads then width h else 0) ∧ Words m p h.ew l ∧ x = l ++ r ∧ Ins m objs ps vs r
  | _, _, _ => False

def PairOk (u : Sum) (a b : Param × Val) : Prop :=
  ∀ i r w j r' w' p q h h', a = (.arr i r w, .ptr p) → b = (.arr j r' w', .ptr q) → u.objs[i]? = some h → u.objs[j]? = some h' →
    (i = j → p.blk = q.blk ∧ p.off = q.off) ∧
    (i ≠ j → (h.out = true ∨ h'.out = true) → (u.over = false ∨ h.out = true ∧ h'.out = true) → p.apart h.len q h'.len = true)

def Outside' (u : Sum) (args : List Val) (b o : Nat) : Prop :=
  ∃ i r p h, (Param.arr i r true, Val.ptr p) ∈ u.params.zip args ∧ u.objs[i]? = some h ∧ b = p.blk ∧ p.off ≤ o ∧ o < p.off + h.len

def writtenVals : List Param → List Val → List Param × List Val
  | .arr i _ true :: ps, v :: vs => let t := writtenVals ps vs; (.arr i true true :: t.1, v :: t.2)
  | _ :: ps, _ :: vs => writtenVals ps vs
  | _, _ => ([], [])

/-- The call ends, writes the results of word function `u.id` and changes nothing else. -/
def Sum.Holds (P : Program) (X : Outside) (F : Calls) (u : Sum) : Prop :=
  ∀ m args x, P.Loaded m → Ins m u.objs u.params args x → (u.params.zip args).Pairwise (PairOk u) →
    (∀ g, u.fault = some g → (F.fn g x).headD 0 = 0) →
    Call P X u.name args m fun v m' => m'.size = m.size ∧ Frame m m' (Outside' u args) ∧
      ∃ y, F.fn u.id x = y ++ (if u.ret then [BitVec.ofNat 64 (v.nat.getD 0)] else []) ∧
        Ins m' u.objs (writtenVals u.params args).1 (writtenVals u.params args).2 y ∧
        (if u.ret then ∃ w : W, v = .int w.toNat else v = .unset)

def Below : List W → List Nat → Prop
  | w :: l, m :: r => w.toNat ≤ m ∧ Below l r
  | [], [] => True
  | _, _ => False

def Rule.Ok (F : Calls) (u : Rule) : Prop :=
  ∀ x : List W, Below x u.bounds → u.raw.eval F x = u.nice.eval F x ∧ Below (u.nice.eval F x) u.most

def Turn.Ok (F : Calls) (u : Turn) : Prop :=
  (∀ x, F.fn u.id x = u.fn.eval F x) ∧ ∀ g, u.fault = some g → ∀ x, F.fn g.1 x = g.2.eval F x

/-! ## States -/

/-- What stays fixed during a call: the memory at its start and the places of the arguments. -/
structure Ctx where
  m0 : Mem
  objs : List Shape
  blk : Nat → Nat
  off : Nat → Nat
  nu : Nat → Nat := id                          -- the numbers in indices
  reg : Nat → Nat × Nat × Nat := fun _ => (0, 0, 0)   -- block, start and length of the arrays that have windows
  pin : Nat → Ptr → Prop := fun _ _ => True       -- what else is known of the pointers to them

namespace Ctx
variable (Γ : Ctx)
def nArg : Nat := Γ.objs.length
def blkOf : Ref → Nat
  | .glob g => g
  | .obj j _ => if j < Γ.nArg then Γ.blk j else Γ.m0.size + (j - Γ.nArg)
def offOf : Ref → Nat
  | .glob _ => 0
  | .obj j _ => if j < Γ.nArg then Γ.off j else 0
def Out (b o : Nat) : Prop := ∃ j h, Γ.objs[j]? = some h ∧ h.out = true ∧ b = Γ.blk j ∧ Γ.off j ≤ o ∧ o < Γ.off j + h.len

/-- The elements of an object that are known. -/
def Cells (σ : Nat → W) (m : Mem) (r : Ref) (o : Obj) : Prop :=
  ∀ i a, o.cells.get i = some a → (i + 1) * o.ew ≤ o.len ∧ ∃ n, a.Is σ n ∧ Has m (Γ.blkOf r) (Γ.offOf r + o.ew * i) o.ew n

/-- The object lies in a block, at a multiple of the width of its elements. -/
def Placed (m : Mem) (r : Ref) (o : Obj) : Prop :=
  0 < o.ew ∧ Γ.blkOf r < m.size ∧ Γ.offOf r + o.len ≤ m.extent (Γ.blkOf r) ∧ m.aligned (Γ.blkOf r) (Γ.offOf r) o.ew = true ∧
    m.opened (Γ.blkOf r) = (o.out || m.opened (Γ.blkOf r)) ∧
    match r with
    | .glob g => g < Γ.m0.size ∧ o.out = false ∧ m.opened g = false ∧ o.len = m.extent g
    | .obj j _ => if j < Γ.nArg then Γ.objs[j]? = some ⟨o.ew, o.len, o.out⟩ else o.out = true

def At (r : Ref) (lo hi off : Nat) (ex : Bool) (p : Ptr) : Prop :=
  p.blk = Γ.blkOf r ∧ p.off = Γ.offOf r + off ∧ p.lo ≤ Γ.offOf r + lo ∧ Γ.offOf r + hi ≤ p.hi ∧
    (p.hi = Γ.offOf r + hi ∨ ex = false ∧ p.blk < Γ.m0.size ∧ p.hi ≤ Γ.m0.extent p.blk) ∧ ∀ g, r = .glob g → g < Γ.m0.size

def Far (a : Nat) (p : Ptr) : Prop :=
  p.blk = (Γ.reg a).1 ∧ p.off = (Γ.reg a).2.1 ∧ p.lo ≤ p.off ∧ p.off + (Γ.reg a).2.2 ≤ p.hi ∧ p.blk < Γ.m0.size ∧ p.hi ≤ Γ.m0.extent p.blk
end Ctx

structure Env.Ok (E : Env) (P : Program) (X : Outside) (F : Calls) : Prop where
  total : ∀ i x, F.pre i x
  funcs : E.funcs = P.funcs
  globs : ∀ g o, E.globs.get g = some o → ∀ (Γ : Ctx) σ m, P.Loaded Γ.m0 → P.Loaded m →
    Γ.Placed m (.glob g) o ∧ Γ.Cells σ m (.glob g) o
  sums : ∀ u ∈ E.sums, u.Holds P X F
  rules : ∀ u ∈ E.rules, u.Ok F
  turns : ∀ u ∈ E.turns, u.Ok F
  raw : ∀ g d, E.raw.get g = some d → ∃ i, P.data[g]? = some i ∧ d = (i.1, (i.2.flatMap Init.cells).toArray)

structure Ctx.Ok (Γ : Ctx) (E : Env) (P : Program) : Prop where
  loaded : P.Loaded Γ.m0
  nArg : E.nArg = Γ.nArg
  inside : ∀ j h, Γ.objs[j]? = some h → Γ.blk j < Γ.m0.size
  apart : ∀ i j h h', Γ.objs[i]? = some h → Γ.objs[j]? = some h' → i ≠ j → (h.out = true ∨ h'.out = true) →
    (E.over = false ∨ h.out = true ∧ h'.out = true) →
    Γ.blk i ≠ Γ.blk j ∨ Γ.off i + h.len ≤ Γ.off j ∨ Γ.off j + h'.len ≤ Γ.off i
  wins : ∀ (j : Nat) a o h, E.wins[j]? = some (a, o) → Γ.objs[j]? = some h → Γ.blk j = (Γ.reg a).1 ∧ 0 ≤ o.eval Γ.nu ∧
    Γ.off j = (Γ.reg a).2.1 + h.ew * (o.eval Γ.nu).toNat ∧ h.ew * (o.eval Γ.nu).toNat + h.len ≤ (Γ.reg a).2.2 ∧ (Γ.reg a).2.2 < 2 ^ 63
  tabs : ∀ g a, E.tabs.lookup g = some a → g < Γ.m0.size ∧ Γ.reg a = (g, 0, Γ.m0.extent g)

def S.Live (s : S) : Ref → Prop
  | .glob _ => True
  | .obj j st => j < s.top ∧ ∃ o, s.objs.get j = some o ∧ o.stamp = st

def S.Known (s : S) : Ref → Prop
  | .glob _ => True
  | .obj _ st => st < s.fresh

def V.Is (Γ : Ctx) (σ : Nat → W) (s : S) : V → Val → Prop
  | .k n, x => x = .int n
  | .w a, x => ∃ n, x = .int n ∧ a.Is σ n
  | .ix a y q c, x => ∃ n i, x = .int n ∧ a.Is σ n ∧ y.Is σ i ∧ n = q * i + c
  | .d a b, x => ∃ n i, x = .int (n + 2 ^ 64 * i) ∧ a.Is σ n ∧ b.Is σ i
  | .test a neg, x => x = .int (decide (den σ a ≠ 0) != neg).toNat
  | .less y q c, x => ∃ i, y.Is σ i ∧ q * i ≤ c ∧ x = .int (c - q * i)
  | .cap a n, x => ∃ i, a.Is σ i ∧ x = .int (min i n)
  | .lin a e, x => ∃ n : Nat, x = .int n ∧ a.Is σ n ∧ ((n : Int) - e.eval Γ.nu) % 2 ^ 64 = 0
  | .far a, x => ∃ p, x = .ptr p ∧ Γ.Far a p ∧ Γ.pin a p
  | .least n, x => ∃ i, n ≤ i ∧ x = .int i
  | .ptr r lo hi off ex, x => s.Known r ∧ (s.Live r → ∃ p, x = .ptr p ∧ Γ.At r lo hi off ex p)
  | .row r lo hi y q c ex mov, x => s.Known r ∧ (s.Live r → ∃ p i, x = .ptr p ∧ y.Is σ i ∧
      Γ.At r (lo + if mov then q * i else 0) (hi + if mov then q * i else 0) (q * i + c) ex p)
  | .fn f, x => x = .fn f
  | .void, x => x = .unset
  | .unset, _ => True

def Vars (Γ : Ctx) (σ : Nat → W) (s : S) (t : Trie V) (n : Nat) (v : Array Val) : Prop :=
  v.size = n ∧ ∀ x a, t.get x = some a → x < n ∧ a.Is Γ σ s (v.getD x .unset)

structure Rel (Γ : Ctx) (σ : Nat → W) (s : S) (v : Array Val) (m : Mem) : Prop where
  vars : Vars Γ σ s s.vars s.nvars v
  size : Γ.nArg ≤ s.top ∧ m.size = Γ.m0.size + (s.top - Γ.nArg)
  frame : Frame Γ.m0 m Γ.Out
  objs : ∀ j, j < s.top → ∃ o, s.objs.get j = some o ∧ o.stamp < s.fresh ∧ Γ.Placed m (.obj j 0) o ∧ Γ.Cells σ m (.obj j 0) o
  nz : ∀ a ∈ s.nz, den σ a ≠ 0

/-- The program holds, and nothing has gone wrong. -/
def Fine (F : Calls) (σ : Nat → W) (s : S) : Prop := s.b.Holds F σ ∧ den σ s.fault = 0

/-- A later state. -/
structure Le (F : Calls) (s t : S) : Prop where
  b : s.b.le t.b
  fine : ∀ σ, Fine F σ t → Fine F σ s
  fresh : s.fresh ≤ t.fresh
  live : ∀ r, s.Known r → t.Live r → s.Live r

/-- What a step of the builder gives. -/
def Good (F : Calls) (σ : Nat → W) {α : Type} (x : BM α) (Q : α → Prop) : Prop :=
  ∀ b a b', x b = some (a, b') → b.le b' ∧ (b'.Holds F σ → Q a)

end NistP.Edge.Sym
