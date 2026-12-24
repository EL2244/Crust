import NistP.GoSmall.Asm.Spec
import NistP.GoSmall.Check.Vectors
import NistP.GoSmall.Trace.Meaning
/-! # What is stated of the units on a space of elements -/
namespace NistP.GoSmall.Trace
open Isa

/-- The words hold the residue v, with limbs in the ranges of class c. -/
def Vector.Holds (V : Vector) (p c : ℕ) (x : List W) (v : ZMod p) : Prop :=
  x.length = V.planes ∧ List.Forall₂ (fun (l : ℤ) r => r.1 ≤ l ∧ l ≤ r.2) (V.read x) (V.range c) ∧
    V.scale * ((V.bits.zip (V.read x)).map fun e => (2 : ZMod p) ^ e.1 * e.2).sum = v

/-- From the cells m to m'. -/
def Task.Done (t : Task) (V : Vector) (p : ℕ) (m m' : ℕ → W) : Prop :=
  ∀ ν : Src → ZMod p, (∀ x ∈ t.lanes.flatMap (·.2.srcs), V.Holds p x.cls (x.cells.map m) (ν x)) →
    (∀ x c l j, (x, Elem.chain c l j) ∈ t.lanes → ∀ e ∈ (c.run (ring p) (l.map ν)).2, e.1 = e.2) →
    ∀ x ∈ t.lanes, V.Holds p x.1.cls (x.1.cells.map m') (x.2.value ⟨fun _ _ => [], fun _ _ => True⟩ (fun _ => []) ν)

/-- Whatever classes are known. -/
def Vector.Does (V : Vector) (p : ℕ) (unit : String) (args : List ℕ) (m m' : ℕ → W) : Prop := ∀ known t, V.task unit known args = some t → t.Done V p m m'

def Task.sources (t : Task) : List ℕ := (t.lanes.flatMap (·.2.srcs)).flatMap (·.cells)
def Task.written (t : Task) : List ℕ := t.junk ++ t.lanes.flatMap (·.1.cells)
def Task.Near (t : Task) (i : ℕ) : Prop := i ∈ t.written ∨ i ∈ t.sources ∨ ∃ r ∈ t.beside, r.1 ≤ i ∧ i < r.1 + r.2

end NistP.GoSmall.Trace

namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Trace

/-- How a unit is called under ABI0: on arm64 or amd64; whether it sets the flags of MXCSR; the bytes that it uses below the stack pointer;
words of the space that hold constants. -/
structure Abi where
  a64 : Bool
  guard : Bool := false
  below : ℕ := 0
  fixed : List (ℕ × W) := []
  cleared : List Loc := []      -- by a lookup

def Abi.sp (A : Abi) : Loc := if A.a64 then A64.spLoc else 4
/-- On arm64 the word below the stack pointer has the caller's frame pointer: of the bytes below, the unit may write the others. -/
def Abi.saved (A : Abi) : ℕ := if A.a64 then min 8 A.below else 0
def Abi.own (A : Abi) : ℕ := A.below - A.saved
/-- The registers on which the time may depend. -/
def Abi.shown (A : Abi) (s : State) : List W := (if A.a64 then [A64.spLoc, A64.xLoc 30] else [4, 5, Loc.mxcsr]).map s.reg

structure Abi.Entry (A : Abi) (env : Env) (p : Program) (entry size : ℕ) (w : W) (args : List W) (s : State) : Prop where
  rip : s.rip = env.sym (.code entry)
  given : (List.range (args.length + 1)).map (fun i => word s.mem (s.reg A.sp) (i + 1)) = w :: args
  mxcsr : A.guard → s.reg Loc.mxcsr ||| 0x3f = 0x1fbf      -- Go's control bits
  fixed : ∀ e ∈ A.fixed, word s.mem w e.1 = e.2
  data : Constants env p s.mem [(w, 8 * size), (s.reg A.sp - .ofNat 64 A.below, A.below)]
  nowrap : A.below ≤ (s.reg A.sp).toNat ∧ (s.reg A.sp).toNat + 8 * (args.length + 2) ≤ 2 ^ 64 ∧ w.toNat + 8 * size ≤ 2 ^ 64
  apart : Apart w (8 * size) (s.reg A.sp - .ofNat 64 A.below) (A.below + 8 * (args.length + 2))
  aligned : (A.a64 → (s.reg A.sp).toNat % 16 = 0) ∧ w.toNat % 8 = 0

def Abi.Back (A : Abi) (s s' : State) : Prop :=
  if A.a64 then s'.rip = s.reg (A64.xLoc 30) ∧ ∀ l ∈ [A64.spLoc, A64.xLoc 18, A64.xLoc 28, A64.xLoc 29, A64.xLoc 30, A64.fpcrLoc, A64.ditLoc], s'.reg l = s.reg l
  else Returned s s' A.guard

def Abi.Above (A : Abi) (sp : W) (n : ℕ) (e : Event) : Prop := if A.a64 then Within (sp - .ofNat 64 A.saved) (8 * (n + 2) + A.saved) e else Within sp (8 * (n + 2)) e

def Abi.Touches (A : Abi) (env : Env) (p : Program) (t : Task) (w sp : W) (n : ℕ) (e : Event) : Prop :=
  e.size = 0 ∨ ReadsConstants env p e ∨ Within (sp - .ofNat 64 A.below) A.own e ∨ e.isStore = false ∧ A.Above sp n e ∨
    ∃ i k, Within (w + .ofNat 64 (8 * i)) (8 * k) e ∧ ∀ j < k, t.Near (i + j) ∨ e.isStore = false ∧ i + j ∈ A.fixed.map (·.1)

/-- For all arguments that have a task, the unit ends, does it, changes nothing else but the stack below, and touches no other memory than this,
its arguments and constants.  What an observer sees depends on the arguments and the registers `shown` alone. -/
def Performs (env : Env) (p : Program) (label : String) (A : Abi) (V : Vector) (m : ℕ) (unit : String) : Prop :=
  ∃ entry, p.labels.lookup label = some entry ∧ ∃ T : List W → W → List ℕ → List Event, ∀ args t w s u, V.task unit (fun _ => 0) args = some t → A.Entry env p entry V.size w (args.map (.ofNat 64)) s →
    ∃ k s', run env k u s = some (s', T (A.shown s) w args) ∧ A.Back s s' ∧ V.Does m unit args (word s.mem w) (word s'.mem w) ∧
      (∀ x, s'.mem x = s.mem x ∨ Among (s.reg A.sp - .ofNat 64 A.below) A.own x ∨ ∃ i ∈ t.written, Among (w + .ofNat 64 (8 * i)) 8 x) ∧
      ∀ e ∈ T (A.shown s) w args, A.Touches env p t w (s.reg A.sp) args.length e

def digitAt (m : Mem) (δ : W) (j : ℕ) : ℕ := (m.word (δ + .ofNat 64 (2 * j)) 2 0).toNat

/-- The same for a lookup in the table of len words at τ, with digits of 16 bits at δ, whose top bit does not count. -/
def Looks (env : Env) (p : Program) (label : String) (A : Abi) (V : Vector) (m : ℕ) : Prop :=
  ∃ entry, p.labels.lookup label = some entry ∧ ∃ T : List W → W → List W → List Event, ∀ len off count nums c w τ δ args s u, V.scan len off count nums = some c →
    let t : Task := ⟨[], c.junk ++ c.lanes.flatMap (·.1.cells), c.beside⟩
    let low := s.reg A.sp - .ofNat 64 A.below
    List.Forall₂ (fun (a : W) => fun | Slot.num n => a = .ofNat 64 n | .table o => a = τ + .ofNat 64 (8 * o) | .digits => a = δ | .unused => True) args c.slots →
    A.Entry env p entry V.size w args s → τ.toNat + 8 * len ≤ 2 ^ 64 → δ.toNat + 2 * count + c.over ≤ 2 ^ 64 → τ.toNat % 8 = 0 →
    (∀ x ∈ [(τ, 8 * len), (δ, 2 * count)], Apart x.1 x.2 low A.below ∧ ∀ i, t.Near i → Apart x.1 x.2 (w + .ofNat 64 (8 * i)) 8) →
    ∃ k s', run env k u s = some (s', T (A.shown s) w args) ∧ A.Back s s' ∧ (∀ l ∈ A.cleared, s'.reg l = 0) ∧
      (∀ x ∈ c.lanes, let d := digitAt s.mem δ x.2.1 % 2 ^ 15; d / 2 < len / (2 * V.planes) → ∀ v, V.Holds m V.stored (V.entry ((List.range len).map (word s.mem τ)) 1 (d / 2) x.2.2) v →
        V.Holds m x.1.cls (x.1.cells.map (word s'.mem w)) (if x.2.2 = 1 ∧ d % 2 = 1 then -v else v)) ∧
      (∀ x, s'.mem x = s.mem x ∨ Among low A.own x ∨ ∃ i ∈ t.written, Among (w + .ofNat 64 (8 * i)) 8 x) ∧
      ∀ e ∈ T (A.shown s) w args, A.Touches env p t w (s.reg A.sp) args.length e ∨ e.isStore = false ∧ (Within τ (8 * len) e ∨ Within δ (2 * count + c.over) e)

end NistP.GoSmall.Asm
