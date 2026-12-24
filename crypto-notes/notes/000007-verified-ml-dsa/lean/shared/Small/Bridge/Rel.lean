import Small.Core
/-! States of the small machine against states of the model, and what it means that an instruction does an operation. -/
namespace Small.Bridge
open Isa Isa.Core

/-- reg: the value of a register of the small machine. borrow: the carry flag is set if the subtraction borrows. marks: the locations
that a comparison fixes. -/
structure View where
  T : Machine.Target
  reg : (Loc → W) → Nat → Nat
  sp : Nat
  align : Nat
  borrow : Bool
  marks : List Loc := Machine.flags
def wide (ρ : Loc → W) (v : Nat) : Nat := (ρ (.v v 0)).toNat + 2 ^ 64 * (ρ (.v v 1)).toNat
def _root_.Small.X64.view : View :=
  ⟨Machine.x64, fun ρ r => if r < 16 then (ρ r).toNat else if 32 ≤ r ∧ r < 48 then wide ρ (r - 32) else 0, 4, 1, true, Machine.flags⟩
/-- With the location for PF and AF. -/
def _root_.Small.X64.full : View := { X64.view with marks := Machine.parity :: Machine.flags }
def _root_.Small.A64.view : View :=
  ⟨Machine.a64, fun ρ r => if r = 18 then 0 else if r < 31 then (ρ (Isa.A64.xLoc r)).toNat else if r = 31 then (ρ Isa.A64.spLoc).toNat
    else if (r - 32) / 8 = 1 then (ρ (.v (r - 32) 0)).toNat else wide ρ (r - 32), 31, 16, false, Machine.flags⟩
/-- The flag l after a comparison of a with b. -/
def compared (borrow : Bool) (a b : Nat) (l : Loc) : W :=
  let (x, y) : W × W := (.ofNat 64 a, .ofNat 64 b)
  if l = .cf then .ofBool ((a < b) == borrow) else if l = .zf then .ofBool (a = b)
  else if l = .sf then (x - y).ext 63 1 else if l = Machine.parity then .ofNat 64 (a % 256 + 256 * (b % 256)) else Op.eval (.ovfSub 64) x y 0
/-- All but the address of the instruction. -/
structure Rel (V : View) (s : State) (σ : Core.State) : Prop where
  size : s.r.size = 64 ∧ s.mem.size < 2 ^ 64
  reg : ∀ r < 64, s.reg r = V.reg σ.reg r
  mem : ∀ a < s.mem.size, rd s.mem a % 256 = (σ.mem (.ofNat 64 a)).toNat
  flag : ∀ a b, s.flag = some (a, b) → a < 2 ^ 64 ∧ b < 2 ^ 64 ∧ ∀ l ∈ V.marks, σ.reg l = compared V.borrow a b l
  align : s.reg V.sp % V.align = 0
def Within (R : Rights) (n : Nat) : Prop := ∀ r ∈ R.stack :: R.read ++ R.write, r.1 + r.2 ≤ n
/-- Only push and call lower sp. -/
def Moves (R : Rights) (m : Mop) (a b : Nat) : Prop := a = b ∨ (m matches .push .. | .call ..) ∨ a < b ∧ b ≤ R.stack.1 + R.stack.2

/-- An operand of n bytes: address and size if it lies in memory, and the words after its address. -/
def _root_.Small.Src.shows (n : Nat) (l : List Nat) : Src → List Nat × List Nat
  | .mem _ => ([l.headD 0, n, 0], l.tail)
  | _ => ([0, 0, 0], l)
/-- What the model shows of an instruction at ip that does the operation, from what the small machine shows. -/
def _root_.Small.Mop.shows (m : Mop) (ip : Nat) (l : List Nat) : List Nat := ip :: match m with
  | .alu op w _ _ b => let (p, l) := b.shows (w / 8) l
    p ++ if (op matches .shl | .shr | .rol) ∧ (b matches .imm _) then [] else l
  | .get n _ b => (b.shows n l).1
  | .cmp _ b => (b.shows 8 l).1
  | .put n .. => [l.headD 0, n, 1]
  | .mul2 .. => 0 :: 0 :: 0 :: l
  | .div2 .. => [0, 0, 0, l.headD 0 / 2 ^ 64, l.headD 0 % 2 ^ 64, l.getD 1 0]
  | .jump (some _) _ => [0, 0, 0, 1 - l.headD 0]
  | .push _ _ r => if r < 32 then [l.headD 0, 8, 1, l.getD 1 0] else [l.headD 0, 16, 1, l.getD 1 0 % 2 ^ 64, l.getD 1 0 / 2 ^ 64]
  | .call (some _) _ => [l.headD 0, 8, 1, l.getD 1 0]
  | .pop .. | .ret (some _) => [l.headD 0, 8, 0]
  | _ => [0, 0, 0]

/-- From related states, with the following instruction at nx = s.ip, the instruction i does what m does. -/
def Does (V : View) (i : Instr) (m : Mop) : Prop :=
  ∀ R s σ (nx : W) t l u, Rel V s σ → Within R s.mem.size → s.ip = nx.toNat → m.run R s s.flag = some (t, l) →
    Moves R m (s.reg V.sp) (t.reg V.sp) →
    ∃ μ τ e, sem (i.seenBy Machine.observer) = some μ ∧ μ.step (fun _ => 0) nx u σ = some (τ, e) ∧ Rel V t τ ∧ t.ip = τ.rip.toNat ∧
      Machine.words e = m.shows σ.rip.toNat l ∧ R.allow (s.reg V.sp) (t.reg V.sp) e = true ∧ V.T.keeps σ τ = true

/-- The first n bytes of w. -/
def spell (w : Nat) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => .ofNat 8 w :: spell (w / 256) n

end Small.Bridge
