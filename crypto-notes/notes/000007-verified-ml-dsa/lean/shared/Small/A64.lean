import Small.Bridge.Rel
/-! AArch64 instructions as operations. Registers 0 to 30: x0 to x30; 31: sp; 32 to 63: v0 to v31. sp moves by multiples of 16 only; x18
and v8 to v15 are not used. -/
namespace Small.A64
open Bridge
open Isa.A64 (Ins Addr Arr width)

def cond : Isa.A64.Cond → Option Cond
  | .eq => some .eq | .ne => some .ne | .cs => some .ge | .cc => some .lt | .hi => some .gt | .ls => some .le | _ => none
def logic : Isa.A64.Logic → Alu | .and => .and | .orr => .or | .eor => .xor
/-- A general register; or zero; or sp; a vector register. -/
def x (r : Nat) : Option Nat := if r < 31 ∧ r ≠ 18 then some r else none
def xz (r : Nat) : Option Src := if r = 31 then some (.imm 0) else (x r).map .reg
def xs (r : Nat) : Option Nat := if r = 32 then some 31 else x r
def q (r : Nat) : Option Nat := if r < 32 ∧ r / 8 ≠ 1 then some (32 + r) else none
def address : Addr → Option Adr
  | .off n (.ofNat k) => do if k < 2 ^ 64 then some ⟨← xs n, none, 0, k⟩ else none
  | .idx n m .uxtx k => do if k ≤ 4 then some ⟨← xs n, some (← x m), k, 0⟩ else none
  | _ => none
def size (n : Nat) : Bool := n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8
/-- The width of the lanes that fill 128 bits. -/
def lane (r : Arr) : Option Nat := if size (r.esize / 8) ∧ r.esize % 8 = 0 ∧ r.esize * r.count = 128 then some r.esize else none

/-- Instructions that name no address of code. -/
def plain : Ins → Option Mop
  | .nop => some (.jump none 0)
  | .ret => some (.ret none)
  | .br true n => do some (.call none (.reg (← x n)))
  | .addsub true true true 31 n (.imm k) => do some (.cmp (← x n) (.imm k.toNat))
  | .addsub true true true 31 n (.reg m .lsl 0) => do some (.cmp (← x n) (← xz m))
  | .addsub false false true 32 32 (.imm k) => if k.toNat % 16 = 0 then some (.lea 31 ⟨31, none, 0, k.toNat⟩) else none
  | .addsub sub false true d n (.imm k) => do some (.lea (← x d) ⟨← x n, none, 0, if sub then (2 ^ 64 - k.toNat) % 2 ^ 64 else k.toNat⟩)
  | .addsub sub false false d n (.imm k) => do
    if k.toNat < 2 ^ 32 then some (.alu (if sub then .sub else .add) 32 (← x d) (← x n) (.imm k.toNat)) else none
  | .addsub false false true d n (.reg m .lsl k) => do if k < 64 then some (.lea (← x d) ⟨← x n, some (← x m), k, 0⟩) else none
  | .addsub sub false sf d n (.reg m .lsl 0) => do some (.alu (if sub then .sub else .add) (width sf) (← x d) (← x n) (← xz m))
  | .logic .orr false false sf d 31 (.reg m .lsl 0) => do some (.get (width sf / 8) (← x d) (← xz m))
  | .logic .orr false true sf d 31 (.reg m .lsl 0) => do some (.alu .xor (width sf) (← x d) (← x m) (.imm (2 ^ 64 - 1)))
  | .logic op false false sf d n (.reg m .lsl 0) => do some (.alu (logic op) (width sf) (← x d) (← x n) (← xz m))
  | .logic op false false sf d n (.imm k) => do
    if k.toNat < 2 ^ width sf then some (.alu (logic op) (width sf) (← x d) (← x n) (.imm k.toNat)) else none
  | .movw op sf d k h => do
    if k < 2 ^ 16 ∧ 16 * h < width sf then
      match op with
      | .movz => some (.get (width sf / 8) (← x d) (.imm (k <<< (16 * h))))
      | .movn => some (.get (width sf / 8) (← x d) (.imm (2 ^ 64 - 1 - k <<< (16 * h))))
      | .movk => if sf then some (.movk (← x d) k (16 * h)) else none
    else none
  | .bitfield .ubfm sf d n a b => do
    if width sf ≤ a then none
    else if b + 1 = width sf then some (.alu .shr (width sf) (← x d) (← x n) (.imm a))
    else if b + 1 = a then some (.alu .shl (width sf) (← x d) (← x n) (.imm (width sf - a)))
    else if a = 0 ∧ (b = 7 ∨ b = 15) then some (.get ((b + 1) / 8) (← x d) (.reg (← x n))) else none
  | .extr sf d n m k => do if n = m ∧ k < width sf then some (.alu .rol (width sf) (← x d) (← x n) (.imm (width sf - k))) else none
  | .udiv sf d n m => do some (.alu .div (width sf) (← x d) (← x n) (← xz m))
  | .shiftv .lsl sf d n m => do some (.alu .shl (width sf) (← x d) (← x n) (.reg (← x m)))
  | .shiftv .lsr sf d n m => do some (.alu .shr (width sf) (← x d) (← x n) (.reg (← x m)))
  | .madd false sf d n m 31 => do some (.alu .mul (width sf) (← x d) (← x n) (← xz m))
  | .mulh false d n m => do some (.alu .mulh 64 (← x d) (← x n) (← xz m))
  | .csel .csel true d n m c => do some (.pick (← cond c) (← x d) (← xz n) (← xz m))
  | .csel .csinc _ d 31 31 c => do some (.pick (← cond c.invert) (← x d) (.imm 1) (.imm 0))
  | .st 8 t (.pre 32 (-16)) => do some (.push 31 16 (← x t))
  | .vstr 16 t (.pre 32 (-16)) => do some (.push 31 16 (← q t))
  | .ld 8 false true t (.post 32 16) => do some (.pop 31 16 (← x t))
  | .ld n false sf t a => do if size n ∧ (n = 8 → sf) then some (.get n (← x t) (.mem (← address a))) else none
  | .st n t a => do if size n then some (.put n (← address a) (← x t)) else none
  | .vldr 16 t a => do some (.get 16 (← q t) (.mem (← address a)))
  | .vstr 16 t a => do some (.put 16 (← address a) (← q t))
  | .v3 .add r d n m => do some (.vec .add (← lane r) (← q d) (← q n) (.reg (← q m)))
  | .v3 .sub r d n m => do some (.vec .sub (← lane r) (← q d) (← q n) (.reg (← q m)))
  | .v3 .mul ⟨16, 8⟩ d n m => do some (.vec .mul 16 (← q d) (← q n) (.reg (← q m)))
  | .v3 .and ⟨8, 16⟩ d n m => do some (.vec .and 64 (← q d) (← q n) (.reg (← q m)))
  | .v3 .eor ⟨8, 16⟩ d n m => do some (.vec .xor 64 (← q d) (← q n) (.reg (← q m)))
  | .v3 .orr ⟨8, 16⟩ d n m => do
    if n = m then some (.get 16 (← q d) (.reg (← q n))) else some (.vec .or 64 (← q d) (← q n) (.reg (← q m)))
  | .dupGen r d n => do some (.dup (← lane r) (← q d) (← x n))
  | .vshift .shl false r d n k => do if k < r.esize then some (.vec .shl (← lane r) (← q d) (← q n) (.imm k)) else none
  | .vshift .ushr false r d n k => do if 0 < k ∧ k < r.esize then some (.vec .shr (← lane r) (← q d) (← q n) (.imm k)) else none
  | .vldr n t a => do if n = 1 ∨ n = 2 ∨ n = 4 then some (.get n (← q t) (.mem (← address a))) else none
  | .umov 64 d n 0 => do some (.get 8 (← x d) (.reg (← q n)))
  | _ => none

/-- Instructions that name the address at the distance o from the next instruction. -/
def relative (o : Nat) : Ins → Option Mop
  | .b => some (.jump none o)
  | .bl => some (.call none (.imm o))
  | .bcond c => do some (.jump (← cond c) o)
  | _ => none
def near (o : Nat) : Ins → Option Mop
  | .adr d => do some (.near (← x d) o)
  | _ => none

/-- The operation that the instruction does, if there is one. -/
def of (i : Isa.Core.Instr) : Option Mop :=
  match i.mn, i.mask with
  | .a j, 0 =>
    match i.ops with
    | [] => plain j
    | [.rel o] => relative o.toNat j
    | [.mem { base := none, index := none, sym := none, disp := o, rel := true, .. }] => near o.toNat j
    | _ => none
  | _, _ => none

def operation (w : Nat) : Option Mop := (Isa.A64.decode (.ofNat 32 w)).bind fun i => if Machine.plain i w then of i else none
def target : Target :=
  ⟨fun w => (operation w).map (·, 4), 4, 31, 28, false, List.range 8,
    List.range 18 ++ [30] ++ List.range' 32 8 ++ List.range' 48 16, List.range' 19 9⟩

end Small.A64
