import Small.Ir
import Small.Call
import Processor.Tr
/-! Value numbers: which variables and which locations hold the same value. 0: unknown; 4 c + 1: the constant c; 4 c + 2: the frame
pointer + c; 4 c + 3: the address of the image + c; other multiples of 4: some value. Locations: 0 to 63 registers, 64 + j the word j
of the next frame, 96 + j the word j of this frame. -/
open MlDsa MlDsa.Processor
namespace Small
open Ir

/-- Evaluates n before k reads it (for the kernel). -/
def force {α : Type} (n : Nat) (k : Nat → α) : α := Nat.casesOn n (k 0) fun m => k (Nat.succ m)
theorem force_eq {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := by cases n <;> rfl
def fget (m i : Nat) : Nat := Nat.mod (Nat.shiftRight m (Nat.mul 72 i)) (2 ^ 72)
def fset (m i v : Nat) : Nat := Nat.xor m (Nat.shiftLeft (Nat.xor (fget m i) v) (Nat.mul 72 i))

/-- Numbers of variables, of locations, and the next free number. -/
structure Num where
  (A B n : Nat)
/-- The target, gap and frame of the function that is checked, and the registers that it may write, as bits. -/
structure Fr where
  T : Target
  (gap frame mask : Nat)
def maskOf (T : Target) : Nat :=
  (T.free ++ T.own).foldl (fun m r => if r = T.sp ∨ r = T.fp ∨ r = 30 ∨ 64 ≤ r then m else m ||| 2 ^ r) 0
variable (F : Fr) (E : Num)

def tagged (k : Nat) : Bool := !Nat.beq (Nat.mod k 4) 0
def Num.opd : Opd → Nat | .var x => fget E.A x | .lit c => if c < 2 ^ 64 then 4 * c + 1 else 0
def Num.reg (r : Nat) : Nat := if r = F.T.fp then 2 else if r < 64 then fget E.B r else 0
/-- The offset from the frame pointer of an address without index whose base points into the frame. -/
def Num.off (a : Adr) : Nat := E.reg F a.base / 4 + a.disp
def Num.slot (a : Adr) : Option Nat :=
  let d := E.off F a
  if E.reg F a.base % 4 = 2 ∧ a.index = none ∧ d % 8 = 0 then
    (if d + 8 ≤ F.gap then some (96 + d / 8) else if F.frame ≤ d ∧ d < F.frame + 256 then some (64 + (d - F.frame) / 8) else none)
  else none
/-- Register d may be written; wide: with 128 bits. -/
def Fr.okd (d : Nat) (wide : Bool) : Bool := Nat.beq (Nat.mod (Nat.shiftRight F.mask d) 2) 1 && (wide == Nat.ble 32 d)
def same (j k : Nat) : Bool := Nat.beq j k && !Nat.beq k 0
def Num.isReg (r : Nat) (o : Opd) : Bool := same (E.reg F r) (E.opd o)
/-- The low n bytes of the operand are those of o. -/
def Num.isSrc (n : Nat) (s : Src) (o : Opd) : Bool :=
  match s with
  | .reg r => E.isReg F r o
  | .imm v => let k := E.opd o; k % 4 == 1 && k / 4 % 2 ^ (8 * n) == v % 2 ^ (8 * n)
  | .mem a => match E.slot F a with | some l => n ≤ 8 && same (fget E.B l) (E.opd o) | none => false
def Num.isAdr (a : Adr) (r : Ref) : Bool :=
  let j := E.reg F a.base
  let k := r.base.elim 2 (fget E.A)
  let i := r.index.elim 1 (fget E.A)
  let near (e d : Nat) : Bool := e < 2 ^ 32 && ((same j k && e == d) || (tagged j && j + 4 * e == k + 4 * d))
  match a.index with
  | some u =>
    if E.reg F u % 4 = 1 ∧ i % 4 = 1 then near (a.disp + (E.reg F u / 4) <<< a.shift) (r.disp + (i / 4) <<< r.shift)
    else r.index.isSome && same (E.reg F u) i && a.shift == r.shift && near a.disp r.disp
  | none => i % 4 == 1 && near a.disp (r.disp + (i / 4) <<< r.shift)
def Num.setA (x k : Nat) : Num := { E with A := fset E.A x k }
def Num.setB (l k : Nat) : Num := { E with B := fset E.B l k }
/-- Variable x and register d get a new value. -/
def Num.new (x d : Nat) : Num := ⟨fset E.A x E.n, fset E.B d E.n, E.n + 4⟩
def Num.now {α : Type} (k : Num → α) : α := force E.A fun a => force E.B fun b => force E.n fun n => k ⟨a, b, n⟩
/-- The word of the frame that an operand reads. -/
def Num.offs : Src → List Nat | .mem a => [E.off F a] | _ => []

/-- A word of this frame holds the value of register r, which therefore has 64 bits. -/
def Num.stored (r : Nat) : Bool := (List.range' 96 (F.gap / 8)).any fun l => same (fget E.B l) (E.reg F r)

/-- An instruction at pc' - its length that moves known values: the new numbers, and the offsets in the frame that it touches. -/
def Num.free (pc' : Nat) : Mop → Option (Num × List Nat)
  | .get n d (.imm v) => if F.okd d false ∧ n ≤ 8 then some (E.setB d (4 * (v % 2 ^ (8 * n)) + 1), []) else none
  | .get n d (.reg r) =>
    if ((r < 32 ∨ E.stored F r) ∧ n = 8 ∧ (F.okd d false ∨ F.okd d true)) ∨ (n = 16 ∧ F.okd d true) then some (E.setB d (E.reg F r), []) else none
  | .get n d (.mem a) => do let l ← E.slot F a; guard (n = 8 ∧ (F.okd d false ∨ F.okd d true)); pure (E.setB d (fget E.B l), [E.off F a])
  | .put n a r => do let l ← E.slot F a; guard (n = 8 ∧ r < 32); pure (E.setB l (E.reg F r), [E.off F a])
  | .movk d v s => let k := E.reg F d
    let y := k / 4 % 2 ^ s + v * 2 ^ s + k / 4 / 2 ^ (s + 16) * 2 ^ (s + 16)
    if F.okd d false ∧ k % 4 = 1 ∧ y < 2 ^ 64 then some (E.setB d (4 * y + 1), []) else none
  | .lea d a => let k := E.reg F a.base
    if F.okd d false ∧ tagged k ∧ a.index = none ∧ k / 4 + a.disp < 2 ^ 32 then some (E.setB d (k + 4 * a.disp), []) else none
  | .near d off => if F.okd d false ∧ (pc' + off) % 2 ^ 64 < 2 ^ 32 then some (E.setB d (4 * ((pc' + off) % 2 ^ 64) + 3), []) else none
  | .alu .xor w d a (.reg b) => if F.okd d false ∧ a = b ∧ (w = 32 ∨ w = 64) then some (E.setB d 1, []) else none
  | .vec .xor _ d a (.reg b) => if F.okd d true ∧ a = b then some (E.setB d 1, []) else none
  | _ => none

def Ir.Ins.dst : Ins → Option Nat
  | .mov d _ | .alu _ _ d .. | .low _ d _ | .set _ d .. | .sel d .. | .lea d _ | .tab d _ | .get _ d _ | .vec _ _ d .. | .dup _ d _ => some d
  | .put .. => none
/-- The number of the result of an instruction that has no code: known, or 0. -/
def Num.fold : Ins → Nat
  | .mov _ a => E.opd a
  | .tab _ off => if off < 2 ^ 32 then 4 * off + 3 else 0
  | .lea _ r =>
    let k := r.base.elim 2 (fget E.A)
    if r.index = none ∧ r.disp = 0 then k else if r.index = none ∧ tagged k ∧ k / 4 + r.disp < 2 ^ 32 then k + 4 * r.disp else 0
  | .alu op w _ a b =>
    let (j, k) := (E.opd a, E.opd b)
    if j % 4 = 1 ∧ k % 4 = 1 ∧ w ≤ 64 then 4 * op.eval w (j / 4 % 2 ^ w) (k / 4 % 2 ^ w) + 1 else 0
  | .low n _ a => let k := fget E.A a; if k % 4 = 1 then 4 * (k / 4 % 2 ^ (8 * n)) + 1 else 0
  | _ => 0

def commutes : Alu → Bool | .add | .mul | .and | .or | .xor => true | _ => false
def Cond.neg : Cond → Cond | .lt => .ge | .ge => .lt | .eq => .ne | .ne => .eq | .le => .gt | .gt => .le
def Cond.swap : Cond → Cond | .lt => .gt | .gt => .lt | .le => .ge | .ge => .le | c => c
/-- cmp u s compares a with b under c; the result is the condition on the flags. -/
def Num.isCmp (u : Nat) (s : Src) (c : Cond) (a b : Opd) : Option Cond :=
  if u < 32 ∧ E.isReg F u a ∧ E.isSrc F 8 s b then some c else if u < 32 ∧ E.isReg F u b ∧ E.isSrc F 8 s a then some c.swap else none
/-- The address is a + b. -/
def Num.isSum (r : Adr) (a b : Opd) : Bool :=
  E.isReg F r.base a && match r.index with
    | none => E.isSrc F 8 (.imm r.disp) b
    | some u => r.shift == 0 && r.disp == 0 && E.isReg F u b
/-- The first operations of the list carry out the instruction: the new numbers, and for each operation the offsets in the frame that it reads. The
last one shows the words of the instruction. -/
def Num.real : Ins → List Mop → Option (Num × List (List Nat))
  | .alu op w d a b, .alu op' w' e u s :: _ =>
    if op = op' ∧ w = w' ∧ (w = 32 ∨ w = 64) ∧ F.okd e false ∧ ((E.isReg F u a ∧ E.isSrc F (w / 8) s b) ∨
      (commutes op ∧ !loud w op ∧ E.isReg F u b ∧ E.isSrc F (w / 8) s a)) then some (E.new d e, [E.offs F s]) else none
  | .alu .add 64 d a b, .lea e r :: _ =>
    if F.okd e false ∧ (E.isSum F r a b ∨ E.isSum F r b a) then some (E.new d e, [[]]) else none
  | .alu .sub 64 d a b, .lea e r :: _ =>
    if F.okd e false ∧ E.isReg F r.base a ∧ r.index = none ∧ r.disp ≤ 2 ^ 64 ∧ E.isSrc F 8 (.imm (2 ^ 64 - r.disp)) b then
      some (E.new d e, [[]]) else none
  | .alu .mulh 64 d a b, .mul2 hi lo u :: _ =>
    if F.okd hi false ∧ F.okd lo false ∧ hi ≠ lo ∧ u < 32 ∧ E.isReg F lo a ∧ E.isReg F u b then some ((E.setB lo 0).new d hi, [[]]) else none
  | .alu .div 64 d a b, .div2 hi lo u :: _ =>
    if F.okd hi false ∧ F.okd lo false ∧ hi ≠ lo ∧ u < 32 ∧ E.reg F hi = 1 ∧ E.isReg F lo a ∧ E.isReg F u b then
      some ((E.setB hi 0).new d lo, [[]]) else none
  | .low n d a, .get n' e s :: _ => if n = n' ∧ n ≤ 8 ∧ F.okd e false ∧ E.isSrc F n s (.var a) then some (E.new d e, [E.offs F s]) else none
  | .set c d a b, .cmp u s :: .setb c' e :: .get 1 e' (.reg e'') :: _ =>
    if E.isCmp F u s c a b = some c' ∧ F.okd e false ∧ e' = e ∧ e'' = e then some (E.new d e, [E.offs F s, [], []]) else none
  | .set c d a b, .cmp u s :: .pick c' e (.imm 1) (.imm 0) :: _ =>
    if E.isCmp F u s c a b = some c' ∧ F.okd e false then some (E.new d e, [E.offs F s, []]) else none
  | .sel d c a b, .cmp u (.imm 0) :: .pick c' e (.reg p) (.reg q) :: _ =>
    if u < 32 ∧ E.isReg F u (.var c) ∧ F.okd e false ∧ ((c' = .ne ∧ E.isReg F p a ∧ E.isReg F q b) ∨ (c' = .eq ∧ E.isReg F p b ∧ E.isReg F q a))
    then some (E.new d e, [[], []]) else none
  | .lea d r, .lea e a :: _ => if F.okd e false ∧ E.isAdr F a r then some (E.new d e, [[]]) else none
  | .get n d r, .get n' e (.mem a) :: _ =>
    if n = n' ∧ E.isAdr F a r ∧ ((n ≤ 8 ∧ F.okd e false) ∨ (n ≤ 16 ∧ F.okd e true)) then some (E.new d e, [[]]) else none
  | .put n r o, .put n' a u :: _ => if n = n' ∧ E.isAdr F a r ∧ E.isReg F u o then some (E, [[]]) else none
  | .vec op w d a (.lit k), .vec op' w' e u (.imm k') :: _ =>
    if op = op' ∧ w = w' ∧ k = k' ∧ k < w ∧ F.okd e true ∧ E.isReg F u (.var a) then some (E.new d e, [[]]) else none
  | .vec op w d a (.var b), .vec op' w' e u (.reg v) :: _ =>
    if op = op' ∧ w = w' ∧ F.okd e true ∧ ((E.isReg F u (.var a) ∧ E.isReg F v (.var b)) ∨
      (commutes op ∧ E.isReg F u (.var b) ∧ E.isReg F v (.var a))) then some (E.new d e, [[]]) else none
  | .dup w d a, .dup w' e u :: _ => if w = w' ∧ F.okd e true ∧ E.isReg F u (.var a) then some (E.new d e, [[]]) else none
  | _, _ => none

end Small
