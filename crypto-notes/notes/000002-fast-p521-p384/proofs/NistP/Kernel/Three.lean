import NistP.Kernel.Either
namespace NistP.Word.Lanes
open Isa Isa.Sym

/-! ## Lanes with logic of three operands -/

def Shape.notL (S : Shape) (X : Nat) : Nat := S.xorL X (S.const ones)

/-- The function of two operands with these values at 00, 01, 10, 11. -/
def Shape.twoL (S : Shape) (b0 b1 b2 b3 : Bool) (X Y : Nat) : Nat :=
  match b0, b1, b2, b3 with
  | false, false, false, false => S.const 0
  | true, false, false, false => S.notL (S.orL X Y)
  | false, true, false, false => S.andL (S.notL X) Y
  | true, true, false, false => S.notL X
  | false, false, true, false => S.andL X (S.notL Y)
  | true, false, true, false => S.notL Y
  | false, true, true, false => S.xorL X Y
  | true, true, true, false => S.notL (S.andL X Y)
  | false, false, false, true => S.andL X Y
  | true, false, false, true => S.notL (S.xorL X Y)
  | false, true, false, true => Y
  | true, true, false, true => S.orL (S.notL X) Y
  | false, false, true, true => X
  | true, false, true, true => S.orL X (S.notL Y)
  | false, true, true, true => S.orL X Y
  | true, true, true, true => S.const ones

def Shape.ternL (S : Shape) (t X Y Z : Nat) : Nat :=
  force (S.twoL (t.testBit 1) (t.testBit 3) (t.testBit 5) (t.testBit 7) X Y) fun A =>
  force (S.twoL (t.testBit 0) (t.testBit 2) (t.testBit 4) (t.testBit 6) X Y) fun B =>
  force (S.notL Z) fun C => force (S.andL Z A) fun D => force (S.andL C B) fun E => S.orL D E

def three (S : Shape) (ev : Ev) (t : Nat) (x y z : Atom) (need : Nat) (M : Memo) : Nat × Memo :=
  match ev x need M with
  | (X, M) => match ev y need M with
    | (Y, M) => match ev z need M with
      | (Z, M) => force (S.ternL t X Y Z) fun R => (R, M)

def stmtT (S : Shape) (ev : Ev) (i need : Nat) (M : Memo) : Stmt → Nat × Memo
  | .op (.tern t) x y z => keep i need (three S ev t x y z need M)
  | s => stmtL S ev i need M s

def nodeT (S : Shape) (P : Prep) (bits : List Bits) (vals : Trie Nat) (ev : Ev) (i need : Nat) (M : Memo) : Nat × Memo :=
  bif Nat.blt i P.nIn then force (inputL S bits vals i) fun X => keep i ones (X, M) else
  match P.stmts.get i with
  | some s => stmtT S ev i need M s
  | none => (S.unknown, M)

def stepT (S : Shape) (P : Prep) (bits : List Bits) (vals : Trie Nat) (ev : Ev) : Ev
  | .c v, _, M => force (S.const v.toNat) fun X => (X, M)
  | .n i, need, M =>
    match M.get i with
    | some (nd, X) => bif Nat.beq (need &&& nd) need then (X, M) else nodeT S P bits vals ev i (need ||| nd) M
    | none => nodeT S P bits vals ev i need M

def evT (S : Shape) (P : Prep) (bits : List Bits) (vals : Trie Nat) : Nat → Ev
  | 0 => fun _ _ M => (S.unknown, M)
  | d + 1 => fun a need M => stepT S P bits vals (evT S P bits vals d) a need M

/-- As `constLanes`. -/
def constT (F : Prep) (bits : List Bits) (outs : List Nat) (P : Nat → List W → Bool) : Bool :=
  let n := 2 ^ bitsLen bits
  let S := Shape.of 0 n
  let l := (allL (evT S F bits (Trie.ofList (List.range n)) depth) (outs.map F.out) .nil).1
  bits.all (fun s => Nat.ble s.len 64) && allBelow (fun c => (constsAt S c l).any (P c)) n

/-- Shifts with the sign and extensions of the sign, as bits. -/
def signBits : Stmt → Stmt
  | .op .sar a b c => signCopies (.op .sar a b c)
  | .op (.sext 8) a _ _ => .cat (⟨a, 0, 8⟩ :: List.replicate 56 ⟨a, 7, 1⟩)
  | s => s

def unsign (f : Fn) : Fn := ⟨f.nIn, f.body.map signBits, f.outs⟩

end NistP.Word.Lanes
