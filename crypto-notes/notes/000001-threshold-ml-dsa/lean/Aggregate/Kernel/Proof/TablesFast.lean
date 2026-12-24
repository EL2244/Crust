import Aggregate.Circuit.Statement.Fidelity.StackMeaning
import Aggregate.Kernel.Proof.RowsFast
open Aggregate.Circuit.Rounds Aggregate.Iop.Inner.Tables

namespace Aggregate.Iop.Fidelity.Kernel

open Aggregate.Iop.Fidelity.Stack Aggregate.Iop.Inner Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot.Each

structure Plan where
  cols : (R j h r : ℕ) → List ℕ
  dead : (R j h : ℕ) → Bool

noncomputable section

def blocksK (l : List ℕ) : List (ℕ × ℕ) :=
  @List.rec _ (fun _ => List (ℕ × ℕ)) [] (fun y _ r => lit y fun y =>
    putK (Nat.shiftRight y 6) (Nat.shiftLeft 1 (Nat.mul 256 (Nat.land y 63))) r) l

variable (D : Dat) (P : Plan)

def rowW (R g sh : ℕ) (l : List ℕ) : Bool :=
  @List.rec _ (fun _ => Bool)
    (cond (Nat.beq (Nat.land (Nat.shiftRight (unionK D R g) sh) 65535) 0) true
      (sweepK D nmul sh (partK D R g) []))
    (fun y l _ => sweepK D nmul sh (partK D R g) (blocksK (y :: l))) l

def below (t : ℕ → Bool) (n : ℕ) : Bool := @Nat.rec (fun _ => Bool) true (fun i r => cond (t i) r false) n

def groupW (R j h : ℕ) : Bool :=
  lit (Nat.add (Nat.mul 4 j) h) fun g => cond (P.dead R j h) (Nat.beq (unionK D R g) 0)
    (below (fun r => lit (Nat.mul 16 r) fun sh => rowW D R g sh (P.cols R j h r)) 16)

def blockW (R : ℕ) : Bool := below (fun j => below (groupW D P R j) 2) 4

def spanW (a n : ℕ) : Bool := below (fun i => lit (Nat.add a i) (blockW D P)) n

def decT (n : ℕ) : Circ.Term :=
  lit (Nat.land (Nat.shiftRight n 1) 2047) fun r => lit (Nat.land (Nat.shiftRight n 12) 1048575) fun w =>
    lit (Nat.land (Nat.shiftRight n 32) 18446744073709551615) fun m =>
      cond (Nat.beq (Nat.land n 1) 0) (.rot w (BitVec.ofNat 64 m) r) (.spread w r (BitVec.ofNat 64 m))

def decTs (k : ℕ) : ℕ → List Circ.Term :=
  @Nat.rec (fun _ => ℕ → List Circ.Term) (fun _ => []) (fun _ ih n =>
    lit (Nat.land n 79228162514264337593543950335) fun a => lit (Nat.shiftRight n 96) fun m => decT a :: ih m) k

def exOf (t : NT) (count h R : ℕ) : WordExpr :=
  lit (Nat.add (Nat.mul 2 R) h) fun i => lit (cond (Nat.ble count i) 0 (getK t i)) fun n =>
    lit (Nat.land n 18446744073709551615) fun k => lit (Nat.land (Nat.shiftRight n 64) 255) fun l =>
      lit (Nat.shiftRight n 72) fun m => ⟨decTs l m, BitVec.ofNat 64 k⟩

def eqT : Circ.Term → Circ.Term → Bool
  | .rot w m r, .rot w' m' r' => Nat.beq w w' && Nat.beq m.toNat m'.toNat && Nat.beq r r'
  | .spread w r m, .spread w' r' m' => Nat.beq w w' && Nat.beq m.toNat m'.toNat && Nat.beq r r'
  | _, _ => false

def eqTs : List Circ.Term → List Circ.Term → Bool
  | [], [] => true
  | a :: l, b :: m => eqT a b && eqTs l m
  | _, _ => false

def eqE (a b : WordExpr) : Bool := eqTs a.terms b.terms && Nat.beq a.konst.toNat b.konst.toNat

def rowExpr (o : Option GenRow) (k : ℕ) : WordExpr :=
  match o with
  | some r => [r.a1, r.b1, r.c1, r.a2, r.b2, r.c2].getD k (kc 0)
  | none => kc 0

def walkE (e : ℕ → ℕ → WordExpr) : ℕ → ℕ → List GenRow → Bool
  | 0, _, _ => true
  | n + 1, g, l => cond (below (fun k => lit (Nat.add (Nat.mul 8 g) k) fun R => eqE (rowExpr l.head? k) (e 0 R)) 8)
      (lit (Nat.succ g) fun g => walkE e n g l.tail) false

def unitsE (c : CCirc) (e : ℕ → ℕ → WordExpr) : Bool := below (fun R => eqE (exprAt c 1 R) (e 1 R)) 8192

def plan8 (e : ℕ → ℕ → WordExpr) : Plan where
  cols R j h r := lit (Nat.add r (Nat.mul 16 j)) fun b =>
    ((e h R).terms.filterMap (source b)).filter (· < 2 ^ 19)
  dead R _ h := (e h R).terms.isEmpty

def plan9 (e : ℕ → ℕ → WordExpr) : Plan where
  cols R j h r := lit (Nat.add r (Nat.mul 16 j)) fun b =>
    cond (Nat.testBit (e h R).konst.toNat b) [0] []
  dead R _ h := Nat.beq (e h R).konst.toNat 0

def under (B : ℕ) (g : ℕ → ℕ) (o : Option ℕ) : List ℕ :=
  @Option.rec _ (fun _ => List ℕ) [] (fun a => lit a fun a => cond (Nat.ble B a) [] [g a]) o

def lenAt (lens i : ℕ) : ℕ := Nat.land (Nat.shiftRight lens (Nat.mul 6 i)) 63

def plan10 (cells : ℕ → List ℕ) (mc lmc B lens : ℕ) : Plan where
  cols R _ h r := lit (Nat.add (Nat.add (Nat.mul 32 R) (Nat.mul 16 h)) r) fun x =>
    lit (Nat.add mc (Nat.mod x (Nat.pow 2 lmc))) fun ρ => lit (Nat.div x (Nat.pow 2 lmc)) fun k =>
      under B (fun c => Nat.add (Nat.mul 4 (Nat.add (Nat.mod c 16) (Nat.mul 32 (Nat.div c 64))))
        (Nat.mod (Nat.div c 16) 4)) (cells ρ)[k]?
  dead R j h := cond (Nat.beq j 0) (lit (Nat.add (Nat.mul 2 R) h) fun u =>
    cond (Nat.ble (Nat.pow 2 (Nat.succ lmc)) u) true
      (Nat.ble (lenAt lens (Nat.mod u (Nat.pow 2 (Nat.sub lmc 4)))) (Nat.div u (Nat.pow 2 (Nat.sub lmc 4))))) true

def lensOk (cells : ℕ → List ℕ) (mc lmc lens : ℕ) : Bool :=
  below (fun i => lit (Nat.add mc i) fun ρ => Nat.ble (cells ρ).length (lenAt lens (Nat.div i 16))) (Nat.pow 2 lmc)

def noSlot : Cell → Bool
  | .scal [] => true
  | _ => false

def planCell (cell : ℕ → Cell) (slot : Cell → ℕ → Option ℕ) (C B : ℕ) (g : ℕ → ℕ) : Plan where
  cols R j _ r := lit (Nat.add j (Nat.mul 4 R)) fun c => under B g (slot (cell c) r)
  dead R j h := cond (Nat.beq h 0)
    (lit (Nat.add j (Nat.mul 4 R)) fun c => cond (Nat.ble C c) true (noSlot (cell c))) true

def move11 (lm c : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mod (Nat.div c (Nat.pow 2 lm)) 8) (Nat.mul 8 (Nat.mod c (Nat.pow 2 lm))))
    (Nat.mul (Nat.pow 2 (Nat.add lm 3)) (Nat.div c (Nat.pow 2 (Nat.add lm 3))))

def plan13 : Plan where
  cols R j _ r := lit (Nat.add (Nat.add r (Nat.mul 16 j)) (Nat.mul 64 R)) fun x => under 512 id (omegaAt x)
  dead R _ h := cond (Nat.beq h 0) (Nat.ble 32 R) true

end

end Aggregate.Iop.Fidelity.Kernel
