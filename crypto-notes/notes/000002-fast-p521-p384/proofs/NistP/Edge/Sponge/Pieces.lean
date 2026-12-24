import NistP.Edge.Sponge.Lanes
/-! # The shape of shake256_many around its rounds -/
namespace NistP.Edge.Shake
open Words

/-- Two rounds. -/
def inner : Code → Code
  | .scope _ _ _ (.seq _ (.seq _ (.scope _ _ _ (.seq _ (.seq (.seq _ (.loop (.seq _ (.seq _ (.seq _ (.loop (.seq _ c) _)))) _)) _))))) => c
  | _ => .stop

local notation "i32" => Ty.mk 32 true false
local notation "u64" => Ty.mk 64 false true
local notation "u8" => Ty.mk 8 false true

/-- `for (int x = 0; x < n; x++) b` -/
def upTo (x n : Nat) (b : Code) : Code :=
  Code.seq (Code.set x (Code.num 0)) (Code.loop (Code.seq (Code.ite (Code.bin .lt i32 (Code.get x) (Code.num n)) Code.unset Code.brk) b) (Code.set x (Code.bin .add i32 (Code.get x) (Code.num 1))))

def padding (N : Nat) : Code := upTo 7 N <|
  let p := Code.load 8 (Code.step 8 i32 (Code.get 2) (Code.get 7))
  let last := Code.step 1 u64 p (Code.bin .sub u64 (Code.get 5) (Code.num 1))
  Code.seq (Code.fill (Code.step 1 u64 p (Code.get 3)) (Code.num 0) (Code.bin .sub u64 (Code.get 5) (Code.get 3))) <| Code.seq (Code.store 1 (Code.step 1 u64 p (Code.get 3)) (Code.num 31))
    (Code.store 1 last (Code.cast i32 u8 (Code.bin .or i32 (Code.cast u8 i32 (Code.load 1 last)) (Code.num 128))))

def taking (N S : Nat) (S' : Int) : Code := upTo 10 N <|
  let a := Code.step 8 i32 (Code.narrow (Code.step S' i32 (Code.get 4) (Code.get 12)) (Code.num S)) (Code.get 10)
  Code.seq (Code.copy false (Code.get 6) (Code.step 1 u64 (Code.load 8 (Code.step 8 i32 (Code.get 2) (Code.get 10))) (Code.get 9)) (Code.num 136)) <|
    upTo 12 17 (Code.store 8 a (Code.bin .xor u64 (Code.load 8 a) (Code.load 8 (Code.step 8 i32 (Code.get 6) (Code.get 12)))))

def giving (N S : Nat) (S' : Int) (x y : Nat) : Code := upTo x N <|
  Code.seq (upTo y 17 (Code.store 8 (Code.step 8 i32 (Code.get 6) (Code.get y)) (Code.load 8 (Code.step 8 i32 (Code.narrow (Code.step S' i32 (Code.get 4) (Code.get y)) (Code.num S)) (Code.get x)))))
    (Code.copy false (Code.load 8 (Code.step 8 i32 (Code.get 0) (Code.get x))) (Code.get 6) (Code.get 1))

/-- `N` lanes, vectors of `S` bytes, `A` bytes of state. -/
def many (N S : Nat) (S' : Int) (A x y : Nat) (rounds : Code) : Code :=
  Code.scope 4 (Code.num A) S <| Code.seq (Code.fill (Code.get 4) (Code.num 0) (Code.num A)) <|
  Code.seq (Code.set 5 (Code.bin .add u64 (Code.bin .mul u64 (Code.bin .div u64 (Code.get 3) (Code.num 136)) (Code.num 136)) (Code.num 136))) <|
  Code.scope 6 (Code.num 136) 8 <| Code.seq (padding N) <|
  Code.seq (Code.seq (Code.set 9 (Code.num 0)) (Code.loop (Code.seq (Code.ite (Code.bin .lt u64 (Code.get 9) (Code.get 5)) Code.unset Code.brk) (Code.seq (taking N S S') rounds))
    (Code.set 9 (Code.bin .add u64 (Code.get 9) (Code.num 136))))) (giving N S S' x y)

end NistP.Edge.Shake
