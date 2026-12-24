import NistP.GoSmall.Words.ModulusSpecs
import NistP.Cert.Inv.PortableCheck
import NistP.Word.Norm
import NistP.Word.Table
/-! # The functions of modulus.go in parts (lemmas; the check `Parts.ok` compares them with what is read) -/
namespace NistP.GoSmall.Words.Modulus
open Isa NistP.Word Isa.Word NistP.Cert.Inv

def o (p : Op) (a b : Atom) (c : Atom := .c 0) : Stmt := .op p a b c
def k (v : Int) : Atom := .c (BitVec.ofInt 64 v)
def consts (b n : Nat) (v : Int) : List Atom :=
  (List.range 9).map fun i => k (if i + 1 < n then v / 2 ^ (b * i) % 2 ^ b else if i < n then v / 2 ^ (b * i) else 0)

def veil : W := 0x5555555555555555#64
/-- Constants under the alternating-bit mask, and `n` nodes from `s` on with the mask flipped. -/
def covered (l : List Atom) : List Atom := l.map fun a => .c (a.eval (fun _ => 0) ^^^ veil)
def flips (s n : Nat) : List Stmt := (List.range n).map fun i => o .xor (.n (s + i)) (.c veil)

def idFn (n : Nat) : Fn := ⟨n, [], nodesTo 0 n⟩
def compFn (n f g : Nat) : Fn := ⟨n, [.app f (nodesTo 0 n) n, .app g (nodesTo n n) n], nodesTo (2 * n) n⟩
/-- `f` repeated 0 to `m` times, numbered from `b`. -/
def repeats (n f b m : Nat) : Table := some (idFn n) :: (List.range m).map fun i => some (compFn n f (b + i))

def stepFn : Fn := ⟨3, [o .sar (.n 2) (k 63), o .and (.n 1) (k 1), o .sub (k 0) (.n 4), o .and (.n 3) (.n 5), o .sar (.n 1) (k 1),
  o .xor (.n 0) (.n 3), o .and (.n 8) (.n 5), o .sub (.n 7) (.n 9), o .and (.n 10) (.n 6), o .sub (.n 0) (.n 11),
  o .xor (.n 2) (.n 6), o .sub (.n 13) (k 1)], [.n 12, .n 10, .n 14]⟩

def newton (i : Nat) : List Stmt := [o .mul (.n 3) (.n i), o .sub (k 2) (.n (i + 1)), o .mul (.n i) (.n (i + 2))]
def column (i : Nat) (f v : Atom) : List Stmt := [o .shl v (k 31), o .sub f (.n i), o .shl (.n (i + 1)) (k 30), o .mul v (.n 4),
  o .sub (.n (i + 2)) (.n (i + 3)), o .mul (.n (i + 4)) (.n 15), o .shl (.n (i + 5)) (k 32), o .sar (.n (i + 6)) (k 32)]
def groupFn (steps : Nat) : Fn := ⟨3,
  [o .and (.n 0) (k (2 ^ 30 - 1)), o .and (.n 1) (k (2 ^ 30 - 1)), o .mul (k 3) (.n 3), o .xor (.n 5) (k 2)] ++ newton 6 ++ newton 9 ++ newton 12 ++
  [o .shr (.n 3) (k 1), o .add (.n 4) (k (2 ^ 61)), .app steps [.n 16, .n 17, .n 2] 3,
   o .add (.n 18) (k (2 ^ 29)), o .sar (.n 21) (k 30), o .add (.n 19) (k (2 ^ 30)), o .sar (.n 23) (k 31),
   o .mul (k 2) (.n 18), o .add (.n 25) (k 1)] ++ column 27 (.n 26) (.n 22) ++ column 35 (.n 19) (.n 24), [.n 34, .n 22, .n 42, .n 24, .n 20]⟩

def tieFn (f : Nat) (c : W) : Fn := ⟨22, [.app f (nodesTo 0 22 ++ [.c c]) 18], nodesTo 22 18⟩
def viaFn (g n : Nat) : Fn :=
  ⟨22, flips 0 18 ++ [o .sar (.n (22 + (n - 1))) (k 63), o .sar (.n (31 + (n - 1))) (k 63), .app g (nodesTo 22 18 ++ nodesTo 18 4 ++ [.n 40, .n 41]) 22] ++ flips 42 18,
    (List.range 18).map fun i => if i % 9 < n then .n (64 + i) else .c veil⟩

def dot (i a b c d : Nat) : List Stmt := [o .mul (.n a) (.n b), o .mul (.n c) (.n d), o .add (.n i) (.n (i + 1))]
def passFn (group update : Nat) (inv : W) : Fn := ⟨37,
  [o .xor (.n 0) (.c veil), o .xor (.n 9) (.c veil), .app group [.n 37, .n 38, .n 36] 5] ++ dot 44 39 37 40 38 ++ [o .sar (.n 46) (k 30)] ++ dot 48 41 37 42 38 ++
  [o .sar (.n 50) (k 30), .app group [.n 47, .n 51, .n 43] 5] ++ dot 57 52 39 53 41 ++ dot 60 52 40 53 42 ++ dot 63 54 39 55 41 ++ dot 66 54 40 55 42 ++
  [.app update (nodesTo 0 18 ++ [.n 59, .n 62, .n 65, .n 68, k 0]) 18, .app update (nodesTo 18 18 ++ [.n 59, .n 62, .n 65, .n 68, .c inv]) 18],
  nodesTo 69 36 ++ [.n 56]⟩

/-- A pass; then the rest, unless g is zero. -/
def stopFn (pass rest : Nat) : Fn := ⟨37,
  .app pass (nodesTo 0 37) 37 :: flips 46 9 ++ [o .or (.n 74) (.n 75)] ++ (List.range 7).map (fun i => o .or (.n (83 + i)) (.n (76 + i))) ++
  [o .mux (.n 90) (k 1) (k 0), .app rest (nodesTo 37 37) 37] ++ (List.range 37).map (fun i => o .mux (.n 91) (.n (92 + i)) (.n (37 + i))),
  nodesTo 129 37⟩
def stops (pass b m : Nat) : Table := some (idFn 37) :: (List.range m).map fun i => some (stopFn pass (b + i))

def tailFn (p : Shape) (update leave reduce : Nat) (inv : W) : Fn := ⟨18,
  [o .xor (.n 0) (.c veil), o .and (.n 18) (k 2), o .sub (k 1) (.n 19), o .shl (.n 20) (k 54),
   .app update (nodesTo 9 9 ++ covered (consts 60 p.n p.m) ++ [.n 21, k (2 ^ 59), k 0, k 0, .c inv]) 18] ++ flips 22 9 ++
  [.app leave (nodesTo 40 9) 9, .app reduce (nodesTo 49 9) 9], nodesTo 58 9⟩

def inverseFn (p : Shape) (scale enter rest tail : Nat) : Fn := ⟨9,
  .app enter (nodesTo 0 9) 9 :: flips 9 9 ++
  [.app rest (covered (consts 60 p.n (-p.m)) ++ nodesTo 18 9 ++ covered (consts 60 p.n 0) ++ covered (consts 60 p.n (64 * scale % p.m)) ++ [k (-1)]) 37,
   .app tail (nodesTo 27 9 ++ nodesTo 45 9) 9], nodesTo 64 9⟩

def reduceFn (m sub : Nat) : Fn := ⟨9, [.app sub (nodesTo 0 9 ++ consts 64 9 m) 10] ++
  (List.range 9).map (fun i => o .mux (.n 18) (.n i) (.n (9 + i))), nodesTo 19 9⟩
def maskFn (m sub : Nat) : Fn := ⟨9, [.app sub (nodesTo 0 9 ++ consts 64 9 m) 10, o .sub (k 0) (.n 18)] ++
  (List.range 9).flatMap (fun i => [o .xor (.n (9 + i)) (.n i), o .and (.n (20 + 3 * i)) (.n 19), o .xor (.n (9 + i)) (.n (21 + 3 * i))]),
  (List.range 9).map fun i => .n (22 + 3 * i)⟩
def rangeFn (m sub zero : Nat) : Fn := ⟨9, [.app sub (nodesTo 0 9 ++ consts 64 9 m) 10, .app zero (nodesTo 0 9) 1,
  o .xor (.n 19) (k (-1)), o .and (.n 18) (.n 20)], [.n 21]⟩
def zeroFn : Fn := ⟨9, [o .or (.n 0) (.n 1)] ++ (List.range 7).map (fun i => o .or (.n (9 + i)) (.n (2 + i))) ++
  [o .sub (k 0) (.n 16), o .or (.n 16) (.n 17), o .shr (.n 18) (k 63), o .xor (.n 19) (k 1)], [.n 20]⟩
def mulFn (front reduce : Nat) : Fn := ⟨18, [.app front (nodesTo 0 18) 9, .app reduce (nodesTo 18 9) 9], nodesTo 27 9⟩

def unveilFn (leave : Nat) : Fn := ⟨9, flips 0 9 ++ [.app leave (nodesTo 9 9) 9], nodesTo 18 9⟩
def halveFn (add shift : Nat) : Fn := ⟨18, [o .and (.n 0) (k 1), o .sub (k 0) (.n 18)] ++ (List.range 9).map (fun i => o .and (.n (9 + i)) (.n 19)) ++
  [.app add (nodesTo 0 9 ++ nodesTo 20 9) 9, .app shift (nodesTo 29 9) 9], nodesTo 38 9⟩

/-- Function `i` of the table is `g`, when the functions `l` are inlined. -/
def isFn (T : Table) (l : List Nat) (i : Nat) (g : Fn) : Bool :=
  match T[i]?.join with
  | some f => sameFn (pickTable l.contains T 0) 32 f g
  | none => false

/-- The numbers of the functions for one modulus. -/
structure Parts where
  (p : Shape) (scale passes bits : Nat) (inv : W)
  (zero sub group set enter leave exact mod update range reduce tail pass inverse early rests stopping : Nat)

/-- The words above the limbs in use come out as 0. -/
def clears (n : Nat) (f : Fn) : Bool :=
  f.wf && f.nIn == 24 && f.outs.length == 22 && (List.range 9).all fun i => i < n || f.outs[i]? == some (.c 0) && f.outs[9 + i]? == some (.c 0)

def Parts.ok (q : Parts) (T : Table) : Bool :=
  let inner := q.pass :: q.tail :: q.leave :: q.set :: q.enter :: (List.range (q.passes + 1)).flatMap fun i => [q.rests + i, q.stopping + i]
  sameFn (pickTable [q.update, q.exact].contains T 0) 1 (tieFn q.update 0) (viaFn q.exact q.p.n) &&
  sameFn (pickTable [q.update, q.mod].contains T 0) 1 (tieFn q.update q.inv) (viaFn q.mod q.p.n) &&
  isFn T [] q.range (rangeFn q.p.m q.sub q.zero) && isFn T [] q.reduce (maskFn q.p.m q.sub) &&
  isFn T [] q.tail (tailFn q.p q.update q.leave q.reduce q.inv) && isFn T [] q.pass (passFn q.group q.update q.inv) &&
  isFn T inner q.inverse (inverseFn q.p q.scale q.enter (q.rests + q.passes) q.tail) &&
  isFn T inner q.early (inverseFn q.p q.scale q.enter (q.stopping + q.passes) q.tail) &&
  (T.drop q.rests).take (q.passes + 1) == repeats 37 q.pass q.rests q.passes &&
  (T.drop q.stopping).take (q.passes + 1) == stops q.pass q.stopping q.passes

end NistP.GoSmall.Words.Modulus
