import NistP.SmallBase.Words.ModulusSpecs
import NistP.Cert.Inv.PortableCheck
import NistP.Word.Norm
import NistP.Word.Table
/-! # Arithmetic on numbers, in parts -/
namespace NistP.SmallBase.Words.Modulus
open Isa NistP.Word Isa.Word NistP.Cert.Inv

def o (p : Op) (a b : Atom) (c : Atom := .c 0) : Stmt := .op p a b c
def k (v : Int) : Atom := .c (BitVec.ofInt 64 v)
def consts (b n : Nat) (v : Int) : List Atom :=
  (List.range 9).map fun i => k (if i + 1 < n then v / 2 ^ (b * i) % 2 ^ b else if i < n then v / 2 ^ (b * i) else 0)

def idFn (n : Nat) : Fn := ⟨n, [], nodesTo 0 n⟩
def stepFn : Fn := ⟨3, [o .sar (.n 2) (k 63), o .and (.n 1) (k 1), o .sub (k 0) (.n 4), o .and (.n 3) (.n 5), o .sar (.n 1) (k 1),
  o .xor (.n 0) (.n 3), o .and (.n 8) (.n 5), o .sub (.n 7) (.n 9), o .and (.n 10) (.n 6), o .sub (.n 0) (.n 11),
  o .xor (.n 2) (.n 6), o .sub (.n 13) (k 1)], [.n 12, .n 10, .n 14]⟩

def newton (i : Nat) : List Stmt := [o .mul (.n 3) (.n i), o .sub (k 2) (.n (i + 1)), o .mul (.n i) (.n (i + 2))]
def maskFn (m sub : Nat) : Fn := ⟨9, [.app sub (nodesTo 0 9 ++ consts 64 9 m) 10, o .sub (k 0) (.n 18)] ++
  (List.range 9).flatMap (fun i => [o .xor (.n (9 + i)) (.n i), o .and (.n (20 + 3 * i)) (.n 19), o .xor (.n (9 + i)) (.n (21 + 3 * i))]),
  (List.range 9).map fun i => .n (22 + 3 * i)⟩
def mulFn (front reduce : Nat) : Fn := ⟨18, [.app front (nodesTo 0 18) 9, .app reduce (nodesTo 18 9) 9], nodesTo 27 9⟩

end NistP.SmallBase.Words.Modulus
