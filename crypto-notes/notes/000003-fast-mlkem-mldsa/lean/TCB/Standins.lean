import NistP.Edge.Core
/-!
# Stand-ins for routines that write addresses or copy memory

The theorems about assembly treat addresses as integers. In the memory model of C, the routines `aim`, `hint_c`, `verify_c` and
`edge_copy` are modelled by these functions.
-/
namespace PQ.Top
open NistP.Edge

def u64 : Ty := ⟨64, false, true⟩
def calling (f : String) (l : List Code) : Code := .call (.fn f) (l.foldr .arg .nil)

/-- Word n of the first argument is set to the third argument plus `step` times offset n of the second. -/
def addresses (τ step : Nat) : Code :=
  (List.range τ).foldr (fun n => .seq (.store 8 (.step 8 u64 (.get 0) (.num n))
    (.step step u64 (.get 2) (.load 2 (.step 2 u64 (.get 1) (.num n)))))) .unset

/-- During `c`, a local object at variable x holds the second and third arguments, which are pointers, and its size gives the number i of the stand-in. So what the
external function that `c` calls returns can depend on the routine and on all its arguments. -/
def noting (i x : Nat) (c : Code) : Code :=
  let pointer (j : Nat) : Code := .step 1 u64 (.get j) (.num 0)
  .scope x (.num (16 + i)) 8 (.seq (.store 8 (.get x) (pointer 1)) (.seq (.store 8 (.step 8 u64 (.get x) (.num 1)) (pointer 2)) c))

def aim (i τ : Nat) : Func := ⟨3, 4, .seq (noting i 3 (calling "spoil" [.get 0, .get 1, .num 512])) (addresses τ 1)⟩
def hintC (i τ : Nat) : Func :=
  ⟨4, 5, .seq (noting i 4 (calling "spoil" [.get 0, .get 1, .num 1600, .get 3])) (addresses τ 2)⟩
def verifyC (i : Nat) : Func :=
  ⟨5, 6, .seq (noting i 5 (calling "verify_c" [.get 0, .get 3, .get 4])) (.store 8 (.step 8 u64 (.get 0) (.num 128)) (.get 2))⟩

/-- `edge_copy` copies at least 32 bytes; the first 32 bytes of the destination do not overlap the source. -/
def copying : Func := ⟨3, 3, .ite (.bin .lt u64 (.get 2) (.num 32)) .stop
  (.seq (.apart (.get 0) (.num 32) (.get 1) (.get 2)) (.copy true (.get 0) (.get 1) (.get 2)))⟩

inductive Kind where
  | copy (a64 : Bool) | aim (τ : Nat) | hintC (τ : Nat) | verifyC

def Kind.func (i : Nat) : Kind → Func
  | .copy _ => copying
  | .aim τ => Top.aim i τ
  | .hintC τ => Top.hintC i τ
  | .verifyC => Top.verifyC i

def kinds : List (String × Kind) :=
  ("fastpq_edge_copy_avx2", .copy false) :: ("fastpq_edge_copy_neon", .copy true) ::
  ["avx2", "avx512y", "avx512", "neon", "wide"].flatMap fun target => [("44", 39), ("65", 49), ("87", 60)].flatMap fun x =>
    [("fastpq_dsa_aim" ++ x.1 ++ "_" ++ target, .aim x.2), ("fastpq_dsa_hint_c" ++ x.1 ++ "_" ++ target, .hintC x.2),
     ("fastpq_dsa_verify_c" ++ x.1 ++ "_" ++ target, .verifyC)]

def standins : List (String × Func) := kinds.zipIdx.map fun e => (e.1.1, e.1.2.func e.2)

def linked (P : Program) : Program := { P with funcs := standins ++ P.funcs }

def names (f : String) : Code → Bool
  | .fn g => f == g
  | .set _ a | .cast _ _ a | .load _ a | .alloca a | .ret a => names f a
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .store _ a b | .scope _ a _ b | .seq a b | .loop a b | .call a b | .arg a b =>
    names f a || names f b
  | .copy _ a b c | .fill a b c | .ite a b c => names f a || names f b || names f c
  | .apart a b c d => names f a || names f b || names f c || names f d
  | _ => false

/-- The stand-ins that the program refers to. -/
def called (P : Program) : List (String × Kind) := kinds.filter fun e => P.funcs.any (names e.1 ·.2.body)

/-- Names to which the claims give a meaning of their own. -/
def reserved : List String := ["spoil", "verify_c", "memcmp"]

/-- The program defines no reserved name and no stand-in, calls neither `spoil` nor `verify_c`, and has no function pointer in its data. -/
def Separate (P : Program) : Prop :=
  (∀ F ∈ P.funcs, F.1 ∉ reserved ++ kinds.map (·.1) ∧ names "spoil" F.2.body = false ∧ names "verify_c" F.2.body = false) ∧
    ∀ d ∈ P.data, ∀ n f, .val n (.fn f) ∉ d.2

end PQ.Top
