import RecursiveGate.KeyedBlake3Xof
import LedgerRules.ByteBridge
/-! The honest log, executable: all calls of a tree, each found under its tag or among the listed calls E. find is advice. -/
namespace RecursiveGate
open CompiledCircuits TowerField Leaf LedgerRules.ChainCircuits
abbrev Us := Array UInt64
structure Cx where
  (t lf : UInt64)
  (k p q : W4)
deriving DecidableEq
def Cx.lo (u : Cx) : W4 := ByteBridge.cmp u.t u.lf u.k u.p u.q
def Cx.cu (u : Cx) : Cu := (u.t.toBitVec, u.lf.toBitVec, encW u.k, encW u.p, encW u.q)
def ofCu (u : Cu) : Cx := ⟨⟨u.1⟩, ⟨u.2.1⟩, decW u.2.2.1, decW u.2.2.2.1, decW u.2.2.2.2⟩
def g4 (m : Us) (o : Nat) : W4 := ⟨m.getD o 0, m.getD (o + 1) 0, m.getD (o + 2) 0, m.getD (o + 3) 0⟩
def ml (m : Us) : List K := m.toList.map (·.toBitVec)
def bkX (m : Us) (b : Nat) (v : W4) : Cx := ⟨0, ByteBridge.lf (lfk b m.size).1 (lfk b m.size).2, v, g4 m (8 * b), g4 m (8 * b + 4)⟩
/-- call j of a message of one chunk -/
def chX (k : W4) (m : Us) : Nat → Cx
  | 0 => bkX m 0 k
  | j + 1 => bkX m (j + 1) (chX k m j).lo
def hsX (k : W4) (m : Us) : W4 := (chX k m ((m.size - 1) / 8)).lo
def two (a b : W4) : Us := #[a.a, a.b, a.c, a.d, b.a, b.b, b.c, b.d]
/-- a tree: strata, depth, keys by height (31 the root), leaves in chunks of 2^m -/
structure Tr where
  (t d m : Nat)
  k : Nat → W4
  ch : Nat → Array Us
namespace Tr
variable (T : Tr)
def L (X : Nat) : Us := (T.ch (X / 2 ^ T.m)).getD (X % 2 ^ T.m) #[]
def ms : Nat → Nat → Us
  | 0, x => T.L x
  | h + 1, x => two (hsX (T.k h) (ms h (2 * x))) (hsX (T.k h) (ms h (2 * x + 1)))
end Tr
def tag (τ h x : Nat) : Nat := 16 * (x + 2 ^ 28 * (h + 256 * (τ + 1)))
/-- the call under an index -/
def cf (F : Nat → Tr) (E : Array Cx) (i : Nat) : Option Cx := if i < 2 ^ 40 then E[i]? else let T := F (i / 2 ^ 40 - 1); let h := i / 2 ^ 32 % 256; some (chX (T.k h) (T.ms h (i / 16 % 2 ^ 28)) (i % 16))
/-- The calls of the honest log -/
def Calls (F : Nat → Tr) (E : Array Cx) (find : UInt64 → Nat) (u : Cu) : Prop := cf F E (find (ofCu u).lo.a) = some (ofCu u)
variable (E : Array Cx) (find : UInt64 → Nat) (key : W4)
def inE (u : Cx) : Bool := let j := find u.lo.a; j < 2 ^ 40 && E[j]? = some u
def goX (i : Nat) (k : W4) (m : Us) : Nat → W4 × Bool
  | 0 => let u := bkX m 0 k; let y := u.lo; (y, find y.a = i || inE E find u)
  | j + 1 => let v := goX i k m j; let u := bkX m (j + 1) v.1; let y := u.lo; (y, v.2 && (find y.a = i + (j + 1) || inE E find u))
def hX (i : Nat) (k : W4) (m : Us) : W4 × Bool := let y := goX E find i k m ((m.size - 1) / 8); (y.1, y.2 && 0 < m.size && m.size ≤ 128)
variable (τ : Nat) (T : Tr)
def lvX (c : Nat) : Array (W4 × Bool) := let a := T.ch c; let k := T.k 0; (Array.range (2 ^ T.m)).map fun y => hX E find (tag τ 0 (y + 2 ^ T.m * c)) k (a.getD y #[])
def sub (D : Nat → W4 × Bool) : Nat → Nat → W4 × Bool
  | 0, x => D x
  | h + 1, x => let a := sub D h (2 * x); let b := sub D h (2 * x + 1); let y := hX E find (tag τ (h + 1) x) (T.k (h + 1)) (two a.1 b.1); (y.1, a.2 && b.2 && y.2)
def fc : Cf := fun t l k p q => (encW (ByteBridge.cmp ⟨t⟩ ⟨l⟩ (decW k) (decW p) (decW q)), k)
/-- all calls of a message are listed -/
def msgOk (k : Dg) (m : List K) : Bool := let y := top fc k m; m.length ≤ 2048 && (y.1 :: y.2).all fun u => inE E find (ofCu u)
def par {α} (n : Nat) (f : Nat → α) : Array α := ((Array.range n).map fun x => Task.spawn fun _ => f x).map (·.get)
/-- the tree is whole and has the root r -/
def treeOk (r : Dg) : Bool := let A := par ((T.t * 2 ^ T.d - 1) / 2 ^ T.m + 1) (lvX E find τ T)
  let S := par (2 * T.t) (sub E find τ T (fun X => (A.getD (X / 2 ^ T.m) #[]).getD (X % 2 ^ T.m) (.z, false)) (T.d - 1)); let m := S.toList.flatMap fun y => (encW y.1).l
  0 < T.d && T.d ≤ 20 && T.t ≤ 256 && S.all (·.2) && msgOk E find (encW (T.k 31)) m && (xof fc (encW (T.k 31)) m 0).1 = r
end RecursiveGate
