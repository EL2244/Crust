import Faest.Spec.Prob
/-! # The ideal cipher as a finite distribution of functions -/
namespace Selection
open Faest
open Faest.Prog hiding pure bind
variable {κ n : Nat} {O : Sig} {α : Type}

structure Cipher (κ n : Nat) where
  (enc dec : BitVec κ → BitVec n → BitVec n)

def Cipher.Valid (E : Cipher κ n) : Prop := ∀ k x, E.dec k (E.enc k x) = x ∧ E.enc k (E.dec k x) = x

/-- A uniform ordering: each element is inserted at a uniform position. -/
def shuffle : List α → Prog Sig.empty (List α)
  | [] => pure []
  | a :: l => do
    let r ← shuffle l
    .unif l.length fun i => pure (r.insertIdx i a)

/-- One ordering of all blocks for each key. -/
def idealCipher (κ n : Nat) : Prog Sig.empty (Cipher κ n) := do
  let T ← vec (shuffle ((List.range (2 ^ n)).map (BitVec.ofNat n))) (2 ^ κ)
  pure { enc k x := (T.getD k.toNat []).getD x.toNat 0
         dec k y := .ofNat n ((T.getD k.toNat []).idxOf y) }

/-- The mean over the cipher. -/
def icm (f : Cipher κ n → Rat) : Rat := (idealCipher κ n).expect f

/-! ## Calls -/

/-- Key, input and output. -/
structure Call (κ n : Nat) where
  key : BitVec κ
  inp : BitVec n
  out : BitVec n
  deriving DecidableEq

def Cipher.Holds (E : Cipher κ n) (H : List (Call κ n)) : Prop := ∀ c ∈ H, E.enc c.key c.inp = c.out

def Call.clash (c c' : Call κ n) : Bool := c.key == c'.key && (c.inp == c'.inp || c.out == c'.out)

/-- A call of `H` clashes with another call of `H` or with a call of `Q`. -/
def clashes : (H Q : List (Call κ n)) → Bool
  | [], _ => false
  | c :: H, Q => (H ++ Q).any c.clash || clashes H Q

/-! ## A cipher among other functions -/

inductive CipherQ (κ n : Nat) where
  | enc (k : BitVec κ) (x : BitVec n)
  | dec (k : BitVec κ) (y : BitVec n)

def Cipher.answer (E : Cipher κ n) : CipherQ κ n → BitVec n
  | .enc k x => E.enc k x
  | .dec k y => E.dec k y

def CipherQ.call : CipherQ κ n → (answer : BitVec n) → Call κ n
  | .enc k x, y => ⟨k, x, y⟩
  | .dec k y, x => ⟨k, x, y⟩

/-- Some queries of `O` are calls of a cipher. The others have answers that do not depend on it. -/
structure CipherIn (O : Sig) (κ n : Nat) where
  asks : O.Q → Option (CipherQ κ n)
  block : (q : O.Q) → O.R q → BitVec n
  /-- all functions, if the cipher is `E` -/
  fns : Cipher κ n → (q : O.Q) → O.R q
  block_fns : ∀ E q c, asks q = some c → block q (fns E q) = E.answer c
  fns_congr : ∀ E E' q, (asks q).map E.answer = (asks q).map E'.answer → fns E q = fns E' q

/-- Run a program with the given functions. -/
def withFns (f : (q : O.Q) → O.R q) (p : Prog O α) : Prog Sig.empty α := p.lift fun q => .pure (f q)

/-- A program without oracles, in any interface. -/
def coinsOnly (p : Prog Sig.empty α) : Prog O α := p.lift fun (q : Empty) => nomatch q

/-- Record the calls of the cipher, the newest first. -/
def CipherIn.logged (C : CipherIn O κ n) (p : Prog O α) : Prog O (α × List (Call κ n)) :=
  p.simulate (fun q log => .query q fun a => pure (a, ((C.asks q).map (·.call (C.block q a))).toList ++ log)) []

open Classical in
/-- The probability of the output `a`. -/
noncomputable def mass (p : Prog Sig.empty α) (a : α) : Rat := p.expect fun x => if x = a then 1 else 0

def SameLaw (p q : Prog Sig.empty α) : Prop := ∀ g, p.expect g = q.expect g

/-! ## Statements -/

/-- The distribution is uniform on the families of permutations. -/
def CipherUniform : Prop := ∀ κ n (E E' : Cipher κ n),
  (E.Valid ↔ 0 < mass (idealCipher κ n) E) ∧
  (E.Valid → E'.Valid → mass (idealCipher κ n) E = mass (idealCipher κ n) E')

open Classical in
/-- For any program that names a list of calls: a run in which they do not clash is at most `2 ^ (n |H|)` times as
likely as the same run with a cipher for which they hold. -/
def FreshCalls : Prop := ∀ (O : Sig) κ n (C : CipherIn O κ n) (α : Type) (p : Prog O α) (H : α → List (Call κ n))
  (g : α → Rat), (∀ a, 0 ≤ g a) →
  icm (fun E => (withFns (C.fns E) (C.logged p)).expect fun (a, Q) => if clashes (H a) Q then 0 else g a) ≤
  icm (fun E => (withFns (C.fns E) p).expect fun a => if E.Holds (H a) then 2 ^ (n * (H a).length) * g a else 0)

end Selection
