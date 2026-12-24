import Selection.Spec.Counting
/-! # Sampling the cipher lazily from given values (the step in `simulators:gen` that concerns the cipher) -/
namespace Selection
open Faest
open Faest.Prog hiding pure bind
variable {κ n : Nat} {O : Sig} {α : Type}

/-- The answer that an entry of the table gives, if it concerns the query. -/
def CipherQ.known : CipherQ κ n → Call κ n → Option (BitVec n)
  | .enc k x, c => if c.key = k ∧ c.inp = x then some c.out else none
  | .dec k y, c => if c.key = k ∧ c.out = y then some c.inp else none

/-- The answer that an entry of the table excludes. -/
def CipherQ.excludes : CipherQ κ n → Call κ n → (answer : BitVec n) → Bool
  | .enc k _, c, y => c.key == k && c.out == y
  | .dec k _, c, x => c.key == k && c.inp == x

/-- Answer from the table, or uniformly among the blocks that the table leaves. -/
def lazyCall (q : CipherQ κ n) (table : List (Call κ n)) : Prog Sig.empty (BitVec n × List (Call κ n)) :=
  match table.findSome? q.known with
  | some a => pure (a, table)
  | none =>
    let free := ((List.range (2 ^ n)).map (BitVec.ofNat n)).filter fun a => !table.any (q.excludes · a)
    .unif (free.length - 1) fun i => pure (free.getD i 0, q.call (free.getD i 0) :: table)

def Cipher.const (a : BitVec n) : Cipher κ n := ⟨fun _ _ => a, fun _ _ => a⟩

/-- Run a program with a lazily sampled cipher. -/
def CipherIn.lazily (C : CipherIn O κ n) (p : Prog O α) (table : List (Call κ n)) : Prog Sig.empty α := do
  let answer (q : O.Q) (t : List (Call κ n)) : Prog Sig.empty (O.R q × List (Call κ n)) :=
    match C.asks q with
    | some c => do let (a, t) ← lazyCall c t; pure (C.fns (.const a) q, t)
    | none => pure (C.fns (.const 0) q, t)
  pure (← p.simulate answer table).1

open Classical in
/-- Lazy sampling gives the law of the run, given that the table holds. -/
def LazySampling : Prop := ∀ (O : Sig) κ n (C : CipherIn O κ n) (α : Type) (p : Prog O α) (g : α → Rat)
  (table : List (Call κ n)), clashes table [] = false →
  0 < pr (idealCipher κ n) (·.Holds table) ∧
  icm (fun E => if E.Holds table then (withFns (C.fns E) p).expect g else 0) =
    pr (idealCipher κ n) (·.Holds table) * (C.lazily p table).expect g

abbrev Streams (n m len : Nat) := Vector (Vector (BitVec n) len) m

/-- The cipher in counter mode under each key. -/
def Cipher.streams {m : Nat} (E : Cipher κ n) (keys : Vector (BitVec κ) m) (len : Nat) : Streams n m len :=
  keys.map fun k => .ofFn fun b => E.enc k (.ofNat n b)

/-- The calls that give these streams. -/
def streamCalls {m len : Nat} (keys : Vector (BitVec κ) m) (s : Streams n m len) : List (Call κ n) :=
  (List.finRange m).flatMap fun j => (List.finRange len).map fun (b : Fin len) => ⟨keys[j], .ofNat n b, s[j][b]⟩

/-- A game that starts from the streams of the cipher, against one that starts from uniform blocks and gives up if
the calls clash. -/
def UniformStreams : Prop := ∀ (O : Sig) κ n (C : CipherIn O κ n) (m len : Nat), len ≤ 2 ^ n →
  ∀ (keys : Vector (BitVec κ) m) (rest : Streams n m len → Prog O Bool), keys.toList.Nodup →
  (1 - m * choose len 2 / 2 ^ n) * icm (fun E => (withFns (C.fns E) (rest (E.streams keys len))).prob) ≤
    Prog.prob do
      let s ← vec (vec (bits n) len) m
      if clashes (streamCalls keys s) [] then pure false else C.lazily (rest s) (streamCalls keys s)

end Selection
