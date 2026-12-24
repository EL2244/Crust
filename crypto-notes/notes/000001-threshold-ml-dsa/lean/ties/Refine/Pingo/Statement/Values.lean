import Refine.Glaze.Statement.Values
import Rust.Pingo.Funs
import Pingo.Statement.Protocol
import Pingo.Folding.Statement.Field
/-! # Pingo's values, encodings and streams -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Fips204.Keccak (State keccakP readByte xorBlock)

/-- Words have 64 bits. -/
def Words64 : Prop := System.Platform.numBits = 64
/-- A result of the code stands for a result of the specification. -/
def Res {α β : Type} (R : α → β → Prop) : core.result.Result α Abort → Except Abort β → Prop
  | .Ok a, .ok b => R a b
  | .Err e, .error e' => e = e'
  | _, _ => False
/-- A value, or the refusal of bytes that have not the form of a message. -/
def formed {β : Type} (x : Option β) : Except Abort β := x.elim (.error .Malformed) .ok

/-! ## The field of the check -/

/-- The number that four words hold. -/
def whole (x : field.Fe) : ℕ := Nat.ofDigits (2 ^ 64) (nats x.val)
def Canon (x : field.Fe) : Prop := whole x < prime
def fe (x : field.Fe) : F := whole x
/-- The words are below the prime and hold the element v. -/
def Is (x : field.Fe) (v : F) : Prop := Canon x ∧ fe x = v
def Holds (l : List field.Fe) (v : List F) : Prop := (∀ x ∈ l, Canon x) ∧ l.map fe = v

/-! ## Encodings -/

def putF (x : F) : Bytes := le 32 x.val
def getF (b : Bytes) : Option F := if number b < prime then some (number b) else none
/-- An integer as 16 bytes in two's complement. -/
def put16 (v : ℤ) : Bytes := le 16 (v % 2 ^ 128).toNat
/-- Numbers of the widths w, lowest bits first, with zeros up to a whole byte. -/
def putBits (w x : List ℕ) : Bytes := le ((w.sum + 7) / 8) (∑ i ∈ Finset.range w.length, x[i]! * 2 ^ (w.take i).sum)
def getBits (w : List ℕ) (b : Bytes) : Option (List ℕ) :=
  if b.length = (w.sum + 7) / 8 ∧ number b < 2 ^ w.sum then
    some ((List.range w.length).map fun i => number b / 2 ^ (w.take i).sum % 2 ^ w[i]!) else none
/-- Integers that fit signed fields of the widths w, each moved up by half its range. -/
def putSigned (w : List ℕ) (v : List ℤ) : Bytes := putBits w (List.zipWith (fun n x => (x + 2 ^ (n - 1)).toNat) w v)
def getSigned (w : List ℕ) (b : Bytes) : Option (List ℤ) := (getBits w b).map (List.zipWith (fun n (x : ℕ) => (x : ℤ) - 2 ^ (n - 1)) w)
/-- The widths m + e of masked values of the sizes m. -/
def widths (m : List U8) (e : U32) : List ℕ := (nats m).map (· + e.val)

/-! ## Streams -/

/-- The string s holds the label l. -/
def Named (s : Str) (l : String) : Prop := bytes (show Slice U8 from s).val = label l ∧ label l ≠ [] ∧ (label l).length < 32
/-- An element of the field from 32 bytes of a stream. -/
def drawF (f : Flow) (i : ℕ) : F := Folding.fe (fix 32 (read f i 32))
/-- The stream of a seed, its group and an input. -/
def seeded (l : String) (seed : Bytes) (group : ℕ) (x : Bytes) : Flow := cshake l (seed ++ le 8 group ++ x)
abbrev Lanes := Std.Array U64 4#usize
/-- One of four states that lie side by side. -/
def lane (s : Std.Array Lanes 25#usize) (l : ℕ) : State := Vector.ofFn fun i => ((s.val[i.val]!).val[l]!).bv
/-- x has given the first k blocks of the four streams f. -/
def Ahead (x : stream.Four) (f : ℕ → Flow) (k : ℕ) : Prop := ∀ l < 4, ∃ Z,
  (∀ j, f l j = readByte ((keccakP 24)^[j / 136 + 1] Z) (j % 136)) ∧ lane x.state l = (keccakP 24)^[k] Z
/-- w holds the words of the four streams f from word i on. -/
def WordsOf (w : List Lanes) (f : ℕ → Flow) (i : ℕ) : Prop :=
  ∀ l < 4, ∀ n < w.length, ((w[n]!).val[l]!).val = number (read (f l) (8 * (i + n)) 8)

/-! ## Seeds -/

/-- The places are 1, 2, and so on. -/
def Counts {T : ℕ} (π : Places T F) : Prop := ∀ j, π.x j = (j.val + 1 : ℕ)
/-- A set as a word, one bit for each member. -/
def word {n : ℕ} (U : Finset (Fin n)) : ℕ := ∑ u ∈ U, 2 ^ u.val
/-- w times s are the values phi_U(j) of the sets l, and the sizes of w sum to less than 2^64. -/
def Weighs {T f : ℕ} (π : Places T F) (j : Fin T) (l : List (Sets T f)) (w : List I64) (s : field.Fe) : Prop :=
  (ints w).map (fun x : ℤ => (x : F) * fe s) = l.map (fun U => π.phi U.1 (π.x j)) ∧ Canon s ∧ ((ints w).map Int.natAbs).sum < 2 ^ 64
/-- s holds, for the signer at place j, the seed σ U and the group g U of each set U of f places without j. -/
def IsSeeds {T f : ℕ} (π : Places T F) (s : seeds.Seeds) (j : Fin T) (g : Sets T f → ℕ) (σ : Sets T f → Bytes) : Prop :=
  s.t.val = T ∧ s.f.val = f ∧ s.me.val = j ∧ f < T ∧ T ≤ 17 ∧ ∃ l : List (Sets T f), l.Nodup ∧ (∀ U, U ∈ l ↔ j ∉ U.1) ∧
    nats s.sets.val = l.map (word ·.1) ∧ nats s.groups.val = l.map g ∧ s.seeds.val.map (bytes ·.val) = l.map σ ∧
    Weighs π j l s.weights.val s.unscale

/-- The sizes T and f of the rows. -/
def SizesOfRow (T f : ℕ) : Prop := (T, f) ∈ [(5, 2), (7, 3), (9, 4), (13, 6), (17, 8)]

end Refine.Pingo
