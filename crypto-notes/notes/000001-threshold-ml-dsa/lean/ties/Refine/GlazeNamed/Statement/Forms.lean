import Refine.Glaze.Statement.Listed
import Refine.Glaze.Statement.Apart
import Glaze.Centred.Streams.Statement
import Mathlib.Probability.ProductMeasure
/-! # The game's values as the bytes and lists of the code

Refine.Glaze carries the bound for one plain row. This folder carries the bound for a key with a list of rows, files and names. Its model is a copy of the
first one under the same names, so no module imports both. This folder imports the parts of Refine.Glaze that do not rest on that model, such as Listed, Apart and Past, and repeats the rest that it needs. It takes the first step and the step to the crate's proof bytes: the other steps of
Refine.Glaze (one table of bytes, masks of 80 bits, whole streams, the crate's steering, translated calls, reasons, the hedge and a relayed
signature) are not shown for lists. Read Refine.Glaze.Statement.Steps and Glaze.Centred.Streams.Statement first, then Forms, Programs, Carried, Written, Watched, Argument, Recoded, InBytes, Own and Installed. -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Rust glaze Classical MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Mat)
open Common.KeyOnly (Public)
open Fips204 (R Rq)
open Mldsa (read intProduct)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

abbrev Game := Glaze.Game.Setting
variable {G : Game}

def field : Score ≃+* F := ZMod.ringEquivCongr (by norm_num [Moulin.P])
def four (x : Glaze.Game.Four) : Four := fun j => field (x j)
def ext (x : Glaze.Game.Ext) : F3 := Moulin.coords.symm fun j => field (x j)
def coin (x : Glaze.Game.Coin) : Coin := ⟨field x.1, four x.2.1, ext x.2.2.1, Fin.cons (ext x.2.2.2.1) fun j => ext (x.2.2.2.2 j)⟩
def str {n : ℕ} (x : Fin n → Fin 256) : Bytes := List.ofFn x
def chal (c : Chal) : R := .ofFn c
/-- The bits of a cell, and cells as numbers. The game writes a cell of 10 bits doubled. -/
def width (ten : Bool) : ℕ := if ten then 10 else 11
def padList (ten : Bool) (x : Pad 11) : List ℕ := List.ofFn fun i => if ten then (x i).val / 2 else (x i).val
def padded (B : Order G) (x : ℕ → Pad 11) : Bytes := pack (width B.rules.ten) (List.ofFn fun k : Fin B.K => padList B.rules.ten (x k)).flatten
/-- A steering name: the number of the row in one byte, and the digest. -/
def nameBytes (x : Named.Sn) : Bytes := le 1 x.1 ++ str x.2
/-- The polynomials y, laid flat, are the pair. -/
def Flat (y : List R) (v : Pair) : Prop :=
  (∀ i, v.1 i = (y[i.val / 256]!)[i.val % 256]!) ∧ ∀ i, v.2 i = (y[5 + i.val / 256]!)[i.val % 256]!
/-- A value for each member of S, in order. -/
def across {α : Type} (S : Finset (Party G.ρ)) (f : Party G.ρ → α) : List α := ((List.finRange _).filter (· ∈ S)).map f
/-- The parties that have a value, with it, in order. -/
def given {α : Type} (l : Party G.ρ → Option α) : List (ℕ × α) := (List.finRange _).filterMap fun j => (l j).map (j.val, ·)
def fn {n : ℕ} (x : List ℤ) : Fin n → ℤ := fun e => x[e.val]!
def pairOf (y : List R) : Pair := (fun i => (y[i.val / 256]!)[i.val % 256]!, fun i => (y[5 + i.val / 256]!)[i.val % 256]!)
def polys (x : Pair) : List R := .ofFn fun j : Fin 11 => .ofFn (Spec.poly (Spec.flat x) j)
/-- The values at the listed places, with zero where the function has none, and a table row by row. -/
def _root_.Refine.Glaze.Argument.listed {P : Spot → Prop} (x : {c // P c} → Score) (places : List Argument.Place) : List F :=
  places.map fun p => if h : P (spot (16 * p.1 + p.2)) then x ⟨_, h⟩ else 0
def _root_.Refine.Glaze.Argument.flat {α : Type} {m n : ℕ} (x : Fin m → Fin n → α) : List α := (List.ofFn fun i => List.ofFn (x i)).flatten

/-- Streams of uniform bytes. -/
def flows : Measure Flow := Measure.infinitePi fun _ => (Common.unif (Fin 256) : PMF _).toMeasure
/-- The sampler S reads forward, and on such a stream it ends with a value, read by view, that has the distribution p. -/
def HasLaw {α β : Type} (S : Flow → ℕ → Option (α × ℕ)) (view : α → β) (p : PMF β) : Prop :=
  Local S ∧ ∀ i b, flows {f | ∃ y ∈ S f i, view y.1 = b} = p b

/-- The values of a leaf, as the prover takes them. -/
def before (x : Leaf) : Before := ⟨List.ofFn x.1.a, List.ofFn x.1.κ, x.1.j.val, x.1.j'.val, field x.2.1, List.ofFn (four x.2.2)⟩
/-- The statement of the argument for a claim of the game, with the block's commitment and the opened leaf. -/
def statement (Γ : Setting) (r : Root G) (s : FullClaim G) (block : Bytes) (values : List F) : Input where
  party := two r.2.1
  content := str s.ct
  attempt := s.n
  challenge := List.ofFn s.c
  rotation := (List.ofFn fun i => List.ofFn (s.w.rounded i)).flatten
  shifts := [s.w.shift.val, s.w.shift'.val]
  low := Γ.low
  high := Γ.high
  lambda := List.ofFn (four s.lam)
  sent := field s.o
  links := List.ofFn (four s.link)
  b := Γ.b.toNat
  halfB2 := Γ.halfB2
  m0 := Γ.m0.toNat
  context := context (str r.1) r.2.1 (s.n / Γ.perBlock)
  block := block
  opened := values
/-- The call c of the code carries the input x of the game, for the pool id of the set S with the order B. -/
def Carries (id : B32) (S : Finset (Party G.ρ)) (B : Order G) : In₂ G → Call → Prop
  | .pool2 id' l, .echo m => id' = id ∧ m = (across S fun j => str (l j).1 ++ str (l j).2.1 ++ str (l j).2.2).flatten
  | .pool3 id' x, .toss m | .pool5 id' x, .check m _ => id' = id ∧ m = (across S fun j => str (x j)).flatten
  | .pool4 id' l, .link m => id' = id ∧ m = putFours ((List.range (m.length / 24)).map fun n => four (l n))
  | .pool6 id' x, .settle m => id' = id ∧ m = (across S fun j => str (x j)).flatten
  | .pool7 id' x, .ready m => id' = id ∧ m = (across S fun j => putF3 (ext (x j).1) ++ str (x j).2).flatten
  | .commit id' b, .commit m _ => m = str id' ++ two b
  | .reveal id' b cms sums, .reveal m M => m = str id' ++ two b ++ le 4 M.length ++ M ++ (across S fun j => str (cms j)).flatten ++ padded B sums
  | .score id' b x, .score m _ => m = str id' ++ two b ++ (across S fun j => str (x j)).flatten
  | .prove id' b k os, .prove m _ => m = str id' ++ two b ++ two k ++ putF (across S fun j => field (os j))
  | _, _ => False
/-- The rotation r has the signs and vectors of the words ω. -/
def Turns (r : Rot) (ω : Fin 257 → Fin 129 → Spec.Words) : Prop := ∀ t : Fin 257, Spec.sign ω t = r.signs[t.val]! ∧
  r.vectors[t.val]!.length = 257 - t.val ∧
  ∀ n : Fin 257, Spec.mirror ω t n = if t.val ≤ n.val then (r.vectors[t.val]!)[n.val - t.val]! else 0
/-- The matrix of transforms A has the coefficients of the game's matrix. -/
def SameMatrix (A : Vector (Vector Rq 5) 6) (k : Public) : Prop := ∀ r s x, (Fips204.intt (A[r])[s])[x] = k.1.2 r s x

end Refine.Glaze.Play
