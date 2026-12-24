import Refine.OutsideTables.Statement.Pairs
import Refine.Frazil.Statement.Draw
import Refine.Frazil.Statement.List
import Rust.OutsideTables.Funs.Streams
import Rust.OutsideTables.Funs.Forms
/-! # Values, names, streams and weights

Sections 2 and 3 of specs/outside-tables.md. A draw by BelowP or BelowQ has no value if its stream holds too few good strings. -/
noncomputable section
namespace Refine.OutsideTables
open Aeneas Aeneas.Std Aeneas.Std.WP Rust outside_tables Refine.SeedEngine Classical Polynomial
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large (P Fp pointP pBytes unpackP IsP RedP)
open Refine.Frazil (residues Sized deg slotK signed)
open _root_.SeedEngine (lag)

/-! ## Vectors -/
/-- Residues modulo P and elements of K, by place. Sums and products go place by place, and a weight is constant. -/
abbrev Vals := (ℕ → Fp) × (ℕ → K)
def scalar (a : Fp) (b : K) : Vals := (fun _ => a, fun _ => b)
/-- One vector of 49 bits, and then the elements of K. -/
def valBytes (l : Lens) (x : Vals) : Bytes := pBytes ((List.range l.1).map x.1) ++ (List.range l.2).flatMap fun i => kBytes (x.2 i)
def valLen (l : Lens) : ℕ := (l.1 * 49 + 7) / 8 + 32 * l.2
/-- Numbers as residues, by place. -/
def cast {m : ℕ} (l : List ℕ) : ℕ → ZMod m := fun i => l[i]!
/-- The values that the bytes hold, unless they are malformed. -/
def readVals (l : Lens) (b : Bytes) : Option Vals := let n := (l.1 * 49 + 7) / 8
  if b.length = valLen l then (unpackP l.1 (b.take n)).map fun y => (cast y, fun i => kOf ((b.drop (n + 32 * i)).take 32)) else none
/-- The values of a vector, and x holds the values v at its places. -/
def vals (x : Both) : Vals := (cast (nats x.p.val), ((elsK x.k.val).getD · 0))
def Has (l : Lens) (x : Both) (v : Vals) : Prop := nats x.p.val = residues l.1 v.1 ∧ elsK x.k.val = (List.range l.2).map v.2
/-- The values at these places, and zeros after them. -/
def upTo (l : Lens) (v : Vals) : Vals := (fun i => if i < l.1 then v.1 i else 0, fun i => if i < l.2 then v.2 i else 0)
/-- The words hold the first n residues. -/
abbrev Holds {ty : UScalarTy} {m : ℕ} (n : ℕ) (l : List (UScalar ty)) (x : ℕ → ZMod m) : Prop := nats l = residues n x
/-- A pass if c holds, and else the refusal e. -/
def need (c : Prop) (e : seed_engine.Abort) : Except seed_engine.Abort Unit := if c then .ok () else .error e
/-- The sum of values that may be missing. -/
def total {α R : Type} [AddCommMonoid R] (l : List α) (f : α → Option R) : Option R := (l.mapM f).map List.sum

/-! ## The field of P^4 elements, on coefficients -/
/-- Coefficient c of the product modulo X^4 - 31, and coordinate c of f ∘ y. -/
def times4 (a b : ℕ → Fp) (c : ℕ) : Fp :=
  ∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 4, if i + j = c then a i * b j else if i + j = c + 4 then 31 * (a i * b j) else 0
def circ (f y : ℕ → Fp) (c : ℕ) : Fp := if c < 4 then times4 f y c else times4 (fun i => f (4 + i)) y (c - 4)
abbrev Four := AdjoinRoot (X ^ 4 - C 31 : Fp[X])
def inFour (a : ℕ → Fp) : Four := ∑ i ∈ Finset.range 4, AdjoinRoot.of _ (a i) * AdjoinRoot.root _ ^ i

/-! ## Names and streams -/
/-- An item: the name of its batch, its kind (attempt 0, kit 1, coin 2) and its index. -/
structure Item where (rid : Bytes) (kind index : ℕ)
def item (x : view.Name) : Item := ⟨bytes x.rid.val, x.kind.val, x.index.val⟩
def Item.title (x : Item) : Bytes := x.rid ++ le 1 x.kind ++ le 2 x.index
def Item.short (x : Item) : Bytes := x.rid.take 8 ++ le 2 x.index
/-- What a stream serves. -/
inductive Home | hand (x : Item) | enrol (kid : Bytes) (S : ℕ)
def home : streams.Label → Home
  | .Hand x => .hand (item x)
  | .Enrol kid S => .enrol (bytes kid.val) S.val
/-- r_aj(v) under the layer key of a and j. -/
def stream (key : Bytes) (z : Home) (v a j : ℕ) : Tape := match z with
  | .hand x => prf key "frazil-outside/hand" (x.title ++ le 1 v ++ le 1 a ++ le 1 j)
  | .enrol kid S => prf key "frazil-outside/enrol" (kid ++ le 8 S ++ le 1 v ++ le 1 a ++ le 1 j)
/-- n values by BelowP or BelowQ from place i on with the next place, and elements of 32 bytes from place i on. -/
def drawP (t : Tape) (n i : ℕ) : Option ((ℕ → Fp) × ℕ) := (Large.manyBelowP t n i).map fun y => (cast y.1, y.2)
def drawQ (t : Tape) (n i : ℕ) : Option ((ℕ → Fq) × ℕ) := (manyBelowQ t n i).map fun y => (cast y.1, y.2)
def drawK (t : Tape) (i : ℕ) : ℕ → K := fun c => kOf (read t (i + 32 * c) 32)
/-- The streams of a and j for a vector with n residues under the number v.1 and its elements under v.2, and 1,280 residues under 4. -/
def pairOf (key : Bytes) (z : Home) (v : ℕ × ℕ) (a j n : ℕ) : Option Vals :=
  (drawP (stream key z v.1 a j) n 0).map fun y => (y.1, drawK (stream key z v.2 a j) 0)
def longOf (key : Bytes) (z : Home) (a j : ℕ) : Option (ℕ → Fq) := (drawQ (stream key z 4 a j) 1280 0).map (·.1)
/-- The part of a and j in the tokens κ^P, κ⁰ and κ¹ of an attempt. -/
def tokenOf (key : Bytes) (x : Item) (a j : ℕ) : Option Vals :=
  (drawP (stream key (.hand x) 6 a j) 6 0).map fun y => (y.1, fun b => drawK (stream key (.hand x) (7 + b) a j) 0 0)
/-- A MAC of helper a toward j. -/
def mac (key : Bytes) (label : String) (x : Bytes) (a j : ℕ) : Bytes := short key label (x ++ le 1 a ++ le 1 j)
/-- The sum of strings of 32 bytes. -/
def xorAll (l : List Bytes) : Bytes := l.foldl xorBytes (zeros 32)

/-! ## The oracle G -/
section
variable (kid : Bytes) (x : Item) (a : ℕ)
def G (use : String) (input : Bytes) : Tape := oracle use (kid ++ x.title ++ le 1 a ++ input)
def showing (b : ℕ) (κ : K) : Bytes := read (G kid x a (if b = 0 then "frazil-outside/show-0" else "frazil-outside/show-1") (kBytes κ)) 0 32
def commitTo (seed : Bytes) : Bytes := read (G kid x a "frazil-outside/commit" seed) 0 64
def wrapTape (κ : ℕ → Fp) : Tape := G kid x a "frazil-outside/wrap" (valBytes (6, 0) (κ, 0))
def coverTape (κ : ℕ → Fp) (κ₁ : K) : Tape := G kid x a "frazil-outside/cover" (valBytes (6, 1) (κ, fun _ => κ₁))
def coverOf (κ : ℕ → Fp) (κ₁ : K) : Option (ℕ → Fq) := (drawQ (coverTape kid x a κ κ₁) 1280 0).map (·.1)
end

/-! ## Weights -/
/-- L_(a,s) over the senders O, and I_s(a). Modulo P slot s has the point -s. -/
def weightAt (p : Profile) (O : List ℕ) (a s : ℕ) : Vals :=
  scalar (weight pointP (-(s : Fp)) (setOf O) a) (weight (pointE (deg p.inner)) (slotK p.inner s) (setOf O) a)
def indicator (p : Profile) (s a : ℕ) : Vals :=
  scalar (lag (fun t => -(t : Fp)) (slots p) s (pointP a)) (lag (slotK p.inner) (slots p) s (pointE (deg p.inner) a))
/-- The words are the weight w. -/
def IsWeight (r : U64 × seed_engine.k.K) (w : Vals) : Prop := IsP r.1 (w.1 0) ∧ elK r.2 = w.2 0

/-! ## Claims -/
/-- **The field.** These are the products of F_P[X] / (X^4 - 31), a field with P^4 elements, and f ∘ y takes all values if y is not zero. -/
def Field4 : Prop := IsField Four ∧ Nat.card Four = P ^ 4 ∧ (∀ a b, inFour (times4 a b) = inFour a * inFour b) ∧
  (∀ a, inFour a = 0 ↔ ∀ i < 4, a i = 0) ∧ ∀ y, inFour y ≠ 0 → ∀ t : ℕ → Fp, ∃ f, ∀ c < 6, circ f y c = t c

/-- **Vectors** of under 2^32 places. The reading loses nothing. -/
def Vectors : Prop := Words64 → ∀ l : Lens, l.1 < 2 ^ 32 → l.2 < 2 ^ 32 →
  (∀ x x' v, Has l x v → Has l x (vals x) ∧ (Has l x' v → x = x')) ∧ (∀ a, IsLens a l → Both.zeros a ⦃ (Has l · 0) ⦄) ∧
  (∀ x y v v' r w l', Has l x v → Has l' y v' → l'.1 ≤ l.1 → l'.2 ≤ l.2 → IsWeight r w →
    Both.add x y r ⦃ (Has l · (v + upTo l' v' * scalar (w.1 0) (w.2 0))) ⦄) ∧
  ∀ a b : Slice U64, RedP a.val → RedP b.val → 4 ≤ b.val.length →
    (4 ≤ a.val.length → four.times a b ⦃ r => Holds 4 r.val (times4 (cast (nats a.val)) (cast (nats b.val))) ⦄) ∧
    (8 ≤ a.val.length → four.circ a b ⦃ r => Holds 6 r.val (circ (cast (nats a.val)) (cast (nats b.val))) ⦄)

/-- **Names and streams.** A draw returns if its stream holds enough good strings. -/
def Streams : Prop := Words64 →
  (Function.Injective item ∧ ∀ x, view.Name.bytes x ⦃ r => bytes r.val = (item x).title ⦄ ∧ view.Name.short x ⦃ r => bytes r.val = (item x).short ⦄) ∧
  (∀ (key : Array U8 32#usize) z (v : U8) (a j : Usize),
    streams.stream key z v a j ⦃ r => Gives r (stream (bytes key.val) (home z) v.val a.val j.val) 0 ⦄) ∧
  (∀ st t i (add : Bool), Gives st t i →
    (∀ (x : Slice U64) v y, Holds x.val.length x.val v → drawP t x.val.length i = some y →
      streams.mix_p st x add ⦃ st' r => Holds x.val.length r.val (v + signed add y.1) ∧ Gives st' t y.2 ⦄) ∧
    (∀ x : Slice seed_engine.k.K, streams.mix_k st x ⦃ st' r =>
      elsK r.val = (elsK x.val).mapIdx (fun c y => y + drawK t i c) ∧ Gives st' t (i + 32 * x.val.length) ⦄) ∧
    ∀ (x : Slice U32) v y, Holds x.val.length x.val v → drawQ t x.val.length i = some y →
      streams.mix_q st x add ⦃ st' r => Holds x.val.length r.val (v + signed add y.1) ∧ Gives st' t y.2 ⦄) ∧
  (∀ (key : Array U8 32#usize) x (a j : Usize) without (u : Slice U64) (k : Slice seed_engine.k.K) (v y : Vals), Holds 6 u.val v.1 →
    elsK k.val = [v.2 0, v.2 1] → tokenOf (bytes key.val) (item x) a.val j.val = some y → streams.tokens key x (a, j) without u k ⦃ u' k' =>
      Holds 6 u'.val (v + y).1 ∧ elsK k'.val = [(v + y).2 0, (v + y).2 1] ⦄) ∧
  ∀ (key : Array U8 32#usize) s (x : Slice U8) (d : Digest) (a j : Usize), Label s →
    streams.mac key (toStr s) x d a j ⦃ r => bytes r.val = mac (bytes key.val) s (bytes x.val ++ bytes d.val) a.val j.val ⦄

/-- **The values of G.** -/
def Oracles : Prop := Words64 → ∀ (kid : Digest) x (a : Usize), let kid' := bytes kid.val
  (∀ (b : Usize) κ, b.val < 2 → streams.show kid x a b κ ⦃ r => bytes r.val = showing kid' (item x) a.val b.val (elK κ) ⦄) ∧
  (∀ seed : Slice U8, streams.commit kid x a seed ⦃ r => bytes r.val = commitTo kid' (item x) a.val (bytes seed.val) ⦄) ∧
  ∀ (u : Slice U64) κ, Holds 6 u.val κ → streams.wrap kid x a u ⦃ r => Gives r (wrapTape kid' (item x) a.val κ) 0 ⦄ ∧
    ∀ k without, streams.cover kid x a (u, k) without ⦃ r => Gives r (coverTape kid' (item x) a.val κ (elK k)) 0 ⦄

/-- **Weights,** for helpers and slots of a row. -/
def Weights : Prop := Words64 → (∀ (U : U32) (j s : Usize), j.val < 32 → s.val ≤ 32 →
    streams.phi U j s ⦃ r => IsP r (phi pointP (-(s.val : Fp)) U.val j.val) ⦄) ∧
  ∀ p, Row p → ∀ a s : Usize, a.val < p.m.val → s.val < slots p → streams.indicator p s a ⦃ (IsWeight · (indicator p s.val a.val)) ⦄ ∧
    ∀ (U : U32) O, U.val = setOf O → (∀ l ∈ O, l < p.m.val) → streams.weight p U a s ⦃ (IsWeight · (weightAt p O a.val s.val)) ⦄

end Refine.OutsideTables
