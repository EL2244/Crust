import Refine.Frazil.Statement.Draw
import Refine.Frazil.Statement.Sources
import Refine.SeedEngine.Statement.Gr
import Refine.SeedEngine.Proof.Gr.Base
import Refine.SeedEngine.Proof.Keys.Members
import Rust.Std.Spec
/-! # Readings and invariants of the draw -/
noncomputable section
namespace Refine.Frazil.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.Mldsa (read)

/-- Entry i as a number, and pairs of numbers end to end. -/
abbrev nth {ty : UScalarTy} (l : List (UScalar ty)) (i : ℕ) : ℕ := (nats l)[i]!
def flat (l : List (Array U32 2#usize)) : List U32 := l.flatMap (·.val)

/-- The keys serve a row, which names its signers if they are fixed. -/
structure Good (σ : Source) (p : Profile) : Prop where
  words : Words64
  fit : Seeded σ.keys
  listed : Tabled p
  serves : Serves σ.keys.terms p
  signers : Fixed p → Serving p p.signers.val
/-- The garblers on each row. -/
def gar (p : Profile) (τ y : ℕ) : ℕ := if Fixed p then signedGarblers p τ y else garblers p τ y

/-! ## Sums over the first a sets -/
section
variable (σ : Source) (u : ℕ → ℕ) {R : Type} [CommRing R]
def weightOf (π : ℕ → R) (z : R) (a : ℕ) : R := phi π z (u a) σ.me
def formTo (π : ℕ → R) (z : R) (owner : ℕ) (x : ℕ → ℕ) (a : ℕ) : R :=
  ∑ b ∈ Finset.range a with σ.set b &&& owner = 0, x b * weightOf σ u π z b
def totalTo (owner : ℕ) (x : ℕ → ℕ) (a : ℕ) : R := ∑ b ∈ Finset.range a with σ.set b &&& owner = 0, (x b : R)
theorem formTo_succ (π : ℕ → R) (z : R) (owner : ℕ) (x : ℕ → ℕ) (a : ℕ) :
    formTo σ u π z owner x (a + 1) = formTo σ u π z owner x a + if σ.set a &&& owner = 0 then x a * weightOf σ u π z a else 0 := by
  simp only [formTo, Finset.sum_filter, Finset.sum_range_succ]
theorem totalTo_succ (owner : ℕ) (x : ℕ → ℕ) (a : ℕ) :
    (totalTo σ owner x (a + 1) : R) = totalTo σ owner x a + if σ.set a &&& owner = 0 then (x a : R) else 0 := by
  simp only [totalTo, Finset.sum_filter, Finset.sum_range_succ]
theorem formTo_all (π : ℕ → R) (z : R) (owner : ℕ) (x : ℕ → ℕ) :
    formTo σ σ.set π z owner x σ.keys.sets.val.length = σ.form π z owner fun a => x a := rfl
theorem totalTo_all (owner : ℕ) (x : ℕ → ℕ) : (totalTo σ owner x σ.keys.sets.val.length : R) = σ.total (R := R) owner fun a => x a := rfl
@[simp] theorem formTo_zero (π : ℕ → R) (z : R) (owner : ℕ) (x : ℕ → ℕ) : formTo σ u π z owner x 0 = 0 := by simp [formTo]
@[simp] theorem totalTo_zero (owner : ℕ) (x : ℕ → ℕ) : (totalTo σ owner x 0 : R) = 0 := by simp [totalTo]
end
/-- The points of holders modulo M. -/
def pointM (M : ℕ) (j : ℕ) : ZMod M := (j + 1 : ℕ)
/-- v is y modulo M, and at most B. -/
def Near {M : ℕ} (v : ℕ) (y : ZMod M) (B : ℕ) : Prop := (v : ZMod M) = y ∧ v ≤ B

/-! ## Weights -/
def WeighsM (k : seed_engine.keys.Keys) (M : ℕ) (o : draw.OverM) : Prop := ∀ U : U32, U.val < 2 ^ k.terms.n.val →
  draw.OverM.of o U ⦃ r => r.val < M ∧ (r.val : ZMod M) = phi (pointM M) 0 U.val k.me.val ⦄
/-- The factor of the weight number s modulo q. -/
def factor (p : Profile) (s j : ℕ) : Fq := if s = 0 then 1 else laneWeight p (s - 1) j
structure IsOver (k : seed_engine.keys.Keys) (p : Profile) (o : draw.Over) : Prop where
  q : o.q.val.length = lanes p + 1 ∧ ∀ s (h : s < o.q.val.length), WeighsQ k s o.q.val[s]
  factors : o.factors.val.length = lanes p + 1 ∧ ∀ s ≤ lanes p, IsQ o.factors.val[s]! (factor p s k.me.val)
  large : WeighsP k o.p
  small : if Three p then o.m = none else ∃ x, o.m = some x ∧ WeighsM k (M₀ p) x
def halfBits (p : Profile) : ℕ := if Three p then 25 else 14
def blocksOf (p : Profile) : ℕ := if Three p then 384 else 576
/-- The weights of set number a in a slot, with count of them modulo q. -/
structure IsWeights (σ : Source) (p : Profile) (slot a count : ℕ) (w : draw.Weights) : Prop where
  ring : (∀ c, σ.deg ≤ c → nth w.ring.val c = 0) ∧
    along (genG σ.deg 32) σ.deg (nth w.ring.val) = weightOf σ σ.set (pointG σ.deg 32) (slotG σ.keys.terms 32 slot) a
  q : ∀ s < count, IsQ w.q.val[s]! (factor p s σ.me * weightOf σ σ.signed pointQ (-(s : Fq)) a)
  large : IsP w.p (weightOf σ σ.set pointP 0 a)
  m : w.m.val < m₀ p ∧ (w.m.val : ZMod (m₀ p)) = weightOf σ σ.signed (pointM (m₀ p)) 0 a
  halves : let whole := w.m.val * (P / 2 ^ ringBits p 0) % P
    nats w.halves.val = [whole % 2 ^ halfBits p, whole / 2 ^ halfBits p, w.m.val % 2 ^ halfBits p, w.m.val / 2 ^ halfBits p]

/-! ## The state -/
/-- The words from place from on are those of count blocks of t from this block on. -/
def WordsAt (t : Tape) (l : List U64) («from» block count : ℕ) : Prop :=
  «from» + 2 * count ≤ l.length ∧ ∀ j < 2 * count, nth l («from» + j) = number (read t (16 * block + 8 * j) 8)
def Ahead (t : Tape) (l : List U64) : ℕ → List (ℕ × ℕ) → Prop
  | «from», [] => «from» ≤ l.length
  | «from», r :: runs => WordsAt t l «from» r.1 r.2 ∧ Ahead t l («from» + 2 * r.2) runs
/-- The slice holds the words of count blocks of set a from this block on. -/
def Holds (σ : Source) (a : ℕ) (l : List U64) (block count : ℕ) : Prop :=
  l.length = 2 * count ∧ ∀ j < 2 * count, nth l j = number (read (σ.tape a) (16 * block + 8 * j) 8)
/-- l' has the length of l and its words from place n on. -/
def Keeps (n : ℕ) (l' l : List U64) : Prop := l'.length = l.length ∧ ∀ j, n ≤ j → l'[j]! = l[j]!
/-- The runs of the labels of ranks g to g + n whose owners the set U lacks. -/
def labelRuns (block owner : ℕ → ℕ) (U g n : ℕ) : List (ℕ × ℕ) :=
  ((List.range' g n).filter fun i => !U.testBit (owner i)).map fun i => (block i, 26)
/-- The garblers of attempt y by rank, and their number. -/
def owners (p : Profile) (τ y : ℕ) : List ℕ := if Three p then [] else rising (gar p τ y)
def attemptRuns (p : Profile) (τ y U : ℕ) : List (ℕ × ℕ) :=
  (attemptAt y, blocksOf p) :: labelRuns (labelAt y) ((owners p τ y)[·]!) U 0 (owners p τ y).length
/-- The holders whose Δ slot s reads. -/
def stepOwners (p : Profile) (s : ℕ) : ℕ := if s = 0 then ifTwo p p.n.val else 0
def slotRuns (p : Profile) (o : Order) (s U : ℕ) : List (ℕ × ℕ) :=
  ((List.range (inSlot p o.attempts.val s)).flatMap fun i => attemptRuns p o.turn.val (p.slots.val * i + s) U) ++
  ((List.range (inSlot p (madeKits p o) s)).map fun i => (kitAt (p.slots.val * i + s), 1)) ++ labelRuns stepAt id U 0 (stepOwners p s)

variable (σ : Source) (p : Profile)
structure Ready (t : draw.Task) : Prop where
  fixed : t.p = p ∧ t.me = σ.keys.me ∧ t.fair = true ∧ t.half.val = halfBits p ∧ t.blocks.val = blocksOf p
  pieces : Opens t.pieces σ.keys σ.title
  m : IsModulus t.m (m₀ p)
  large : IsModulus t.large P
  weights : IsOver σ.keys p t.«over»
  x : t.x.val.length = 640
/-- The labels of n ranks hold the sets under a g at rank g. -/
structure Labelled (block owner : ℕ → ℕ) (n : ℕ) (a : ℕ → ℕ) (l : draw.Labels) : Prop where
  points : l.points.val.length = 52 * n ∧ ∀ g < n, ∀ c < 52, Near (nth l.points.val (52 * g + c))
    (formTo σ σ.signed (pointM (M₀ p)) 0 (2 ^ owner g) (σ.value (M₀ p) · (4 * block g + 2 * c)) (a g)) (a g * 2 ^ 92)
  own : l.own.val.length = ifTwo p 52 ∧ ∀ g < n, owner g = σ.me → ∀ c < 52, Near (nth l.own.val c)
    (totalTo (R := ZMod (M₀ p)) σ (2 ^ σ.me) (σ.value (M₀ p) · (4 * block g + 2 * c)) (a g)) (a g * 2 ^ 64)
/-- μ after a sets, c of them since the last fold. Masks lie lane by lane. -/
structure SumMu (y a c : ℕ) (mask packed : List U64) : Prop where
  mask : mask.length = 1280 ∧ ∀ k < 1280,
    Near (nth mask k) (formTo σ σ.signed pointQ 0 0 (σ.residue · (4 * attemptAt y + k)) a) (q + c * q ^ 2)
  packed : packed.length = bundles p ∧ ∀ t < bundles p, Near (nth packed t)
    (∑ s ∈ Finset.range (lanes p) with lanes p * t + s < 1280,
      laneWeight p s σ.me * formTo σ σ.signed pointQ (-((s + 1 : ℕ) : Fq)) 0 (σ.residue · (muString p y (lanes p * t + s))) a) (q + c * (11 * q ^ 2))
/-- The piece of the second form of r. -/
def secondPiece (y i a : ℕ) : ℕ := if Three p then near P (σ.r y i a : ZMod (2 ^ ringBits p 0))
  else scaled (M₀ p) ((σ.r y i a, σ.toss y i a) : ZMod (2 ^ ringBits p 0) × ZMod (2 ^ ringBits p 0))
structure SumR (y a c : ℕ) (ring : List U32) (low high : List U64) : Prop where
  ring : ring.length = σ.deg * 256 ∧ ∀ i < 256, along (genG σ.deg 32) σ.deg (fun d => nth ring (256 * d + i)) =
    formTo σ σ.set (pointG σ.deg 32) (slotG σ.keys.terms 32 (y % p.slots.val)) 0 (σ.r y i) a
  halves : low.length = 256 ∧ high.length = 256 ∧ ∀ i < 256,
    ((nth low i + 2 ^ halfBits p * nth high i : ℕ) : ZMod (m₀ p)) = formTo σ σ.signed (pointM (m₀ p)) 0 0 (secondPiece σ p y i) a ∧
    nth low i ≤ 2 ^ 49 + c * 2 ^ 44 ∧ nth high i ≤ c * 2 ^ 44
structure SumGamma (y a : ℕ) (gamma scaled : List U128) : Prop where
  gamma : gamma.length = ifTwo p 128 ∧ ∀ i < ifTwo p 128,
    Near (nth gamma i) (formTo σ σ.set (pointM P) 0 0 (σ.value P · (4 * (attemptAt y + 448) + 2 * i)) a) (a * 2 ^ 98)
  scaled : scaled.length = ifTwo p 128 ∧ ∀ i < ifTwo p 128, Near (nth scaled i) (formTo σ σ.signed (pointM (M₀ p)) 0 0
    (σ.piece P (M₀ p) (4 * (attemptAt y + 448) + 2 * i) (4 * (attemptAt y + 512) + 2 * i)) a) (a * 2 ^ 56)
structure Named (τ y : ℕ) (s : draw.Sums) : Prop where
  first : s.first.val = attemptAt y
  garblers : nats s.garblers.val = owners p τ y
/-- The sums of attempt y after a sets, c of them since the last fold. -/
structure Summed (τ y a c : ℕ) (s : draw.Sums) : Prop where
  named : Named p τ y s
  mu : SumMu σ p y a c s.mask.val s.packed.val
  r : SumR σ p y a c s.ring.val s.low.val s.high.val
  gamma : SumGamma σ p y a s.gamma.val s.scaled.val
  labels : Labelled σ p (labelAt y) ((owners p τ y)[·]!) (owners p τ y).length (fun _ => a) s.labels
/-- The n kits of slot s hold the sets under a i at kit i. -/
structure Kitted (s n : ℕ) (a : ℕ → ℕ) (k : draw.Kits) : Prop where
  firsts : nats k.firsts.val = (List.range n).map fun i => kitAt (p.slots.val * i + s)
  masks : k.masks.val.length = n ∧ ∀ i < n, Near (nth k.masks.val i)
    (formTo σ σ.signed (pointM (m₀ p)) 0 0 (σ.value (m₀ p) · (4 * kitAt (p.slots.val * i + s))) (a i)) (a i * 2 ^ 98)
  scaled : k.scaled.val.length = n ∧ ∀ i < n, along (genG σ.deg 32) σ.deg (nth (k.scaled.val[i]!).val) =
    formTo σ σ.set (pointG σ.deg 32) (slotG σ.keys.terms 32 s) 0
      (σ.piece (m₀ p) (2 ^ 22) (4 * kitAt (p.slots.val * i + s)) (4 * kitAt (p.slots.val * i + s) + 2)) (a i)
/-- Slot s after a sets. -/
structure InSlot (o : Order) (s a : ℕ) (x : draw.Slot) : Prop where
  weights : WeighsG σ.keys s x.«over»
  sums : x.sums.val.length = inSlot p o.attempts.val s ∧
    ∀ i (h : i < x.sums.val.length), Summed σ p o.turn.val (p.slots.val * i + s) a (a % 2 ^ 14) x.sums.val[i]
  kits : Kitted σ p s (inSlot p (madeKits p o) s) (fun _ => a) x.kits
  owners : x.owners.val = stepOwners p s
  words : x.words.val.length = inSlot p o.attempts.val s * (2 * blocksOf p + 52 * (late p + 1)) + 2 * inSlot p (madeKits p o) s +
    52 * stepOwners p s

end Refine.Frazil.Draw
