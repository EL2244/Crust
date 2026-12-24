import SeedEngine.Statement.Simulator

/-! # The engine on seeds: keys, labels and streams

Each pair of holders has a key, each set of `f` holders has a seed that the other holders keep, and each set of the family for covers
has a key that its members keep. A *stream* is the answer of a keyed function `F` to a key and a label. A party reads values from a
stream at positions that its program gives.

**Model.** The labels of Join, pads and Verdict are those of the table of labels in `proofs/seed-engine.md`. The label of covers is that
of `proofs/seed-engine-packed.md`, with one label for all rings. The first of these files reads sources, masks, last masks and blinds of a seed under several
labels that hold the name of the batch. Here one label stands for
all of these, and its stream is the tuple of their streams. Each label names the pair or set of its key, also in steps outside the
engine, so no label serves two keys. A stream has one length for all programs, which the type `Raw` fixes. A reading gives a
value for each entry of `Setting.Table`, and may take entries that a program does not use from spare positions. In a pad of a pair,
places whose senders do not hold both ends, places of other rounds and bundles are among these. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common

namespace Setting
variable (G : Setting) [G.Chosen]

/-- The name of a key: the seed of a set, the key of a pair, or the key of a set for covers. Nobody has a key of a holder with itself or
of a set outside the family for covers, and no step reads one. -/
abbrev KeyName := G.Sets ⊕ Sym2 G.H ⊕ Finset G.H

/-- The labels of the engine. -/
inductive Use
  | seed (rid : G.Dg) (U : G.Sets)
  | join (rid : G.Dg) (j v : G.H)
  | pad (r : ZMod (2 ^ 16)) (g : G.Dg) (a : Sym2 G.H)
  | verdict (g : G.Dg) (v : G.H) (a : Sym2 G.H)
  | cover (r : ZMod (2 ^ 16)) (g : G.Dg) (B : Finset G.H)

instance : Fintype G.Use := Fintype.ofEquiv _ (proxy_equiv% G.Use)

/-- The values under a label of the engine are entries of the table of streams. A seed gives the part for the program, the part for
link and check, and the blinds toward each holder. -/
@[reducible] def Use.Ans : G.Use → Type
  | .seed .. => G.Stream × G.Side × (G.H → (c : G.Rg) → G.Tested → (G.ring c).Λ)
  | .join .. => G.Mac
  | .pad .. => G.Msg
  | .verdict .. => G.Ver
  | .cover .. => (b : G.Bundle) → (G.carrier b).T

instance Use.fin : (u : G.Use) → Fintype (Use.Ans G u)
  | .seed .. | .join .. | .pad .. | .verdict .. | .cover .. => inferInstance
instance Use.some : (u : G.Use) → Nonempty (Use.Ans G u)
  | .seed .. | .join .. | .pad .. | .verdict .. | .cover .. => inferInstance

/-- Values for each label of the engine. -/
abbrev Answers := (u : G.Use) → Use.Ans G u

/-- Keys, the streams under labels of the engine with the way to read them, and the labels of other steps with their streams. Labels
have fields of fixed length, so they are finite in number. -/
structure Keying where
  Key : Type
  [key : Fintype Key] [key' : Nonempty Key]
  Raw : G.Use → Type
  [raw : ∀ u, Fintype (Raw u)] [raw' : ∀ u, Nonempty (Raw u)]
  read : G.Program → (u : G.Use) → Raw u → Use.Ans G u
  Other : Type
  [other : Fintype Other]
  Out : Other → Type
  [out : ∀ x, Fintype (Out x)] [out' : ∀ x, Nonempty (Out x)]

attribute [instance] Keying.key Keying.key' Keying.raw Keying.raw' Keying.other Keying.out Keying.out'

variable {G}
namespace Keying
variable (K : G.Keying)

/-- A key under each name. -/
abbrev Keys := G.KeyName → K.Key

/-- All labels: those of the engine, and those of other steps with the name of their key. -/
abbrev Label := G.Use ⊕ G.KeyName × K.Other

/-- The stream under a label. -/
abbrev Ans : K.Label → Type := Two K.Raw fun y => K.Out y.2

instance fin : (l : K.Label) → Fintype (K.Ans l)
  | .inl u => K.raw u
  | .inr y => K.out y.2
instance some : (l : K.Label) → Nonempty (K.Ans l)
  | .inl u => K.raw' u
  | .inr y => K.out' y.2

/-- A stream for each label. -/
abbrev Streams := (l : K.Label) → K.Ans l

/-- A keyed function: one stream for each key and label. -/
abbrev Fn := K.Key → K.Streams

instance : Fintype K.Streams := inferInstance
instance : Fintype K.Fn := inferInstance

/-- Each program of the profile reads values within `δ` of uniform from a uniform stream. The number `δ` pays for refused strings. -/
def Near (X : G.Profile) (δ : ℝ) : Prop :=
  ∀ x y, X.parse x = Option.some y → ∀ u, statDist ((unif (K.Raw u)).map (K.read y.prog u)) (unif (Use.Ans G u)) ≤ δ
end Keying

/-- The key that a label of the engine names. -/
def Use.key : G.Use → G.KeyName
  | .seed _ U => .inl U
  | .join _ j v => .inr (.inl s(j, v))
  | .pad _ _ a | .verdict _ _ a => .inr (.inl a)
  | .cover _ _ B => .inr (.inr B)

/-- The key that a label names. -/
def Keying.keyOf (K : G.Keying) : K.Label → G.KeyName
  | .inl u => u.key
  | .inr y => y.1

/-- What an environment names for each known key: the key, or a table of streams. After a set-up, pairs with a corrupt end have named
answers that need not come from a key. -/
abbrev Keying.Named (K : G.Keying) := G.KeyName → K.Key ⊕ K.Streams

/-- The stream under a label of a known key. -/
def Keying.Named.at {K : G.Keying} (k : K.Named) (F : K.Fn) (l : K.Label) : K.Ans l :=
  match k (K.keyOf l) with
  | .inl κ => F κ l
  | .inr t => t l

/-- Holder `j` has the key: a seed of a set without it, its key with another holder, or the key of a set of the family that holds it. -/
def Has (j : G.H) : G.KeyName → Prop
  | .inl U => j ∉ U.1
  | .inr (.inl a) => j ∈ a ∧ ¬ a.IsDiag
  | .inr (.inr B) => j ∈ B ∧ B ∈ G.family

/-- The *hidden* keys: the seeds of the sets in `S`, the keys of two distinct honest holders, and the keys of sets of the family with no
corrupt member. All other keys are *known*. -/
def hiddenKeys (S : Finset G.Sets) : Finset G.KeyName := univ.filter fun
  | .inl U => U ∈ S
  | .inr (.inl a) => Quiet a ∧ ¬ a.IsDiag
  | .inr (.inr B) => Disjoint B G.corrupt ∧ B ∈ G.family

/-- All programs of the profile read streams as the program `P` does. -/
def Keying.Alike (K : G.Keying) (X : G.Profile) (P : G.Program) : Prop :=
  ∀ x y, X.parse x = Option.some y → K.read y.prog = K.read P

/-- The table of streams that the values make. -/
def Answers.table (t : G.Answers) : G.Table where
  src n U := (t (.seed n U)).1
  side n U := (t (.seed n U)).2.1
  blind n U := (t (.seed n U)).2.2
  join n j v := t (.join n j v)
  pad r g a := t (.pad r g a)
  verdict g v a := t (.verdict g v a)
  cover r g B := t (.cover r g B)

end Setting
end SeedEngine
