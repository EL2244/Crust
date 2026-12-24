import SeedEngine.Keyed.Statement.Parts
import SeedEngine.Statement.Pages

/-! # The engine as specified: the hash, pages and long streams

The files of this folder state the engine in the form of `specs/seed-engine.md`. This one holds the calls of `H'` as the specification
makes them, and the streams under keys.

* An answer of the chain is a digest and a stream. It holds no tuple of ready coins, so a party reads its coins from the stream.
* The answer for the first coin is a list of keys, two in section 10 of the specification. The weights are read from pages under them.
* The same pages give the streams of seeds in the form with Keccak: `F` gives keys, and the stream is the pages under these keys.
* A salt is the hash of fresh bytes.
* Time may show which strings of a stream under a key were refused. The chain, the coins and the pages of a first coin have public inputs, so
  time shows nothing new of them. Pages under the keys of a seed count as its stream.

**Streams have a length.** The specification reads on until a string fits, which no finite tree of calls can do. Here a stream has
any fixed length, and a party whose stream runs out takes zeros. The claims hold for this party and pay for the step from zeros to ready
coins (`Suffices`). A party that reads on differs from it only when a stream runs out. No claim counts this last step, and its chance falls
to zero as the length grows (`Statement.Strings`).

Pads and covers under known keys may run out too, and no claim bounds this chance. The specified party and this one agree if the length
suffices under each key and label, which is a premise on `F`. -/
noncomputable section
namespace SeedEngine.Specified
open Finset Function Classical Common Setting

/-- A number of keys, and the numbers of the pages that are read under each. -/
structure Reach (No : Type) where
  keys : ℕ
  count : Fin keys → ℕ
  number : (k : Fin keys) → Fin (count k) ↪ No

/-- The pages that are read. -/
abbrev Reach.Pages {No : Type} (r : Reach No) (Page : Type) := (k : Fin r.keys) → Fin (r.count k) → Page

/-- Pages and their numbers, the pages of the first coin, which form the stream of its answer, the fresh bytes of a salt, and what
a salt hashes beside them: the key, the set-up and the party. Answers of the chain and of the second coin hold a stream of the same type. -/
structure Hashing (G : Setting) where
  (Page No : Type)
  [page : Fintype Page] [page' : Nonempty Page] [no : Fintype No]
  first : Reach No
  join : first.Pages Page ≃ G.Tail
  (Fresh Beside : Type)
  [fresh : Fintype Fresh] [fresh' : Nonempty Fresh]

attribute [instance] Hashing.page Hashing.page' Hashing.no Hashing.fresh Hashing.fresh'

variable {G : Setting}
namespace Hashing
variable (Y : Hashing G)

/-- The calls of `H'` beside those for names. -/
inductive Other (Y : Hashing G)
  | chain (r : ℕ) (g : G.Dg) (e : G.Str)
  | first (rid : G.Dg) (o : G.K.Λ)
  | second (rid : G.Dg) (o : G.K.Λ)
  | link (g : G.Dg) (dealer : G.H) (i : ℕ) (h : G.Dg) (part : G.K.Λ × G.K.Λ)
  | page (κ : G.Dg) (p : Y.No)
  | salt (s : Y.Fresh) (z : Y.Beside)

variable {Y} in
/-- The answers. -/
@[reducible] def Other.Ans : Y.Other → Type
  | .chain .. => G.Dg × G.Tail
  | .first .. => Fin Y.first.keys → G.Dg
  | .second .. => G.Tail
  | .link .. => G.Dg × G.K.Λ
  | .page .. => Y.Page
  | .salt .. => G.Dg

instance : (z : Y.Other) → Fintype z.Ans
  | .chain .. | .first .. | .second .. | .link .. | .page .. | .salt .. => inferInstance
instance : (z : Y.Other) → Nonempty z.Ans
  | .chain .. | .first .. | .second .. | .link .. | .page .. | .salt .. => inferInstance

/-- All calls of `H'`. -/
abbrev Raw := G.Name ⊕ Y.Other
/-- The answers. -/
abbrev Ans : Y.Raw → Type := Two (fun _ => G.Dg) Other.Ans

/-- The answers are uniform. -/
def law : (z : Y.Raw) → PMF (Y.Ans z)
  | .inl _ => unif G.Dg
  | .inr z => unif z.Ans

/-- The random oracle. -/
def oracle : Env Y.Raw Y.Ans := Env.random Y.law

/-- Programs that call it. -/
abbrev Code := Prog Y.Raw Y.Ans

/-- One call beside names. -/
def ask (z : Y.Other) : Y.Code z.Ans := call (R := Y.Ans) (.inr z)

/-- Reads the pages under the keys `κ`. -/
def pages (r : Reach Y.No) (κ : Fin r.keys → G.Dg) : Y.Code (r.Pages Y.Page) :=
  Keyed.every r.keys fun k => each (r.count k) fun p => Y.ask (.page (κ k) (r.number k p))

/-- The calls of `Statement.Real` as the specification makes them. The place of the tuple holds zeros. -/
def expand : (z : G.Hash) → Y.Code (Hash.Ans G z)
  | .name x => call (R := Y.Ans) (.inl x)
  | .chain r g e => (fun a : G.Dg × G.Tail => (a.1, 0, a.2)) <$> Y.ask (.chain r g e)
  | .coin rid false o => do
    let κ ← Y.ask (.first rid o)
    (fun w => (0, Y.join w)) <$> Y.pages Y.first κ
  | .coin rid true o => (fun t : G.Tail => (0, t)) <$> Y.ask (.second rid o)
  | .link g j i h b => Y.ask (.link g j i h b)

/-- A page under each key and number. -/
abbrev Book := G.Dg × Y.No → Y.Page
end Hashing

/-- All streams but a share `δ` hold enough strings: on them no program of the profile reads the tuple. -/
def Suffices (X : G.Profile) (δ : ℝ) : Prop := ∃ short : Finset G.Tail, (#short : ℝ) ≤ δ * Fintype.card G.Tail ∧
  ∀ x y, X.parse x = some y → ∀ t ∉ short,
    (∀ r u, y.prog.coins r (u, t) = y.prog.coins r (0, t)) ∧ ∀ b u, y.prog.expand b (u, t) = y.prog.expand b (0, t)

/-! ## Streams under keys -/

/-- On a uniform stream, the distance of the value `f` with `h` beside it from a uniform value with an independent copy of `h`. -/
def leak {T V W : Type} [Fintype T] [Nonempty T] [Fintype V] [Nonempty V] (f : T → V) (h : T → W) : ℝ :=
  statDist ((unif T).map fun t => (f t, h t)) ((unif V).bind fun v => (unif T).map fun t => (v, h t))

/-- Keys, labels of other steps, and what `F` gives under a label: some keys of pages and a *plain* part. The stream is the pages under
these keys with the plain part, and programs read values from it. Among the labels of the engine only those of seeds have pages. In
the form with Keccak a seed has three keys under a name and no plain part. In the form with AES no label has pages. The map `shown` gives what
the time of reading shows of a stream, such as the list of refused strings. By default it shows nothing. -/
structure Streaming (Y : Hashing G) where
  (Key Other : Type)
  [key : Fintype Key] [key' : Nonempty Key] [other : Fintype Other]
  reach : G.Use ⊕ Other → Reach Y.No
  Plain : G.Use ⊕ Other → Type
  [plain : ∀ l, Fintype (Plain l)] [plain' : ∀ l, Nonempty (Plain l)]
  read : G.Program → (u : G.Use) → (reach (.inl u)).Pages Y.Page × Plain (.inl u) → Use.Ans G u
  seeds : ∀ u, (reach (.inl u)).keys ≠ 0 → ∃ n U, u = .seed n U
  Shown : Type := Unit
  [shown' : Nonempty Shown]
  shown : G.Program → (u : G.Use) → (reach (.inl u)).Pages Y.Page × Plain (.inl u) → Shown := fun _ _ _ => Classical.arbitrary _

attribute [instance] Streaming.key Streaming.key' Streaming.other Streaming.plain Streaming.plain' Streaming.shown'

namespace Streaming
variable {Y : Hashing G} (S : Streaming Y)

/-- The answers of `F`. Nobody reads values from them. -/
def short : G.Keying where
  Key := S.Key
  Raw u := (Fin (S.reach (.inl u)).keys → G.Dg) × S.Plain (.inl u)
  read _ _ _ := Classical.arbitrary _
  Other := S.Other
  Out x := (Fin (S.reach (.inr x)).keys → G.Dg) × S.Plain (.inr x)

/-- The streams, with the way to read them. -/
def long : G.Keying where
  Key := S.Key
  Raw u := (S.reach (.inl u)).Pages Y.Page × S.Plain (.inl u)
  read := S.read
  Other := S.Other
  Out x := (S.reach (.inr x)).Pages Y.Page × S.Plain (.inr x)

/-- From the answer of `F` to the stream. -/
def lengthen : (l : S.short.Label) → S.short.Ans l → Y.Code (S.long.Ans l)
  | .inl u, a => (·, a.2) <$> Y.pages (S.reach (.inl u)) a.1
  | .inr y, a => (·, a.2) <$> Y.pages (S.reach (.inr y.2)) a.1

/-- The same, where `τ` holds all pages. -/
def lengthened (τ : Y.Book) : (l : S.short.Label) → S.short.Ans l → S.long.Ans l
  | .inl u, a => (fun k p => τ (a.1 k, (S.reach (.inl u)).number k p), a.2)
  | .inr y, a => (fun k p => τ (a.1 k, (S.reach (.inr y.2)).number k p), a.2)

/-- The label names a seed, in the engine or in another step. -/
def OfSeed (l : S.short.Label) : Prop := ∃ U, S.short.keyOf l = .inl U

/-- On a uniform stream the values that a program of the profile reads lie within `δ` of uniform values that are independent of what time shows. If
`apart` is not 1, all these programs show alike. -/
structure Timed (X : G.Profile) (δ : ℝ) (apart : ℕ) : Prop where
  near : ∀ x y, X.parse x = some y → ∀ u, leak (T := S.long.Raw u) (S.read y.prog u) (S.shown y.prog u) ≤ δ
  one : apart = 1 ∨ ∃ P, ∀ x y, X.parse x = some y → S.shown y.prog = S.shown P
end Streaming

end SeedEngine.Specified
