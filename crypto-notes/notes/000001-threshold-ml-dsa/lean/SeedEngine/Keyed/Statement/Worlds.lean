import SeedEngine.Keyed.Statement.Asks
import SeedEngine.Keyed.Statement.Prf
import SeedEngine.Statement.Figures

/-! # The engine on seeds: Theorem 1 with keys

The claim `Realizes` of `Statement.Simulator` takes hidden streams as uniform values. Here the values are read from streams of a keyed
function `F`. Hidden keys are uniform and independent, and the environment names all known keys, or tables of streams in
their place, once and before an honest party first draws a salt. It may read the streams of hidden keys under labels of other steps
at any time. The claims are the last two sentences of Theorem 1 of `proofs/seed-engine.md`, joined with its bound, and the terms for
covers of `proofs/seed-engine-packed.md`.

**The set `S`.** The seeds of the sets in `S` are hidden, and `C⁺` is one of them. Theorem 1 takes `S = {C⁺}`. A larger `S` makes further seeds
uniform in the same hop, at one term for each. This has a meaning for sets that include all corrupt holders, and the claims need
no such premise.

**The ideal world.** The simulator of `Statement.Simulator` gets the values of the named keys and streams. It draws the streams of
further hidden seeds itself and names their values to the functionality, so they count as known there, and a larger `S` hides nothing
more in the ideal world. Streams under labels of other steps are uniform. All these are drawn at the start and apart from the draws
of the functionality.

**The solvers.** The solver for a hidden key runs the environment once with the honest parties in query form. It asks its challenge
for the labels of this key, keeps a table of uniform streams for earlier hidden keys, and computes `F` under later hidden keys and
under the named keys. One call gives a whole stream. The hash `H'` stays a random oracle, and `F` does not call it. Among 25 holders
with `f = 12` and no covers there are 79 to 301 terms, more as fewer holders are corrupt, and 301 terms of `2⁻¹²⁸` each pass `2⁻¹²⁰`. Each
hidden key for covers adds a term. In each step a solver computes `F` on the 2,704,156 seeds of a party, as the party does. It draws a
key for each name and uses those of hidden names only.

**Terms beside those of `proofs/seed-engine.md`.** That file reads a stream until a string fits. Here streams have a fixed length, and each call
costs `δ` (`Keying.Near`) times a bound on its reads under hidden keys other than further seeds. If two programs read streams in two ways, a clash of digests
could let both read one hidden stream. That file counts this event once, and here `readCost` pays it again.

**Departures from that file.**
* There is one set-up, and all batches that read its keys under labels of the engine are requests of the one profile. Labels of other
  set-ups count as labels of other steps, and the count of terms over several set-ups is left out.
* Labels that make or carry a hidden seed are no labels of other steps, since the game draws hidden seeds apart from all pair keys.
  After a set-up that derives seeds from pair keys, `RealizesPartly` is the form that applies.
* With `F` as an oracle the term is one over the number of keys for each call of `F` by the environment, in all and not for each hidden
  key, since each label names its key.

**Not covered.** How keys are made and stored, the bytes of labels, the work of solvers beside their calls of challenge and hash (among
it `F` under keys that the environment shapes), the calls of `F` by the simulator, long
streams with `F` or the generator as an oracle, the smaller count of terms for covers when all holders prepare, quantum calls, and the
limits of the engine and the functionality that `Statement.Simulator` lists. Events under a second set are in `Statement.Second`, and
streams from a cipher in `Statement.Counter`. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common

namespace Setting
variable {G : Setting} [G.Chosen] {K : G.Keying}

variable (K) in
/-- The calls of an environment that names keys. -/
inductive KCall
  /-- A call of `Statement.Real`. The call that names streams does nothing here. -/
  | run (c : G.Call)
  /-- Names the known keys, or streams in their place. Only the first such call counts, and its entries at hidden names serve nothing. -/
  | fix (known : K.Named)
  /-- Reads the stream of a hidden key under a label of another step. -/
  | read (a : G.KeyName) (x : K.Other)

variable (K) in
/-- The answers. -/
@[reducible] def KCall.Ans : KCall K → Type
  | .run c => Call.Ans G c
  | .fix _ => Unit
  | .read _ x => Option (K.Out x)

/-- Environments that name keys. -/
abbrev Keying.Holder (K : G.Keying) := Prog (KCall K) (KCall.Ans K)

/-- Programs that call the hash and ask for the streams under labels. -/
abbrev Keying.Solving (K : G.Keying) := Prog (G.Hash ⊕ K.Label) (Two (Hash.Ans G) K.Ans)

section Worlds
variable {α : Type} (X : G.Profile) (S : Finset G.Sets) (F : K.Fn)

/-! ## The engine with keys -/

/-- A read takes the stream under its label and reads the values as its program does. The stream of a hidden key comes from a call,
and that of a known key from what the environment has named. -/
def route (k : K.Named) : (c : G.Ask) → K.Solving (Ask.Ans G c)
  | .inl z => call (R := Two (Hash.Ans G) K.Ans) (.inl z)
  | .inr (_, P, u) => K.read P u <$>
      if u.key ∈ hiddenKeys S then call (R := Two (Hash.Ans G) K.Ans) (.inr (.inl u)) else pure (k.at F (.inl u))

/-- The honest parties in query form, with the named keys beside their state. -/
def opened : (c : KCall K) → G.Real × Option K.Named → K.Solving (KCall.Ans K c × G.Real × Option K.Named)
  | .run (.fix _), s => pure ((), s)
  | .run c, s => (fun o => (o.1, o.2, s.2)) <$> (asks X c s.1).via (route S F (s.2.getD (Classical.arbitrary _)))
  | .fix k, s => pure ((), { s.1 with known := some fun _ => s.1.hid }, some (s.2.getD k))
  | .read a x, s =>
    if a ∈ hiddenKeys S then (some ·, s) <$> call (R := Two (Hash.Ans G) K.Ans) (.inr (.inr (a, x))) else pure (none, s)

/-- The whole run, with each read of a hidden stream as a call. -/
def exposed (A : K.Holder α) : K.Solving α := Prod.fst <$> A.serve (opened X S F) (.first (Classical.arbitrary _), none)

/-- The run over the random oracle, with the streams `g` for hidden keys. -/
def runOn (g : K.Streams) (A : K.Holder α) : PMF α := G.oracle.law ((exposed X S F A).via (Keyed.answering g))

/-- **The engine with keys.** Hidden keys are uniform, and their streams come from `F`. Known streams come from `F` under the named keys or from the named tables. -/
def keyed (A : K.Holder α) : PMF α := (unif K.Keys).bind fun k => runOn X S F (fun l => F (k (K.keyOf l)) l) A

/-- The same, where the hidden keys in `T` are random functions already. -/
def partly (T : Finset G.KeyName) (A : K.Holder α) : PMF α := (unif K.Keys).bind fun k => (unif K.Streams).bind fun r =>
  runOn X S F (fun l => if K.keyOf l ∈ T then r l else F (k (K.keyOf l)) l) A

/-- The engine with uniform streams for all hidden keys. -/
def unkeyed (A : K.Holder α) : PMF α := (unif K.Streams).bind fun g => runOn X S F g A

/-- **The solver for the hidden key `a`,** where the keys in `T` are random functions already. Theorem 1 has `T = ∅`. -/
def solver (T : Finset G.KeyName) (a : G.KeyName) (A : K.Holder Prop) : K.Solving Prop :=
  Keyed.toKey F K.keyOf T (hiddenKeys S) a (exposed X S F A)

/-- The sum of the PRF terms, one for each hidden key outside `T`. -/
def terms (T : Finset G.KeyName) (A : K.Holder Prop) : ℝ := ∑ a ∈ hiddenKeys S \ T, Keyed.prf G.oracle F (solver X S F T a A)

/-! ## The worlds on tables -/

/-- The calls of such an environment as calls of `Statement.Real`. Here `g` holds the streams of hidden keys, and the named tables hold
the values that each program reads. -/
def dress (g : K.Streams) : (c : KCall K) → Prog G.Call (Call.Ans G) (KCall.Ans K c)
  | .run (.fix _) => pure ()
  | .run c => call c
  | .fix k => call (R := Call.Ans G)
      (.fix fun P => Answers.table fun u => K.read P u (if u.key ∈ hiddenKeys S then g (.inl u) else k.at F (.inl u)))
  | .read a x => pure (if a ∈ hiddenKeys S then some (g (.inr (a, x))) else none)

/-- The world `W` for such an environment, with uniform streams of hidden keys beside it. With `W = real X` it is the engine on uniform
values under the seed of `C⁺` and the hidden keys of pairs and covers, while further seeds in `S` give the values that programs read from `g`. With `W = ideal X
M` it is **the ideal world**. -/
def streamed (W : Env G.Call (Call.Ans G)) (A : K.Holder α) : PMF α :=
  (unif K.Streams).bind fun g => W.law (A.via (dress S F g))
end Worlds

/-! ## `F` as an oracle -/

/-- Environments that also call `F` on any key and label. -/
abbrev Keying.Caller (K : G.Keying) := Prog (KCall K ⊕ K.Key × K.Label) (Two (KCall.Ans K) fun y => K.Ans y.2)

/-- The world `W F` for a uniform function `F`, which answers the calls of the environment too. -/
def atRandom {α : Type} (W : K.Fn → K.Holder α → PMF α) (A : K.Caller α) : PMF α :=
  (unif K.Fn).bind fun F => W F (A.via (Keyed.answering fun y : K.Key × K.Label => F y.1 y.2))

/-! ## Counts and bounds -/

/-- A class of calls of the engine, among the calls of an environment that names keys. -/
def KCall.mark (o : G.Call → Bool) : KCall K → Bool
  | .run c => o c
  | _ => false

/-- The same class, for an environment that also calls `F`. -/
def KCall.markLeft (o : G.Call → Bool) : KCall K ⊕ K.Key × K.Label → Bool := Sum.elim (KCall.mark o) fun _ => false

/-- The calls in which a hidden stream may be read. -/
def KCall.reads : KCall K → Bool
  | .run c => c.reads
  | .fix _ => false
  | .read .. => true

/-- The input of a start that the party takes. -/
def KCall.taken : (c : KCall K) → KCall.Ans K c → Option G.Name
  | .run c, a => Call.taken c a
  | _, _ => none

/-- The same, for an environment that also calls `F`. -/
def KCall.takenLeft : (c : KCall K ⊕ K.Key × K.Label) → Two (KCall.Ans K) (fun y => K.Ans y.2) c → Option G.Name
  | .inl c, a => KCall.taken c a
  | .inr _, _ => none

/-- The counts of `Counts.Bound` for another type of calls. The map `e` picks the calls of the engine, and `t` the inputs of starts. -/
def Counts.Under (N : Counts) {Q α : Type} {R : Q → Type} (e : (G.Call → Bool) → Q → Bool) (t : (c : Q) → R c → Option G.Name)
    (A : Prog Q R α) : Prop :=
  A.Calls (e fun | .hash _ => true | _ => false) N.hashes ∧
  A.Calls (e fun | .start .. | .join .. | .reply .. => true | _ => false) N.steps ∧
  A.Calls (e fun | .draw _ => true | _ => false) N.salts ∧
  A.Calls (e fun | .join .. | .verdict .. => true | _ => false) N.tests ∧
  Few t N.names A ∅

/-- An environment that names keys keeps to the counts. -/
def Counts.Keeps (N : Counts) {α : Type} (A : K.Holder α) : Prop := N.Under KCall.mark KCall.taken A

/-- An environment that also calls `F` keeps to the counts. -/
def Counts.KeepsLeft (N : Counts) {α : Type} (A : K.Caller α) : Prop := N.Under KCall.markLeft KCall.takenLeft A

/-- The labels of seeds under names of batches, whose streams may be long. -/
def Keying.Seeded (K : G.Keying) (l : K.Label) : Prop := ∃ n U, l = .inl (.seed n U)

/-- How the programs of a profile read streams. Uniform streams give values within `δ` of uniform. If `apart` is not 1, all programs read
streams alike. -/
structure Keying.Reads (K : G.Keying) (X : G.Profile) (δ : ℝ) (apart : ℕ) : Prop where
  pos : 0 ≤ δ
  near : K.Near X δ
  one : apart = 1 ∨ ∃ P, K.Alike X P

variable (G) in
/-- A bound on the reads in one call under the seed of `C⁺` and the hidden keys of pairs and of covers. -/
def perStep : ℕ := ∑ a ∈ hiddenKeys {G.plus}, perKey a

variable (G) in
/-- The price of reading values from hidden streams: `δ` times the bound `perStep` for each of `m` calls, and a clash of two digests if programs
read in more than one way. -/
def readCost (N : Counts) (m : ℕ) (δ : ℝ) (apart : ℕ) : ℝ :=
  G.perStep * m * δ + apart * (N.calls G : ℝ) ^ 2 / Fintype.card G.Dg

end Setting
namespace Keyed
open Setting

/-- **The same game.** The real world of `Statement.Real` is the engine from its first state on a uniform table. -/
def SameGame : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (α : Type) (A : Prog G.Call (Call.Ans G) α),
  (real X).law A = (unif G.Table).bind fun t => G.oracle.law (Prod.fst <$> A.serve (engine X) (.first t))

/-- **With one way to read, the run is the engine on tables.** The hidden table and the named table hold the values that the streams
give. -/
def OnTables : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile), X.Shaped → ∀ (K : G.Keying) (P : G.Program), K.Alike X P →
  ∀ (F : K.Fn) (S : Finset G.Sets), G.plus ∈ S → ∀ (g : K.Streams) (α : Type) (A : K.Holder α),
  runOn X S F g A = G.oracle.law (Prod.fst <$> (A.via (dress S F g)).serve (engine X)
    (.first (Answers.table fun u => K.read P u (g (.inl u)))))

/-- **The number of terms:** one for each set in `S`, one for each pair of distinct honest holders, and one for each set of the family for
covers with no corrupt member. -/
def Terms : Prop := ∀ (G : Setting) (S : Finset G.Sets),
  #(hiddenKeys S) = #S + ((Fintype.card G.H - #G.corrupt).choose 2 + #{B ∈ G.family | Disjoint B G.corrupt})

/-- **From keys to streams.** The chances of a true result with keys and with uniform hidden streams differ by exactly the sum of the
PRF terms. The second part starts with the keys in `T` as random functions. -/
def ToStreams : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (K : G.Keying) (F : K.Fn) (S : Finset G.Sets) (A : K.Holder Prop),
  (keyed X S F A True).toReal - (unkeyed X S F A True).toReal = terms X S F ∅ A ∧
  ∀ T ⊆ hiddenKeys S, (partly X S F T A True).toReal - (unkeyed X S F A True).toReal = terms X S F T A

/-- **The same with `F` as an oracle.** Each call of `F` by the environment costs one over the number of keys. -/
def ToStreamsOracle : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (K : G.Keying) (S : Finset G.Sets) (α : Type) (A : K.Caller α) (n : ℕ),
  A.Calls Sum.isRight n → statDist (atRandom (keyed X S) A) (atRandom (unkeyed X S) A) ≤ n / Fintype.card K.Key

/-- **From streams to values.** The engine with uniform hidden streams lies within `readCost` of the engine of `Statement.Real`. -/
def ToValues : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile), X.Shaped → ∀ (K : G.Keying) (δ : ℝ) (apart : ℕ),
  K.Reads X δ apart → ∀ (F : K.Fn) (S : Finset G.Sets), G.plus ∈ S → ∀ (α : Type) (A : K.Holder α) (N : Counts) (m : ℕ),
  N.Keeps A → A.Calls (KCall.mark Call.reads) m →
    statDist (unkeyed X S F A) (streamed S F (real X) A) ≤ G.readCost N m δ apart

/-- **The calls of a solver.** It asks its challenge only for labels of its key `a`, and at most `perKey a` times for each call of the
environment that may read a stream. It calls the hash no more often than the bound of Theorem 1 counts, and it asks for at most one
new label of a seed under a name for each start. -/
def Queries : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (K : G.Keying) (F : K.Fn) (S : Finset G.Sets)
  (T : Finset G.KeyName) (a : G.KeyName) (A : K.Holder Prop),
  (solver X S F T a A).Calls (Sum.elim (fun _ => false) fun l => K.keyOf l ≠ a) 0 ∧
  (∀ m, A.Calls KCall.reads m →
    (solver X S F T a A).Calls Sum.isRight (perKey a * m)) ∧
  (X.Shaped → ∀ N : Counts, N.Keeps A → (solver X S F T a A).Calls Sum.isLeft (N.calls G)) ∧
  ∀ n, A.Calls (KCall.mark Call.starts) n → Distinct K.Seeded n (solver X S F T a A) ∅

/-- **Theorem 1 with keys.** If all programs of a profile meet the rules for `C⁺`, the chances of a true result with the engine on keys
and in the ideal world differ by at most `ε_run`, the price of reading and the sum of the PRF terms. -/
def Realizes : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M →
  ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (K : G.Keying) (δ : ℝ) (apart : ℕ), K.Reads X δ apart → ∀ (F : K.Fn) (S : Finset G.Sets), G.plus ∈ S →
  ∀ (A : K.Holder Prop) (N : Counts) (m : ℕ), N.Keeps A → A.Calls (KCall.mark Call.reads) m →
    |(keyed X S F A True).toReal - (streamed S F (ideal X M) A True).toReal| ≤
      bound X N k link + G.readCost N m δ apart + |terms X S F ∅ A|

/-- **The same with some keys ideal from the start.** If the hidden keys in `T` are random functions already, only the others cost a
term. -/
def RealizesPartly : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M →
  ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (K : G.Keying) (δ : ℝ) (apart : ℕ), K.Reads X δ apart → ∀ (F : K.Fn) (S : Finset G.Sets), G.plus ∈ S →
  ∀ T ⊆ hiddenKeys S, ∀ (A : K.Holder Prop) (N : Counts) (m : ℕ), N.Keeps A → A.Calls (KCall.mark Call.reads) m →
    |(partly X S F T A True).toReal - (streamed S F (ideal X M) A True).toReal| ≤
      bound X N k link + G.readCost N m δ apart + |terms X S F T A|

/-- **Theorem 1 with `F` as an oracle on key and label,** for at most `n` calls of `F` by the environment. -/
def RealizesOracle : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M →
  ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (K : G.Keying) (δ : ℝ) (apart : ℕ), K.Reads X δ apart → ∀ (S : Finset G.Sets), G.plus ∈ S →
  ∀ (α : Type) (A : K.Caller α) (N : Counts) (m n : ℕ),
    N.KeepsLeft A → A.Calls (KCall.markLeft Call.reads) m → A.Calls Sum.isRight n →
    statDist (atRandom (keyed X S) A) (atRandom (streamed S · (ideal X M)) A) ≤
      bound X N k link + G.readCost N m δ apart + n / Fintype.card K.Key

/-- **The same at the sizes of `AtSize`,** with keys of 32 bytes, at most `2¹²⁸` calls of `F`, the caps of `Counts.Capped`, and refused
strings that cost at most `2⁻¹²⁹` in all. The figure is for streams that come whole from the oracle. With long streams from AES the term in
the square of the blocks, which `Statement.Counter` states, is far larger. -/
def OracleAtSize : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M →
  ∀ l, G.Sized l → G.Rings l X.used → ∀ (K : G.Keying), Fintype.card K.Key = 2 ^ 256 →
  ∀ (δ : ℝ), K.Reads X δ 1 → ∀ (S : Finset G.Sets), G.plus ∈ S →
  ∀ (α : Type) (A : K.Caller α) (N : Counts) (m : ℕ), N.KeepsLeft A → N.Capped X →
    A.Calls (KCall.markLeft Call.reads) m → G.perStep * m * δ ≤ 1 / 2 ^ 129 → A.Calls Sum.isRight (2 ^ 128) →
    statDist (atRandom (keyed X S) A) (atRandom (streamed S · (ideal X M)) A) < 1 / 2 ^ 120 + 1 / 2 ^ 127

/-- **Long streams in the engine.** Let `F₀` give the keys of a generator at the label of a seed under a name, and let `gen` expand them to
the stream. At other labels `gen` takes uniform values to uniform values, as the identity does. Then the terms are one for `F₀` under each
hidden key, and one for the generator for each hidden seed and each of at most `n` starts. Such a term covers all keys under one label, at the full
length of the stream. -/
def LongTerms : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (K : G.Keying) (Y₀ : K.Label → Type) [∀ l, Fintype (Y₀ l)]
  [∀ l, Nonempty (Y₀ l)] (F₀ : K.Key → (l : K.Label) → Y₀ l) (gen : (l : K.Label) → Y₀ l → K.Ans l)
  (S : Finset G.Sets) (A : K.Holder Prop) (n : ℕ), A.Calls (KCall.mark Call.starts) n →
  (∀ l, ¬ K.Seeded l → expanded gen l = unif _) →
  let F : K.Fn := fun k l => gen l (F₀ k l)
  terms X S F ∅ A = ∑ a ∈ hiddenKeys S, prf G.oracle F₀ ((solver X S F ∅ a A).via (expanding gen)) +
    ∑ U ∈ S, ∑ m ∈ range n, prg gen G.oracle (toLabel gen K.Seeded m (solver X S F ∅ (.inl U) A))

end Keyed
end SeedEngine
