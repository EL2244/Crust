import SeedEngine.Keyed.Statement.Worlds
import SeedEngine.Statement.Pages

/-! # The engine on seeds: keys, pages and own lists in one claim

The engine of `Statement.Worlds` reads streams under keys. Here its parties also complete each string with their own lists
(`Fill`), and they expand the first coin through a digest and pages (`Paging`). The environment names keys as before, and it may call
digests and pages itself. The ideal world is that of `RealizesPagedFilled`, with the values of the named keys and streams as in
`streamed`.

**Not covered.** The limits of `Statement.Worlds` hold here too, and so do these of `Statement.Pages`: pages come from the random oracle
and not from streams of seeds, the second coin has no pages, a party does not read on when the pages hold too few strings that
fit, and the weights of ties modulo 1021 have no second key, where the specification gives them one. The form with `F` as an
oracle, a second set and the join with the set-up are stated without pages and own lists only. For long
streams `Witness.LaidLong` has the split of the terms alone. The claims `SeedEngine.Agree` and `SeedEngine.HidesReal` are not carried
to this engine. The work of the layer of `PagedStep` is no gap here, since neither the solvers nor the ideal world run it
(`Witness.LaidIdeal` writes the ideal world as the functionality with a simulator).

**The figure of `LaidAtSize` is the total for neither form of the specification.** In the form with Keccak the streams of seeds are
pages, which is not covered. In the form with AES the term for a seed covers KMAC and AES in counter mode together. At `f = 12` among 25
section 9 of proofs/seed-engine.md prices streams from AES at about `2⁻⁹³` to under `2⁻⁸⁸` for each batch that is joined, by its size and for the mean seed. For mean batches it has
`2⁻³³` to `2⁻³⁰` over `2⁶⁴` signatures. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common

namespace Setting
variable {G : Setting} [G.Chosen] {K : G.Keying}

/-- Environments that name keys and call digests and pages. -/
abbrev Keying.Reader (K : G.Keying) (Y : G.Paging) := Prog (KCall K ⊕ Y.Raw) (Two (KCall.Ans K) Y.Ans)

/-- Programs that call the hash with its digests and pages, and ask for the streams under labels. -/
abbrev Keying.Turning (K : G.Keying) (Y : G.Paging) := Prog ((G.Hash ⊕ Y.Raw) ⊕ K.Label) (Two (Two (Hash.Ans G) Y.Ans) K.Ans)

/-- The string that the run `n` of party `i` takes for `e`, as in `filling`. -/
def Real.completed (s : G.Real) (fill : G.Fill) (i : G.H) (n : ℕ) (e : G.Str) : G.Str :=
  match s.runs i n with
  | .live L => fill L.req.prog i (L.view.len + 1) L.sent e
  | _ => e

section Worlds
variable {α : Type} (X : G.Profile) (S : Finset G.Sets) (F : K.Fn) (fill : G.Fill)

/-- The honest parties in query form, who complete each string before they take it. -/
def openedFilled : (c : KCall K) → G.Real × Option K.Named → K.Solving (KCall.Ans K c × G.Real × Option K.Named)
  | .run (.reply i n e entry), s => opened X S F (.run (.reply i n (s.1.completed fill i n e) entry)) s
  | c, s => opened X S F c s

variable {Y : G.Paging}

variable (Y) in
/-- Calls of the hash go through `Paging.expand`, and reads of streams go on. -/
def throughPages : (c : G.Hash ⊕ K.Label) → K.Turning Y (Two (Hash.Ans G) K.Ans c)
  | .inl z => (Y.expand z).via fun w => call (R := Two (Two (Hash.Ans G) Y.Ans) K.Ans) (.inl w)
  | .inr l => call (R := Two (Two (Hash.Ans G) Y.Ans) K.Ans) (.inr l)

/-- These parties with the first coin through pages. The new calls go to the oracle. -/
def openedLaid : (c : KCall K ⊕ Y.Raw) → G.Real × Option K.Named →
    K.Turning Y (Two (KCall.Ans K) Y.Ans c × G.Real × Option K.Named)
  | .inl c, s => (openedFilled X S F fill c s).via (throughPages Y)
  | .inr r, s => (·, s) <$> call (R := Two (Two (Hash.Ans G) Y.Ans) K.Ans) (.inl (.inr r))

/-- The whole run, with each read of a hidden stream as a call. -/
def exposedLaid (A : K.Reader Y α) : K.Turning Y α :=
  Prod.fst <$> A.serve (openedLaid X S F fill) (.first (Classical.arbitrary _), none)

/-- **The engine with keys, pages and own lists that are not sent back.** Hidden keys are uniform. Those in `T` are random functions
already, and all others give their streams by `F`. With `T = ∅` all streams of hidden keys come from `F`. -/
def laid (T : Finset G.KeyName) (A : K.Reader Y α) : PMF α := (unif K.Keys).bind fun k => (unif K.Streams).bind fun r =>
  Y.oracle.law ((exposedLaid X S F fill A).via (Keyed.answering fun l => if K.keyOf l ∈ T then r l else F (k (K.keyOf l)) l))

/-- **The solver for the hidden key `a`.** It is that of `solver`, on this run. -/
def solverLaid (T : Finset G.KeyName) (a : G.KeyName) (A : K.Reader Y Prop) : K.Turning Y Prop :=
  Keyed.toKey F K.keyOf T (hiddenKeys S) a (exposedLaid X S F fill A)

/-- The sum of the PRF terms, one for each hidden key outside `T`. -/
def termsLaid (T : Finset G.KeyName) (A : K.Reader Y Prop) : ℝ :=
  ∑ a ∈ hiddenKeys S \ T, Keyed.prf Y.oracle F (solverLaid X S F fill T a A)

/-- The calls of such an environment as calls of a world with pages, by `dress`. -/
def dressPaged (g : K.Streams) : (c : KCall K ⊕ Y.Raw) → Prog (G.Call ⊕ Y.Raw) (Two (Call.Ans G) Y.Ans) (Two (KCall.Ans K) Y.Ans c)
  | .inl c => (dress S F g c).via fun c' => call (R := Two (Call.Ans G) Y.Ans) (.inl c')
  | .inr r => call (R := Two (Call.Ans G) Y.Ans) (.inr r)

/-- **The ideal world:** simulator and functionality behind the layer for own lists, with the first coin through pages, and with uniform
streams of hidden keys beside them. -/
def idealLaid (M : G.Program → G.Matching) (A : K.Reader Y α) : PMF α :=
  (unif K.Streams).bind fun g => (Y.world (filledStart X M) (jointFilled X M fill)).law (A.via (dressPaged S F g))
end Worlds

/-- A class of calls that name keys, among the calls of such an environment. -/
def Paging.mark (Y : G.Paging) (o : KCall K → Bool) : KCall K ⊕ Y.Raw → Bool := Sum.elim o fun _ => false

/-- The input of a start that the party takes. -/
def Paging.takes (Y : G.Paging) : (c : KCall K ⊕ Y.Raw) → Two (KCall.Ans K) Y.Ans c → Option G.Name
  | .inl c, a => KCall.taken c a
  | .inr _, _ => none

/-- The environment keeps to the counts, and it makes at most `p` calls for digests and pages. -/
def Counts.Laid (N : Counts) (p : ℕ) {Y : G.Paging} {α : Type} (A : K.Reader Y α) : Prop :=
  N.Under (fun o => Y.mark (KCall.mark o)) Y.takes A ∧ A.Calls Sum.isRight p

end Setting
namespace Keyed
open Setting

/-- **Theorem 1 with keys, pages and own lists that are not sent back,** for each rule `fill`. The bound is `ε_run` and the price of
reading, both with the `p` new calls among the calls of the hash, the price of pages for each world, and the sum of the PRF terms. -/
def RealizesLaid : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M →
  ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (K : G.Keying) (δ : ℝ) (apart : ℕ), K.Reads X δ apart → ∀ (F : K.Fn) (S : Finset G.Sets), G.plus ∈ S →
  ∀ T ⊆ hiddenKeys S, ∀ (fill : G.Fill) (Y : G.Paging) (δ' : ℝ), Y.Near δ' →
  ∀ (A : K.Reader Y Prop) (N : Counts) (m p : ℕ), N.Laid p A → A.Calls (Y.mark (KCall.mark Call.reads)) m →
    |(laid X S F fill T A True).toReal - (idealLaid X S F fill M A True).toReal| ≤
      bound X { N with hashes := N.hashes + p } k link + G.readCost { N with hashes := N.hashes + p } m δ apart +
        2 * G.pageCost N p δ' + |termsLaid X S F fill T A|

/-- **At the sizes of `AtSize` or `AtSizePaired`,** under the caps of `Counts.Capped` with the new calls among the calls of the hash, an
answer for the coin within `2⁻²⁶⁰` of uniform, and refused strings that cost at most `2⁻¹²⁹` in all. The PRF terms get no figure, and
they can be far larger than the rest. -/
def LaidAtSize : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M →
  ∀ l, (G.Sized l ∨ G.Paired l) → G.Rings l X.used →
  ∀ (K : G.Keying) (δ : ℝ), K.Reads X δ 1 → ∀ (F : K.Fn) (S : Finset G.Sets), G.plus ∈ S →
  ∀ T ⊆ hiddenKeys S, ∀ (fill : G.Fill) (Y : G.Paging), Y.Near (1 / 2 ^ 260) →
  ∀ (A : K.Reader Y Prop) (N : Counts) (m p : ℕ), N.Laid p A → Counts.Capped { N with hashes := N.hashes + p } X →
    A.Calls (Y.mark (KCall.mark Call.reads)) m → G.perStep * m * δ ≤ 1 / 2 ^ 129 →
    |(laid X S F fill T A True).toReal - (idealLaid X S F fill M A True).toReal| <
      1 / 2 ^ 120 + 1 / 2 ^ 127 + |termsLaid X S F fill T A|

/-- **With one way to read, the run is the real world of `RealizesPagedFilled`** on the tables of values that the streams give. -/
def LaidOnTables : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile), X.Shaped → ∀ (K : G.Keying) (P : G.Program), K.Alike X P →
  ∀ (F : K.Fn) (S : Finset G.Sets), G.plus ∈ S → ∀ (fill : G.Fill) (Y : G.Paging) (g : K.Streams) (α : Type) (A : K.Reader Y α),
  Y.oracle.law ((exposedLaid X S F fill A).via (answering g)) =
    (Y.world (.pure (.first (Answers.table fun u => K.read P u (g (.inl u))))) (filling X fill)).law (A.via (dressPaged S F g))

/-- **The calls of a solver.** It asks its challenge only for labels of its key `a`, and at most `perKey a` times for each call of the
environment that may read a stream. Each call of the hash that the bound of Theorem 1 counts costs at most one digest and all pages, and
each new call costs one call. So for programs of the stated shape and at the caps of `LaidAtSize` the solver makes at most
`(1 + count) 2¹²⁸` calls of the oracle. The number `m` here is not that of `RealizesLaid`: it also counts reads under labels of other
steps, which no premise there bounds. -/
def QueriesLaid : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (K : G.Keying) (F : K.Fn) (S : Finset G.Sets) (fill : G.Fill)
  (Y : G.Paging) (T : Finset G.KeyName) (a : G.KeyName) (A : K.Reader Y Prop),
  (solverLaid X S F fill T a A).Calls (Sum.elim (fun _ => false) fun l => K.keyOf l ≠ a) 0 ∧
  (∀ m, A.Calls (Y.mark KCall.reads) m → (solverLaid X S F fill T a A).Calls Sum.isRight (perKey a * m)) ∧
  (X.Shaped → ∀ (N : Counts) (p : ℕ), N.Laid p A →
    (solverLaid X S F fill T a A).Calls Sum.isLeft ((1 + Y.count) * N.calls G + p))

end Keyed
end SeedEngine
