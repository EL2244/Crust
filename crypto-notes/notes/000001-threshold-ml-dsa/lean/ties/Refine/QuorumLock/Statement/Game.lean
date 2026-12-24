import Refine.QuorumLock.Statement

/-! # The hiding game, played with the translated calls

The adversary deals slots, asks honest parties to lock strings and calls the hashes. A host runs the translated inner `deal` and
`lock` on outside calls that read the model's tables. The reduction `toModel` runs the adversary once in the model's game,
with no further hash call, so the model's bound holds for the game here, beside a bound on the chance that the seed of an honest
party is zero, which `lock` refuses. Votes count by the message that a digest names.
On an `Exact` stage this is by digest, and the hashes are uniform functions.

Where the game is kinder than a real run. The two costs are for `Q` hash calls, and Lean proves neither.
* *Instances.* Each digest names one slot before the game starts, and a lock is offered only on a string whose digest
  names its own slot. With one instance these are all strings. With many instances and a digest like the crate's, which
  should take each value at each instance, they are a part that was fixed ahead. So for messages chosen during the run
  the bound is for one instance, while the seed of a party serves all.
* *Digests.* To count votes by message, with many instances and free messages, costs `Q^2 / 2^385`. This passes the model's
  `Q / 2^206` at `Q = 2^179` and is `1/2` at `Q = 2^192`.
* *The dealer's seed.* The host draws the polynomials as the model does and hands their words to `deal`. That a hash of a
  secret seed gives such a draw costs `Q / 2^256`.
* *One use.* The host ignores a second dealing of a slot, keeps the shares, and gives each to `lock` once. No share is
  stored, loaded or sent, and all slots have one setting. The host runs the inner `deal`, and `PublicHides` in `Statement.Stored`
  plays the game on the public calls.
* *The hashes.* The adversary reads the tables uncut. Inputs that name no party of the committee or a payload of another
  length are not offered, since no honest call makes them. Nor is a lock with such a payload, which the code refuses.
The model's own limits stay (`QuorumLock.Statement.Hiding`). -/

namespace Refine.QuorumLock
open Aeneas Aeneas.Std Result Common Function
open quorum_lock (Params Ext)
open quorum_lock.share (Share)
open _root_.QuorumLock hiding Params Vote
open scoped Classical
variable {P : _root_.QuorumLock.Params}

/-- What the game needs beside the model's parameters: the setting, the function for digests, the outside calls in each
world, and the words that stand for the coefficients of a slot. -/
structure Stage (P : _root_.QuorumLock.Params) where
  U : P.F
  R : Reading P
  p : Params
  digest : Seed → List U8 → Digest
  X : World P → Ext
  words : Polys P → alloc.vec.Vec Elem

/-- The premises on a stage. -/
structure Stage.Good (S : Stage P) : Prop where
  root : Root S.U
  sized : Sized S.p P.K (P.N - P.f) P.f
  parties : Set.range S.R.index = Set.Iio S.p.n.val
  reads : ∀ w, ∃ H, Plays S.U (S.X w) S.p H ∧ H.digest = S.digest ∧ ∀ d, ReadsTable S.U (S.X w) S.R H S.p w d
  words : ∀ Φ, AllReduced (S.words Φ).val ((P.K + 1) * (P.N - P.f) * (P.f + 1)) ∧
    ∀ k l e, Φ k l e = elem S.U (S.words Φ).val[(k.val * (P.N - P.f) + l.val) * (P.f + 1) + e.val]!

/-- The stage reads the hashes as random oracles: two digests name different entries, and seeds, salts and strings of one
length correspond one to one with the model's values. The claims below hold without this, but `erased` is small only where
few seeds read as zero, as here. -/
structure Stage.Exact (S : Stage P) : Prop where
  names : S.R.names.Injective
  seed : S.R.seed.Bijective
  salt : S.R.salt.Bijective
  string : S.R.string.Injective
  onto : ∀ x (l : List U8), l.length = (S.R.string x).length → l ∈ Set.range S.R.string

/-- The adversary's calls: an entry of the tables, polynomials for a slot as in the model's game with a dealer, and a lock
on a string `m` whose digest names the slot. -/
inductive Ask (S : Stage P)
  | hash (q : Query P) (h : q.isHash ∨ ∃ s g, q = .multHash s g)
  | deal (s : P.Slot) (Ψ : Polys P)
  | lock (s : P.Slot) (i : P.Honest) (m payload : Slice U8) (x : P.Payload) (h : S.R.Fills S.p x payload.val)
      (named : (S.R.names (S.digest (S.R.inst s) m.val)).1 = s)

/-- A reply: the entry of a table, or the string that a lock sends. -/
abbrev Reply (P : _root_.QuorumLock.Params) := Answer P × Option (List U8)

variable (S : Stage P)
/-- The calls that the model counts as `Qh`. -/
def Ask.isHash : Ask S → Bool
  | .hash q _ => q.isHash
  | _ => false
/-- The calls that the model counts as `Qm`: those for multipliers, and the locks. -/
def Ask.isMult : Ask S → Bool
  | .hash q _ => q.isMult
  | .deal .. => false
  | .lock .. => true

/-- The value that a call returns, if it returns. -/
noncomputable def value {α : Type} (r : Result α) : Option α := if h : ∃ a, r = ok a then some h.choose else none

/-- The share of party `i` from the translated inner `deal`, when the dealer's hash returns the words of `Φ`. -/
noncomputable def Stage.dealt (w : World P) (s : P.Slot) (Φ : Polys P) (i : P.Honest) : Option Share :=
  (value (@quorum_lock.share.deal { S.X w with hash_coefficients := fun _ _ _ => ok (S.words Φ) } S.p (S.R.inst s)
    (.repeat _ 0#u8))).bind (·.val[S.R.index i]?)

/-- The string that the translated `lock` sends, with the seed of party `i`. -/
noncomputable def Stage.locked (w : World P) (i : P.Honest) (m payload : Slice U8) (share : Share) : Option (List U8) :=
  match value (@Share.lock (S.X w) share m payload (S.R.seed (w.seed i))) with
  | some (.Ok b) => some b.val
  | _ => none

/-- **The game on the code.** The state holds the world and, for each slot that was dealt, the shares not yet used. -/
noncomputable def played : Env (Ask S) fun _ => Reply P where
  σ := World P × (P.Slot → Option (P.Honest → Option Share))
  start := do pure (⟨0, ← unif _, ← unif _, ← unif _⟩, fun _ => none)
  answer
    | .hash q _, (w, st) => .pure (((w.step {} q).1, none), w, st)
    | .deal s Ψ, (w, st) =>
      if st s = none then (unif {Φ : Polys P // Same Ψ Φ}).map fun Φ => (({}, none), w, update st s (some (S.dealt w s Φ.1)))
      else .pure (({}, none), w, st)
    | .lock s i m payload .., (w, st) =>
      .pure (({}, ((st s).bind (· i)).bind (S.locked w i m payload)), w, update st s ((st s).map (update · i none)))

/-- **The reduction.** A lock becomes the model's lock on the message that the digest names, and a request for each tag.
The reply is the one string that shows these answers, so the payload enters through the model's game only. -/
noncomputable def toModel : Ask S → Prog (DealtQuery P) (fun _ => Answer P) (Reply P)
  | .hash q _ => (·, none) <$> call (.inl q)
  | .deal s Ψ => (·, none) <$> call (.inr (s, Ψ))
  | .lock s i m _ x .. => do
    let a ← call (.inl (.lock s i (S.R.names (S.digest (S.R.inst s) m.val)).2 x))
    let t ← each _ fun k => call (.inl (.tag s i ((Fintype.equivFin P.Party).symm k)))
    pure ({}, a.vote.map fun M => Classical.epsilon fun b => Shows S.U S.R S.p b M fun j => (t (Fintype.equivFin _ j)).out)

/-- A bound on the chance that the seed of some honest party is zero: `N` times the share of seeds that read as zero. One
seed in `2^256` does so on an `Exact` stage. -/
noncomputable def Stage.erased : ℝ :=
  P.N * ({σ | ∀ y ∈ (S.R.seed σ).val, y = 0#u8}.ncard / Fintype.card P.Seed)

/-- **Hiding on the code.** The game on the code differs from the model's real game with a dealer behind the reduction by at
most `erased`, since both agree while no honest seed is zero. So it differs from the ideal game, where a simulator makes votes without the payloads below a
quorum (`N - f` voters for one message in a slot, with all corrupt parties counted), by the model's loss and `erased` at most, if at most `f` parties are corrupt. -/
def CodeHides : Prop :=
  ∀ (P : _root_.QuorumLock.Params) (S : Stage P) (A : Prog (Ask S) (fun _ => Reply P) Prop), S.Good →
    |(played S).Pr A - (realDealt P).Pr (A.via (toModel S))| ≤ S.erased ∧
    ∀ Qh Qm : ℕ, P.Valid → A.Calls (Ask.isHash S) Qh → A.Calls (Ask.isMult S) Qm →
      |(played S).Pr A - (idealDealt P).Pr (A.via (toModel S))| ≤ loss P Qh Qm + S.erased

/-- **An honest dealer is a case of the game.** If the polynomials given for a slot are uniform, so are those that the host
draws, and both have the same rows and columns at the corrupt parties. In the design's field each choice of polynomials has exactly one list of
reduced words, so uniform words give uniform polynomials. -/
def DealerDraws : Prop :=
  (∀ P, ((unif (Polys P)).bind fun Ψ => (unif {Φ : Polys P // Same Ψ Φ}).map (·.1)) = unif (Polys P)) ∧
  ∀ (F : Type) [Field F] (U : F) (K T f : ℕ) (Φ : Coeffs F K T f), Root U → (∀ y, ∃ a, Reduced a ∧ elem U a = y) →
    ∃! a : List Elem, AllReduced a ((K + 1) * T * (f + 1)) ∧ ∀ k l e, Φ k l e = elem U a[(k.val * T + l.val) * (f + 1) + e.val]!

end Refine.QuorumLock
