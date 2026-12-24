import Common.Hops.Gains
import Common.MLDSA
import Common.OracleGames.Proof.RelayComp
import Quantum.Statement.Model
/-! # Graupel's reductions: commitments that are opened late

A party commits by calling the commitment oracle on a context and a random opener of 48 bytes. The oracle gives the
commitment, of 64 bytes, and a stream. For the coin the stream holds the party's piece. For w the party sends its
value plus the stream, and the files call this sum the body.

The layer `toHanded` answers this oracle itself, with the routines of `State`. A commitment of an honest party is a
uniform digest and needs no opener. The opener is drawn at the opening, and the oracle is programmed there. At all
other points the stream is a function of the context and the commitment (`factored`), so the layer can read the stream
of a corrupt party from its commitment alone.

In the code a stem is a context, a seed is an opener, a lot is the act of committing, and a handle names one
commitment of an honest party. The claims read the definitions from `Setup` to `Ora.Ans`, `passes`, those from `Cell`
to `State.test`, and those from `Own` to `factored`. The rest states the games and the steps by which the proof moves
from real commitments to these routines. -/
open Common.SmallRange
noncomputable section
namespace Graupel.Proof.Commit
open Classical Function Common
open Common (Game Gains Layer onBelow)
open Common.Hop (Caller)

/-- The setting: the contexts of commitments (`Stem`) with a finite set of kinds, the other oracles `O` with their answers
and distributions, the group of streams, and the cap `runs` on honest commitments of each kind. -/
structure Setup where
  (Stem Kind O Stream : Type) (VO : O → Type) (νO : (z : O) → PMF (VO z)) (kind : Stem → Kind) (runs : ℕ)
  [kinds : Fintype Kind] [group : AddCommGroup Stream] [values : Fintype Stream]
attribute [instance] Setup.kinds Setup.group Setup.values
variable (S : Setup)
/-- The name of one honest commitment: a kind and a number below `runs`. -/
abbrev Handle := S.Kind × Fin S.runs
/-- An answer of the commitment oracle: the commitment and the stream. -/
abbrev Value := Dig × S.Stream
/-- A call of one of the other oracles, or of the commitment oracle at a context and an opener. -/
abbrev Ora := S.O ⊕ S.Stem × Seed
/-- The answers to these calls. -/
abbrev Ora.Ans : Ora S → Type := Two S.VO fun _ => Value S
/-- The calls of the games on commitments: an oracle call, a commitment under a handle (with a value to hide, or none),
its opening, and the test of an opener against a commitment. Used in the proof alone. -/
inductive Call
  | ora (z : Ora S) | lot (h : Handle S) (st : S.Stem) (v : Option S.Stream) | opens (h : Handle S)
  | test (st : S.Stem) (c : Dig) (seed : Seed)
/-- A commitment comes with the body if a value is hidden, an opening gives the opener, and a test that passes gives the
stream. Used in the proof alone. -/
abbrev Call.Reply : Call S → Type
  | ora z => z.Ans S | lot .. => Option (Dig × Option S.Stream) | opens _ => Option Seed | test .. => Option S.Stream
/-- Marks the oracle calls. Used in the proof alone. -/
def Call.isOra {S : Setup} : Call S → Bool | ora _ => true | _ => false
/-- Marks the tests. Used in the proof alone. -/
def Call.tests {S : Setup} : Call S → Bool | test .. => true | _ => false
/-- The stream of the answer `y`, if its commitment is `c`. -/
def passes {S : Setup} (c : Dig) (y : Value S) : Option S.Stream := if y.1 = c then some y.2 else none

/-- The state of a handle in the real game: unused, committed with its opener, or opened. Used in the proof alone. -/
inductive Kept | new | sealed (seed : Seed) | opened
/-- The real answers. A commitment draws the opener first and calls the oracle on it, and a test calls the oracle. Used in
the proof alone. -/
def realHost : (x : Call S) → (Handle S → Kept) → Prog (Ora S) (Ora.Ans S) (x.Reply × (Handle S → Kept))
  | .ora z, s => (·, s) <$> call z
  | .lot h st v, s => match s h with
    | .new => if S.kind st = h.1 then do
        let seed ← sample (unif Seed); let y ← call (Sum.inr (st, seed))
        pure (some (y.1, v.map (y.2 + ·)), update s h (.sealed seed))
      else pure (none, s)
    | _ => pure (none, s)
  | .opens h, s => match s h with
    | .sealed seed => pure (some seed, update s h .opened)
    | _ => pure (none, s)
  | .test st c seed, s => (fun y => (passes c y, s)) <$> call (Sum.inr (st, seed))
/-- The game with real commitments. Used in the proof alone. -/
def real : Game Unit (Call.Reply S) Bool :=
  .on (laws S.νO fun _ => unif (Value S)) (pure ((), fun _ => .new)) (realHost S) fun b _ => pure b

/-- A point at which an answer of the commitment oracle is drawn: a context with an opener, or a handle with a context.
The second form serves calls on an opener that the handle has shown, at a context of the same kind other than its own. -/
abbrev Cell := (S.Stem × Seed) ⊕ Handle S × S.Stem
/-- The context of a point. -/
def Cell.stem {S : Setup} : Cell S → S.Stem | .inl c => c.1 | .inr c => c.2
/-- The state of a handle when openers are drawn late: unused, committed in a context with a commitment, or opened with
the answer that was programmed. -/
inductive Stage | new | sealed (st : S.Stem) (c : Dig) | opened (st : S.Stem) (y : Value S)
/-- The state of each handle, the openers shown so far in order, the pairs of context and commitment that tests named, and
the commitments drawn so far. The flags `stray` and `clash` mark two rare events for the games of the proof, and no
reply or output of a reduction depends on them. -/
structure State where
  (stage : Handle S → Stage S) (shown : List (Handle S × Seed)) (named : List (S.Stem × Dig)) (drawn : List Dig)
  (stray clash : Bool)
/-- No handle is used. -/
def State.start : State S := ⟨fun _ => .new, [], [], [], false, false⟩
variable {S}
namespace State
variable (s : State S)
/-- Where a call at a context and an opener is answered: by the answer that an opening programmed there, or else at a
point of `Cell`. It searches the list of all openers shown so far, at each call. -/
def place (st : S.Stem) (seed : Seed) : Value S ⊕ Cell S :=
  match s.shown.find? fun p => p.2 = seed ∧ S.kind st = p.1.1 with
  | none => .inr (.inl (st, seed))
  | some p => match s.stage p.1 with
    | .opened st' y => if st' = st then .inl y else .inr (.inr (p.1, st))
    | _ => .inr (.inr (p.1, st))
/-- An honest commitment `c` in this context is not yet opened. -/
def Waits (st : S.Stem) (c : Dig) : Prop := ∃ h, s.stage h = .sealed st c
/-- The test concerns an honest commitment that is not yet opened, or an opened one with an opener at which nothing was
programmed. -/
def Bars (st : S.Stem) (c : Dig) (seed : Seed) : Prop :=
  s.Waits st c ∨ (∃ h x, s.stage h = .opened st (c, x)) ∧ (s.place st seed).isRight
variable {Z : Type} {V : Z → Type} (cell : Cell S → Prog Z V (Value S))
/-- A call of the commitment oracle. -/
def read (st : S.Stem) (seed : Seed) : Prog Z V (Value S) := (s.place st seed).elim pure cell
/-- Commits under an unused handle of the right kind, with no oracle call: it draws the commitment from `first`, and a
uniform body if `masked` holds. It sets `clash` if a test named this commitment in this context, or if it was drawn
before. A request under any other handle is refused. -/
def lot (first : PMF Dig) (h : Handle S) (st : S.Stem) (masked : Bool) : Prog Z V (Option (Dig × Option S.Stream) × State S) :=
  match s.stage h with
  | .new => if S.kind st = h.1 then do
      let c ← sample first; let b ← sample (if masked then (unif S.Stream).map some else pure none)
      pure (some (c, b), { s with stage := update s.stage h (.sealed st c), drawn := c :: s.drawn
                                  clash := s.clash || decide ((st, c) ∈ s.named ∨ c ∈ s.drawn) })
    else pure (none, s)
  | _ => pure (none, s)
/-- Opens a commitment: it draws a uniform opener and programs the oracle there to give the commitment and the stream `x`.
It is refused unless the handle holds a commitment that is not yet opened. -/
def opens (h : Handle S) (x : S.Stream) : Prog Z V (Option Seed × State S) :=
  match s.stage h with
  | .sealed st c => (fun seed => (some seed,
      { s with stage := update s.stage h (.opened st (c, x)), shown := s.shown ++ [(h, seed)] })) <$> sample (unif Seed)
  | _ => pure (none, s)
/-- Tests an opener against a commitment. If `guard` holds, a barred test (`Bars`) fails with no call. Any other test
reads the oracle and gives the stream if the commitment fits, and it sets `stray` if a barred test passes at a point
that was not programmed. -/
def test (guard : Bool) (st : S.Stem) (c : Dig) (seed : Seed) : Prog Z V (Option S.Stream × State S) :=
  if guard ∧ s.Bars st c seed then pure (none, { s with named := (st, c) :: s.named }) else
    (fun y => (passes c y, { s with named := (st, c) :: s.named
                                    stray := s.stray || decide (s.Bars st c seed ∧ (s.place st seed).isRight ∧ y.1 = c) })) <$>
      s.read cell st seed
end State
/-- The state with the stream that each body fixes. Used in the proof alone. -/
abbrev Late (S : Setup) := State S × (Handle S → Option S.Stream)
/-- The answers with late openers. An opening programs the body less the hidden value, or a uniform stream if no value is
hidden. Used in the proof alone. -/
def lateHost {Z : Type} {V : Z → Type} (other : (z : S.O) → Prog Z V (S.VO z)) (cell : Cell S → Prog Z V (Value S))
    (first : Handle S → PMF Dig) (guard : Bool) : (x : Call S) → Late S → Prog Z V (x.Reply × Late S)
  | .ora (.inl z), s => (·, s) <$> other z
  | .ora (.inr c), s => (·, s) <$> s.1.read cell c.1 c.2
  | .lot h st v, s => (fun r => (r.1, r.2, r.1.elim s.2 fun y => update s.2 h (y.2.bind fun b => v.map (b - ·)))) <$>
      s.1.lot (first h) h st v.isSome
  | .opens h, s => (s.2 h).elim (sample (unif S.Stream)) pure >>= fun x => (fun r => (r.1, r.2, s.2)) <$> s.1.opens h x
  | .test st c seed, s => (fun r => (r.1, r.2, s.2)) <$> s.1.test cell guard st c seed
variable (S)
/-- The answers of the other oracles and of the points of `Cell`. Used in the proof alone. -/
abbrev Mid : S.O ⊕ Cell S → Type := Two S.VO fun _ => Value S
/-- Each point of `Cell` has a uniform commitment and stream. Used in the proof alone. -/
def Mid.dist : (z : S.O ⊕ Cell S) → PMF (Mid S z) := laws S.νO fun _ => unif (Value S)
/-- The late answers over these oracles. Used in the proof alone. -/
def midHost := lateHost (V := Mid S) (fun z => call (Sum.inl z)) fun c => call (Sum.inr c)
/-- A game with late openers, whose verdict `fin` reads the caller's output and the last state. Used in the proof alone. -/
def boxed (guard : Bool) (fin : Bool → State S → Bool) : Game Unit (Call.Reply S) Bool :=
  .on (Mid.dist S) (pure ((), .start S, fun _ => none)) (midHost S (fun _ => unif Dig) guard) fun b s => pure (fin b s.1)
/-- Late openers, with all tests run. Used in the proof alone. -/
def late := boxed S false fun b _ => b
/-- The same game, won if `stray` is set. Used in the proof alone. -/
def strayed := boxed S false fun _ s => s.stray
/-- The same game, won if `clash` is set. Used in the proof alone. -/
def clashed := boxed S false fun _ s => s.clash
/-- Late openers with barred tests refused, and lost if `clash` is set. Used in the proof alone. -/
def guarded := boxed S true fun b s => b && !s.clash
/-- The private oracles of a layer that answers the commitment oracle: a commitment for each point of `Cell`, and a stream
for each context and commitment. -/
abbrev Own := Cell S ⊕ S.Stem × Dig
/-- The answers of these two oracles. -/
abbrev Own.Ans : Own S → Type := SmallRange.Cell (Cell S) Dig fun _ : S.Stem => S.Stream
/-- Both are uniform. -/
def Own.dist : (z : Own S) → PMF (z.Ans S) | .inl _ => unif Dig | .inr _ => unif S.Stream
/-- The answer at a point, by two private calls: first the commitment, then the stream at the context and that commitment. -/
def factored (c : Cell S) : Prog (Own S) (Own.Ans S) (Value S) :=
  .ask (.inl c) fun y => .ask (.inr (c.stem, y)) fun x => .ret (y, x)
/-- The answers of the other oracles and of the two private ones. Used in the proof alone. -/
abbrev Low : S.O ⊕ Own S → Type := Two S.VO (Own.Ans S)
/-- The late answers with barred tests refused and streams read through `factored`. Used in the proof alone. -/
def lastHost := lateHost (V := Low S) (fun z => call (Sum.inl z)) (fun c => (factored S c).via fun z => call (Sum.inr z))
  (fun _ => unif Dig) true
/-- The last game on commitments, which is lost if `clash` is set. Used in the proof alone. -/
def last : Game Unit (Call.Reply S) Bool :=
  .on (laws S.νO (Own.dist S)) (pure ((), .start S, fun _ => none)) (lastHost S) fun b s => pure (b && !s.1.clash)

/-- The count of handles of one kind over the count of openers. Used in the proof alone. -/
def eSeed : ℝ := S.runs / 2 ^ 384
/-- The count of handles of one kind over the count of commitments. Used in the proof alone. -/
def eSeal : ℝ := S.runs / 2 ^ 512
/-- The price of two handles with one opener. Used in the proof alone. -/
def twoSeeds : ℝ := Fintype.card (Handle S) ^ 2 / 2 ^ 385
/-- The price of a drawn commitment that one of `n` tests named or another handle drew. Used in the proof alone. -/
def twoSeals (n : ℕ) : ℝ := Fintype.card (Handle S) * (n + Fintype.card (Handle S)) / 2 ^ 512
/-- The terms `x` and `e` bound what `A` gains in the game SmallRange on first parts of 64 bytes, behind a relay with `k`
calls for each oracle call and `n` calls of its own. Used in the proof alone. -/
def Parts {I Q α : Type} {R : Q → Type} (o : Q → Bool) (A : I → Prog Q R α) (x e : ℕ → ℕ → ℝ) : Prop :=
  ∀ k n, Resists (Frame.mark o) (framed A) k n (2 ^ 512) (x k n) (e k n)
/-- Such a term for `q` calls in superposition in `d` layers and `h` classical calls. Used in the proof alone. -/
def deep (q d h k n : ℕ) : ℝ :=
  2 * Real.pi * √(3 * (2 * k * q + (n + k * h)) / 2 ^ 512) * (2 * k * √(d * q) + (n + k * h))
/-- `Parts` follows from bounds on gains, holds for quantum adversaries with `deep`, and passes through layers. Used in
the proof alone. -/
def Parted : Prop := ∀ (I Q α : Type) (R : Q → Type) (o : Q → Bool),
  (∀ (A : I → Prog Q R α) (v : Gains), v.Bounds o A → Parts o A (fun _ _ => 0) fun k n => v.factor k n (2 ^ 512)) ∧
  (∀ (A : Quantum.Attacker I Q R α) q d h, A.Caps o 1 q d h → Parts o A.shadow (deep q d h) fun _ _ => 0) ∧
  ∀ (I' Q' α' : Type) (R' : Q' → Type) (L : Layer I R α I' R' α') o' c A n₀ x e, Nonempty L.σ → L.Profile o o' c →
    L.Own o (onBelow o') A n₀ → Parts o A x e →
    Parts o' (L.run A) (fun k n => x (c k) (n + k * n₀)) fun k n => e (c k) (n + k * n₀)
/-- The steps from `real` to `last`, each with its price, for a caller with at most `n` tests. Used in the proof alone. -/
def Steps : Prop := ∀ (S : Setup) B (n : ℕ), Law.Calls Call.tests (B ()) n →
  (∀ v : Gains, v.Bounds Call.isOra B →
    Near ((real S).chance B) ((late S).chance B) (v.hideX 1 n (eSeed S)) (v.hideE 1 n (eSeed S) + twoSeeds S) ∧
    (strayed S).chance B ≤ max 0 (v.search 1 n (eSeal S))) ∧ (clashed S).chance B ≤ twoSeals S n ∧
  (late S).chance B ≤ (guarded S).chance B + ((strayed S).chance B + (clashed S).chance B) ∧
  ∀ x e, Parts Call.isOra B x e → Near ((guarded S).chance B) ((last S).chance B) (x 1 n) (e 1 n)
/-- The steps joined in one bound. Used in the proof alone. -/
def Bound : Prop := ∀ (S : Setup) B (n : ℕ) (v : Gains) x e, Law.Calls Call.tests (B ()) n →
  v.Bounds Call.isOra B → Parts Call.isOra B x e → 0 ≤ v.hideE 1 n (eSeed S) → 0 ≤ x 1 n → 0 ≤ e 1 n →
  Near ((real S).chance B) ((last S).chance B) (v.hideX 1 n (eSeed S) + x 1 n)
    (v.hideE 1 n (eSeed S) + twoSeeds S + (max 0 (v.search 1 n (eSeal S)) + twoSeals S n) + e 1 n)
/-- What the routines give for each fixed table of the private oracles. A test on a commitment that waits fails, and a
test that passes gives a programmed stream at its shown opener, or the table's stream at a commitment of no honest
party. A commitment that was named or drawn before sets `clash`, and the reply to a commitment does not depend on the
hidden value. Used in the proof alone. -/
def Knows : Prop := ∀ (S : Setup) (g : ∀ z, Own.Ans S z) (s : State S),
  (∀ st c seed, ∀ r ∈ (fixed g (s.test (factored S) true st c seed)).support, (s.Waits st c → r.1 = none) ∧ ∀ x, r.1 = some x →
    (∃ h, (h, seed) ∈ s.shown ∧ s.stage h = .opened st (c, x)) ∨
    (x = g (.inr (st, c)) ∧ ¬ s.Waits st c ∧ ∀ h y, s.stage h ≠ .opened st (c, y))) ∧
  (∀ h st masked, ∀ r ∈ (fixed g (s.lot (unif Dig) h st masked)).support, ∀ y, r.1 = some y →
    (st, y.1) ∈ s.named ∨ y.1 ∈ s.drawn → r.2.clash) ∧
  ∀ f h st v v', (fun r => (r.1, r.2.1)) <$> lastHost S (.lot h st (some v)) (s, f) =
    (fun r => (r.1, r.2.1)) <$> lastHost S (.lot h st (some v')) (s, f)
end Graupel.Proof.Commit
