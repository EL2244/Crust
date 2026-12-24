import Nunatak.Band.Statement.Protocol
import Common.Tools.Coupled
import Common.Laws
import LowerBounds.Exact.Proof.Law
/-! # The hosts that the proof of the protocol's reduction compares

All are laws of one step, in the world with a fixed hash and a fixed ExpandA.

* The *real* parties are those of the game.
* The *ideal* parties differ in three places. An honest signer refuses an opening of a corrupt signer that differs from the
  true one, whatever its tag, as it does on a failed tag. Where an attempt whose hidden piece is not `C` is settled,
  the offsets are a fresh uniform value, kept in the table of `G` only if the table has no value at the point; an honest
  signer later reads the offsets of its attempt and not the table. And the dealer refuses each request until the other
  signer has taken a message.
* Beside the state, a record keeps each false opening that an honest signer checked, whether an attempt was settled
  while `G` already had a value at its point, the points that the forger asked of `G`, and the strings that its early requests
  named.

The real and ideal parties agree until a recorded opening passes its check, such a settling happens, or an early request
names the true string (`Bad`). -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete)
open LowerBounds.Exact (law)

/-! ## The world and its laws -/

/-- The world with the fixed hash `H` and the fixed ExpandA `E`. -/
abbrev PW (H : Bytes → Out) (E : Rho → Mat) : World := .plain H E

section
variable (H : Bytes → Out) (E : Rho → Mat) {α β : Type}
/-- The law of a program of this world. -/
def lawW (p : (PW H E).Prog α) : PMF α := law p
theorem lawW_pure (b : α) : lawW H E (pure b) = PMF.pure b := LowerBounds.Exact.law_pure b
theorem lawW_map (f : α → β) (p : (PW H E).Prog α) : lawW H E (f <$> p) = (lawW H E p).map f :=
  LowerBounds.Exact.law_map f p
theorem lawW_bind (p : (PW H E).Prog α) (f : α → (PW H E).Prog β) :
    lawW H E (p >>= f) = (lawW H E p).bind fun a => lawW H E (f a) := LowerBounds.Exact.law_bind p f
theorem lawW_sample_bind (q : PMF β) (f : β → (PW H E).Prog α) :
    lawW H E (sample q >>= f) = q.bind fun b => lawW H E (f b) := LowerBounds.Exact.law_sample_bind q f
theorem lawW_sample (q : PMF α) : lawW H E (sample q) = q := LowerBounds.Exact.law_sample q
end

/-! ## Attempts that are settled -/

variable {M : Mac}

/-- The piece that `P*` lacks in the roles of an attempt. -/
def AttemptRec.hidden (c : Corruption) (t : AttemptRec M) : Piece := lackedBy (c.role t.roles)

/-- An attempt is *settled* once every honest signer has taken a message, and two honest signers the same one. -/
def Settled (c : Corruption) (t : AttemptRec M) : Prop :=
  ∀ i : Signer, ¬ c.At t.roles (roleOf i) →
    t.message i ≠ none ∧ (¬ c.At t.roles (roleOf i.rev) → t.message i.rev = t.message i)

/-- The point of `G` for attempt `j`. -/
def pointOf (j : ℕ) (t : AttemptRec M) : Point := (j, fun k => (t.own k).2)

/-! ## The ideal parties -/

/-- The read of `G` where the ideal parties settle an attempt. If `fresh`, a uniform value, kept in the table only where it
has none; else the table's value, as for the real parties. -/
def lookupI {Q : Type} {R : Q → Type} (fresh : Bool) (T : Table) (x : Point) : Prog Q R (Offsets × Table) :=
  if fresh then (fun ζ => (ζ, if T x = none then update T x (some ζ) else T)) <$> sample (unif Offsets)
  else lookup T x

section Ideal
variable (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- The ideal parties. Steps 1 and 2 and requests differ from the real ones as the file's head says, and every other step is
real. -/
def partiesI : (x : W.Q ⊕ Ask M) → State M → W.Prog (Two W.R Ask.Reply x × State M)
  | .inr (.step1 j i msg), st =>
    match st.attempts[j]? with
    | none => pure (none, st)
    | some t =>
      let bad := c.At t.roles (roleOf i.rev)
      if ¬ c.At t.roles (roleOf i) ∧ t.message i = none then
        let t := { t with message := update t.message i (some msg) }
        let out := if bad then some (t.own i, t.tag i) else none
        if bad ∨ t.message i.rev = some msg then do
          let J := lackedBy (c.role t.roles)
          let (ζ, T) ← lookupI (decide (J ≠ 2)) st.table (j, fun k => (t.own k).2)
          let r ← settle W.hash a.2 s (namedOf piece t J ζ) (t.X J) (t.u J) ζ (← digest W.hash (.of a (image a.2 s)) msg)
          pure (some out, ⟨T, st.attempts.set j { t with trueOffsets := ζ }, (msg, r.2) :: st.log⟩)
        else pure (some out, st.put j t)
      else pure (none, st)
  | .inr (.step2 j i named), st =>
    match st.attempts[j]? with
    | none => pure (none, st)
    | some t =>
      let bad := c.At t.roles (roleOf i.rev)
      match t.message i with
      | none => pure (none, st)
      | some msg =>
        if ¬ c.At t.roles (roleOf i) ∧ t.seen i = none ∧ t.stopped i = false ∧ (bad ∨ t.message i.rev = some msg) then
          let m := if bad then named else (t.own i.rev, t.tag i.rev)
          if m.2 = M.tag (t.key i.rev) m.1 ∧ m.1 = t.own i.rev then do
            let w1 := t.maskedW1 - (t.own i).1 - m.1.1
            let ch ← challengeOf W.hash (← digest W.hash (.of a (image a.2 s)) msg) w1
            pure (some (if bad then some (topOf (sentAt a.2 piece t ch.2 t.trueOffsets i)) else none,
                if i = 0 ∧ c.At t.roles 0 then some ch.1 else none),
              st.put j { t with seen := update t.seen i (some ((w1, ch), t.trueOffsets)) })
          else pure (none, st.put j (t.stop i))
        else pure (none, st)
  | .inr (.request r), st =>
    match st.attempts[r.attempt]? with
    | none => pure (none, st)
    | some t =>
      if c.At t.roles (roleOf r.signer) ∧ t.message r.signer.rev ≠ none then do pure (← dealer W c a s piece t r, st)
      else pure (none, st)
  | x, st => parties W c a s piece x st
end Ideal

/-! ## The record beside the state -/

/-- A false opening `(v, τ)` of signer `k` in attempt `j` that an honest signer checked under `k`'s key. -/
structure Rec (M : Mac) where (j : ℕ) (k : Signer) (v : Eta × Omega) (τ : M.F)

/-- The record passes its check under the keys of the state. -/
def Rec.Passes (st : State M) (r : Rec M) : Prop := ∃ t ∈ st.attempts[r.j]?, r.τ = M.tag (t.key r.k) r.v

/-- The record beside a state: the false openings that honest signers checked, whether an attempt whose hidden piece is
not `C` was settled while `G` had a value at its point, the points that the forger asked of `G`, and for each request made before
the other signer took a message, its attempt, that signer and the string named. -/
structure Extra (M : Mac) where
  (records : List (Rec M)) (hit : Bool) (queried : List Point) (early : List (ℕ × Signer × Omega))

/-- The string named is that of the signer in the attempt. -/
def Guessed (st : State M) (z : ℕ × Signer × Omega) : Prop := ∃ t ∈ st.attempts[z.1]?, z.2.2 = (t.own z.2.1).2

section Book
variable (c : Corruption)

/-- The false opening that the ask shows an honest signer, if it checks one. -/
def falseRec : Ask M → State M → Option (Rec M)
  | .step2 j i named, st => match st.attempts[j]? with
    | some t => match t.message i with
      | some _ =>
        if ¬ c.At t.roles (roleOf i) ∧ t.seen i = none ∧ t.stopped i = false ∧ c.At t.roles (roleOf i.rev) ∧
          named.1 ≠ t.own i.rev then some ⟨j, i.rev, named.1, named.2⟩ else none
      | none => none
    | none => none
  | _, _ => none

/-- The ask settles an attempt whose hidden piece is not `C` while `G` has a value at its point. -/
def hitOf : Ask M → State M → Bool
  | .step1 j i msg, st => match st.attempts[j]? with
    | some t => decide (¬ c.At t.roles (roleOf i) ∧ t.message i = none ∧
        (c.At t.roles (roleOf i.rev) ∨ t.message i.rev = some msg) ∧ t.hidden c ≠ 2 ∧ st.table (pointOf j t) ≠ none)
    | none => false
  | _, _ => false

/-- The point that the ask asks of `G`. -/
def queryOf : Ask M → Option Point
  | .offsets x => some x
  | _ => none

/-- The string that the ask names, if it is a request of a corrupt signer whose partner has taken no message. -/
def guessOf : Ask M → State M → Option (ℕ × Signer × Omega)
  | .request r, st => match st.attempts[r.attempt]? with
    | some t =>
      if c.At t.roles (roleOf r.signer) ∧ t.message r.signer.rev = none then some (r.attempt, r.signer.rev, r.omega) else none
    | none => none
  | _, _ => none

/-- The record after an ask. -/
def book (x : Ask M) (st : State M) (e : Extra M) : Extra M :=
  ⟨(falseRec c x st).toList ++ e.records, e.hit || hitOf c x st, (queryOf x).toList ++ e.queried,
    (guessOf c x st).toList ++ e.early⟩

/-- The record after an ask of either family. -/
def bookAt {Q : Type} : Q ⊕ Ask M → State M → Extra M → Extra M
  | .inl _, _, e => e
  | .inr x, st, e => book c x st e
end Book

/-- A hidden string was met: an attempt was settled while `G` had a value at its point, or an early request named the true
string. -/
def Met (u : State M × Extra M) : Prop := u.2.hit = true ∨ ∃ z ∈ u.2.early, Guessed u.1 z

/-- Some recorded false opening passes its check, or a hidden string was met. -/
def Bad (u : State M × Extra M) : Prop := (∃ r ∈ u.2.records, r.Passes u.1) ∨ Met u

/-! ## The hosts -/

section Hosts
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- The answers that the parties give to the forger of the protocol. -/
abbrev PReply (M : Mac) := Two (fun _ : Empty => Unit) (Ask.Reply (M := M))

/-- The real parties. -/
def hostR (x : Empty ⊕ Ask M) (st : State M) : PMF (PReply M x × State M) := law (parties (PW H E) c a s piece x st)

/-- The real parties with the record. -/
def hostX (x : Empty ⊕ Ask M) (u : State M × Extra M) : PMF (PReply M x × State M × Extra M) :=
  law ((fun r => (r.1, r.2, bookAt c x u.1 u.2)) <$> parties (PW H E) c a s piece x u.1)

/-- The ideal parties with the record. -/
def hostIX (x : Empty ⊕ Ask M) (u : State M × Extra M) : PMF (PReply M x × State M × Extra M) :=
  law ((fun r => (r.1, r.2, bookAt c x u.1 u.2)) <$> partiesI (PW H E) c a s piece x u.1)
end Hosts
end Nunatak.Band.Protocol
