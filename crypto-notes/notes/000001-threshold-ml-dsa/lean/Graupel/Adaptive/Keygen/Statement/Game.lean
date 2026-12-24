import Graupel.Keygen.Whole.Statement.Game
import Graupel.Adaptive.Keys.Statement.Game
/-! # Graupel's key generation from round 23 on, followed by signing, under adaptive corruption

This is the game of Keygen.Whole.Statement.Game for an adversary that corrupts parties at any time, fewer than T in all. It
has one key generation and one committee. The adversary is classical, and it is the coordinator and the network. It starts
the honest parties, gives each its own replies in any order, and runs signing at each party that has stored. Signing is
the game of Adaptive.Game, with the PRF as a random oracle. A party is honest until it falls. A fall shows the coins of the
party's draws, its shares from the engine, the points that it deals and gets, its stored keys and all its states in signing.

These parts are ideal.
* *The engine.* It ends once, and it gives all honest parties hidden shares that are uniform with the right sum. A fall shows nothing of rounds 0 to 22, and
  no ML-KEM key, secret hk or pair key of the session. The theorem on the lattice engine gives a weaker ideal engine, in which the
  adversary names all shares but one. So no claim leads from the lattice engine to the chance forge below. The game
  with one party (Solo) runs over that weaker engine.
* *Coins.* A tape has the exact law of the draws. The specification expands them from keys of 64 bytes, which no tape covers.
* *Digests.* A digest is the view itself, with the set of entries that are commitments of honest code.
* *Pads are left out.* Each value that the specification pads is shown as it is, when it is sent, and the adversary names a
  value that a party adds to the check share to which it commits. Pads has the game with the pads, as a layer over this one.
* *Echoes.* An echo passes if all parties that are honest at that time have sent in this round on the party's view.
* *Commitments.* The commitment that a party makes while honest shows nothing. The reply to round 30 names the set of
  parties whose entry is this commitment, and a value for each other entry. So the entry of an honest party may be foreign
  in the lists of others, and this party may fall later.
* *Dealt points.* A point between two honest parties shows nothing until one of them falls. It is uniform until its dealer
  deals. The adversary names the streams toward parties that have fallen by then, and it adds any value to the sum of a
  party's points.
* *Stored keys* are uniform. At the first store the adversary names the handle and the keys of all pairs with a party that
  has fallen by then.

The test that the table loads is any test on the table, with no call. The specified trial block calls oracles on public values, so
an adversary can run it itself and stop the party. Not modelled: erasure, the tags
and the mark after the store, durable writes, the binding of places, further runs, resharing and the key file. -/
noncomputable section
namespace Graupel.Adaptive.Keygen
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Held Names Drawn Draw Point View Reply Stream Message Host follows through Fits handed honest)
open Graupel.Release (Entry)

/-! ## Oracles and coins -/
/-- The oracles of Adaptive.Game, and the streams of the coins. -/
abbrev Ask := Query ⊕ Stream
abbrev Ask.Ans : Ask → Type := Two Query.Ans Stream.Ans
abbrev Code := Prog Ask Ask.Ans
def onQuery {α : Type} (p : Prog Query Query.Ans α) : Code α := p.via fun z => call (Sum.inl z)
/-- The code that moves a view. -/
def onViews {α : Type} (p : Graupel.Keygen.Whole.Code α) : Code α :=
  p.via fun | .inl z => call (R := Ask.Ans) (.inl (.inl z)) | .inr z => call (R := Ask.Ans) (.inr z)
/-- A way to make an uploader's draws from coins. A fall shows the coins. -/
structure Tape where (Ω : Type) (law : PMF Ω) (read : Ω → Draw) (fits : law.map read = Draw.law)

/-! ## One step of key generation -/
/-- The state of key generation. round i is as in the static game. given j i is the point of the uploader j for party i,
vow i is the value to which party i committed, and own i is the set that its list of commitments named. -/
structure Run where
  (draws : Party → Draw) (given : Party → Party → Point) (keys : Party × Party → Key) (held : Party → Held)
  (round : Party → ℕ) (sent : Party → ℕ → Option View) (extra : Party → Point) (vow : Party → Moulin.F)
  (own : Party → Finset Party) (handle : Option Digest)
def Run.start (f : Party → Draw) (x : Party → Party → Point) (K : Party × Party → Key) : Run :=
  ⟨f, x, K, 0, fun _ => 21, fun _ _ => none, 0, 0, fun _ => ∅, none⟩
/-! The parties of C have fallen so far. -/
variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop)
namespace Run
variable (s : Run)
def view (i : Party) : View := (s.sent i (s.round i)).getD .start
def points (i : Party) : Point := ∑ j with j.val < T, s.given j i + s.extra i
def Echo (ι : ℕ) (v : View) : Prop := ∀ j ∈ honest N C, s.sent j ι = some v
/-- The tests of party i on the reply to round ι, which moves its view from v to v' and names the set O. -/
def Passes (i : Party) (O : Finset Party) (v v' : View) : ℕ → Prop
  | 23 => ∀ b, v'.came (.bit b) = 1
  | 24 => loads v'.table
  | 25 => i.val < T → Fits ((s.draws i).projected v'.bits)
  | 26 => v'.K1 T ∧ v'.K2 T ∧ v'.K3 T
  | 28 => s.Echo N C 28 v ∧ v'.K4 T
  | 29 => v'.lists i = v.list (s.points T i) ∧ v'.K5 T N
  | 30 => s.Echo N C 30 v ∧ i ∈ O ∧ ∀ j ∈ O, (s.sent j 30).isSome
  | 31 => s.Echo N C 31 v ∧ (∀ j ∈ honest N C, s.own j = s.own i) ∧
      ∑ j with j.val < N, (if j ∈ s.own i then s.vow j else v.commits j) = 0
  | _ => True
/-- The parts of a reply that are no part of a view. An uploader deals on the reply to round 23. -/
def note (i : Party) (O : Finset Party) : Reply → Run
  | .opened _ _ x => { s with given := update s.given i (through T N i (s.draws i).dealt fun j => if j ∈ C then x j else s.given i j) }
  | .sums _ _ x => { s with extra := update s.extra i x }
  | .commits _ => { s with own := update s.own i O }
  | .store handle keys => if s.handle.isSome then s else
      { s with handle := some handle, keys := fun p => if p.1 ∈ C ∨ p.2 ∈ C then keys p else s.keys p }
  | _ => s
/-- Party i sends in round ι on the view v. The field padded holds its share with no pad. In round 30 it commits to its check
share plus u. -/
def send (u : Moulin.F) (i : Party) (ι : ℕ) (v : View) : Message × Run :=
  let f := s.draws i; let x := v.share (s.held i) (if i.val < T then f.own else 0) (if i = 0 then 1 else 0) ι
  (if ι = 24 ∧ i.val < T then
      { padded := x, rows := f.rows v.table, points := fun c => if c ∈ C ∧ c.val < N ∧ c ∉ follows T N i then s.given i c else 0 }
    else if ι = 26 ∧ i.val < T then { padded := x, shown := f.projected v.bits }
    else if ι = 29 then { padded := x, list := v.list (s.points T i) } else { padded := x },
    { s with round := update s.round i ι, sent := update s.sent i (update (s.sent i) ι v)
             vow := if ι = 30 then update s.vow i (v.check (s.held i) + u) else s.vow })
/-- What party i stores. -/
def secrets (i : Party) (v : View) : Secrets :=
  ⟨i, T, N, v.table, s.handle.getD 0, coefficientElement fun k => v.opened (.ok k) + (s.points T i).1 k,
    fun j => s.keys (min i j, max i j)⟩
/-- One step of party i. It gives a message, or the secrets to store, or nothing. A reply of another form is ignored, and a
failed test stops the party. -/
def step (i : Party) (r : Reply) (O : Finset Party) (u : Moulin.F) : Code (Option (Message ⊕ Secrets) × Run) :=
  let ι := s.round i; let v := s.view i
  (v.take ι r).elim (pure (none, s)) fun p => (fun v' =>
    if ¬ s.Passes T N C loads i O v v' ι then (none, { s with round := update s.round i 0 }) else
    let s := s.note T N C i O r
    if ι = 31 then (some (.inr (s.secrets T N i v')), { s with round := update s.round i 32 }) else
    let y := s.send T N C u i (ι + 1) v'; (some (.inl y.1), y.2)) <$> onViews p
end Run
/-- What a fall shows of key generation. The stored keys are fixed at the first store. -/
structure Inside (D : Tape) where (coins : D.Ω) (held : Held) (deals gets : Party → Point) (keys : Party → Key)
def Run.inside {D : Tape} (s : Run) (coins : Party → D.Ω) (i : Party) : Inside D :=
  ⟨coins i, s.held i, s.given i, fun j => if j.val < T then s.given j i else 0,
    fun j => if s.handle.isSome then s.keys (min i j, max i j) else 0⟩

/-! ## The game -/
variable (D : Tape) {E : Evaluator} (F : Primitives E)
/-- A party's states in signing once it holds the secrets p, and before it has stored. -/
def holding (p : Secrets) : State E × List (State E) := (⟨p, fun _ => .idle, fun _ => none⟩, [])
def blank (i : Party) : State E × List (State E) := holding ⟨i, T, N, View.start.table, 0, 0, 0⟩
def fallen (g : Config (scheme F T N)) : Finset Party := {j | g.log.Corrupt j}
/-- The moves of signing, the calls of the streams, a reply to a party in key generation, and a fall. -/
inductive Call
  | move (x : Move (scheme F T N)) | stream (z : Stream) | reply (i : Party) (r : Reply) (O : Finset Party) (u : Moulin.F) | fall (i : Party)
abbrev Call.Ans : Call T N F → Type
  | move x => x.Reply | stream z => z.Ans | reply .. => Option Message | fall _ => Option (Inside D × State E × List (State E))
/-- A move of signing runs if it calls an oracle or goes to a party that has stored. -/
def Open (s : Run) : Move (scheme F T N) → Prop | .oracle _ => True | .step i .. => s.round i = 32 | _ => False
def refusal : (x : Move (scheme F T N)) → x.Reply
  | .oracle z => z.law.support_nonempty.some | .step .. | .corrupt _ => none | .ideal _ x => x.elim
/-- The answer to a move, with the record of the attempts that a party answers in its last round. The record reads no key. -/
def signing (x : Move (scheme F T N)) (u : Config (scheme F T N) × List Entry) : Code (x.Reply × Config (scheme F T N) × List Entry) :=
  (fun r => (r.1, r.2, After.entries F T N Tamper.Release.Answered ⟨u.1.log.pub, 0, 0, 0, 0, 0⟩ u.1 x r.1 ++ u.2)) <$>
    onQuery ((model F T N).answer x u.1)
/-- A message counts as signed once all signers of one request that never fall have opened on one view, or have sent their
last message on the same inputs, or have answered one attempt on the same pad inputs. -/
inductive Count | opened | last | answered
def Count.new : Count → List Entry → Log (scheme F T N) → Forgery types → Prop
  | opened, _ => Unsigned F T N .opened
  | last, _ => Unsigned F T N .answered
  | answered, l => fun w f => ∀ y z, (model F T N).New w (Released F T N l w y z) true 4 f
variable (c : Count)
/-- Key generation followed by signing, as a protocol over the engine. -/
def host : Host (Forgery types) where
  S := (Party → D.Ω) × Run × Config (scheme F T N) × List Entry
  Z := Ask
  Q := Call T N F
  I := Unit
  V := Ask.Ans
  R := Call.Ans T N D F
  ν := laws Query.law Stream.dist
  init := do
    let ω ← sample (indep fun _ => D.law); let x ← sample (unif _); let K ← sample (unif _)
    pure ((), ω, .start (D.read ∘ ω) x K, ⟨⟨View.start.table, []⟩, blank T N, ()⟩, [])
  enter x s := pure (s.1, { s.2.1 with held := x, round := fun _ => 22 }, s.2.2)
  answer
    | .move x, (ω, s, u) => if Open T N F s x then (fun r => (r.1, ω, s, r.2)) <$> signing T N F x u
        else pure (refusal T N F x, ω, s, u)
    | .stream z, s => (·, s) <$> call (Sum.inr z)
    | .reply i r O a, (ω, s, g, l) => if i ∉ honest N (fallen T N F g) then pure (none, ω, s, g, l) else
        (fun y => (y.1.bind Sum.getLeft?, ω, y.2, (y.1.bind Sum.getRight?).elim g fun p =>
          ⟨{ g.log with pub := p.table }, update g.state i (holding p), ()⟩, l)) <$> s.step T N (fallen T N F g) loads i r O a
    | .fall i, (ω, s, u) => if N ≤ i.val then pure (none, ω, s, u) else
        (fun r => (r.1.map (s.inside T ω i, ·), ω, s, r.2)) <$> signing T N F (.corrupt i) u
  last f s := (s.2.1.handle.isSome ∧ ·) <$> onQuery ((model F T N).forged 4 (c.new T N F s.2.2.2) f s.2.2.1)
abbrev Adversary := (host T N loads D F c).Adversary

/-! ## The ideal engine -/
instance : Fintype Held :=
  have : Finite (Moulin.RowShare Graupel.Keygen.Whole.Cell) := inferInstance; have : Finite (Moulin.RowShare (Fin 3)) := inferInstance
  .ofFinite _
/-- The named shares count for the coordinator and for the parties of C. The other shares are the uniform values u. -/
def mixed (σ : Names) (u : Party → Held) : Names | none => σ none | some j => if j ∈ C then σ (some j) else u j
/-- The engine ends once. It draws as in the static game, and the shares of honest parties are uniform with the right sum. -/
def engine : (x : Call T N F ⊕ Names) → Bool × (host T N loads D F c).S →
    Code (Tamper.Named (Call.Ans T N D F) Names x × Bool × (host T N loads D F c).S)
  | .inl x, s => (fun r => (r.1, s.1, r.2)) <$> (host T N loads D F c).answer x s.2
  | .inr σ, s => if s.1 then pure ((), s) else do
      let d ← sample Drawn.law; let u ← sample (unif (Party → Held)); let C := fallen T N F s.2.2.2.1
      pure ((), true, ← (host T N loads D F c).enter (handed N C (mixed C σ u) d.whole) s.2)
/-- The chance that A forges under the key that a party stored while it was honest. -/
def forge (A : Adversary T N loads D F c) : ℝ := (Env.random (laws Query.law Stream.dist)).Pr do
  let y ← (host T N loads D F c).init
  let r ← (A y.1).serve (engine T N loads D F c) (false, y.2)
  (host T N loads D F c).last r.1 r.2.2
end Graupel.Adaptive.Keygen
