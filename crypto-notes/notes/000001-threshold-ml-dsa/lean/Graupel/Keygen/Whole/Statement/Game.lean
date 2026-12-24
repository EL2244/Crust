import Graupel.Keygen.Whole.Statement.Rounds
import Graupel.Statement.Tamper.Release.Game
/-! # Graupel's key generation from round 23 to the store, followed by signing

This is Game 3 of proofs/graupel-keygen.md, for one key generation and one committee, with two changes. Signing runs the
real PRF and hash under the stored keys, and the draws of all honest parties stay hidden. The adversary is the coordinator and
the network, and it holds the parties of C. It names the engine's shares, starts the honest parties, gives each its own
replies in any order, and runs signing at each party that has stored. It wins with a forgery under the stored key on a
message with no attempt that all honest signers answered on the same pad inputs, unless refused commands to reshare have made the key count as lost.

These parts are ideal.
* *Digests.* A digest is the view itself.
* *Pads.* A padded message is uniform, unless all other honest parties have sent in this round on the same view. Then it
  makes the sum of the honest messages the sum of the honest shares. The streams of pairs with a corrupt party are left
  out, since the adversary knows them.
* *Echoes.* An echo passes if all honest parties have sent in this round on the party's view.
* *Commitments.* A commitment of an honest party shows nothing, and the reply to round 30 names the values to which the
  corrupt parties commit.
* *Dealt points.* A stream of two honest parties is uniform, and a point that travels between them shows nothing. The
  adversary names the streams of pairs with a corrupt party, and it adds any value to the sum of a party's points. A party
  first reads its points after the echo of round 28.
* *Coins of parties* are fresh. Stored keys of honest pairs and coin keys are uniform.

The adversary names the handle and the stored keys of pairs with a corrupt party at the first store. The test that the table
loads and that the trial block passes is any test on the table. Each coin names its streams in one call. Not modelled: the
tags and the mark after the store, durable writes, the binding of places, resharing and the key file. -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Common.Threshold
open Moulin (Fp)
open Checks (Shown)
open Graupel.Release (Entry)
open Graupel.Reshare (basis point)

/-- What a party sends. A round fills the fields that it uses. points holds the dealt points that travel to corrupt parties. -/
structure Message where
  (padded : Padded) (rows : Halves × Vec 6 Fq := 0) (points : Party → Point := 0) (shown : Shown layout := 0) (list : Lists := 0)
/-- The state of key generation. round i is the round in which party i sent last: 21 before the engine's end, 22 before it
begins, 32 once it has stored and 0 once it has stopped. -/
structure Run where
  (draws : Party → Draw) (streams : Party → Party → Point) (keys : Party × Party → Key) (held : Party → Held)
  (round : Party → ℕ) (sent : Party → ℕ → Option View) (pads : Party → ℕ → Padded)
  (named : Party → Party → Point) (extra : Party → Point) (stored : Option (Digest × (Party × Party → Key)))

variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop)
/-- The T - 1 parties that follow the uploader i in cyclic order. -/
def follows (i : Party) : Finset Party := {j | j.val < N ∧ j ≠ i ∧ (j.val + N - i) % N < T}
/-- The value at party x of the polynomial of degree below T with the value c at 0 and s j at each j that follows i. -/
def through (i : Party) (c : Point) (s : Party → Point) (x : Party) : Point :=
  let S := insertNone (follows T N i)
  ∑ o ∈ S, basis (·.elim 0 point) S (point x) o • o.elim c s
/-- The signed width of an uploader's projection. -/
def Fits (y : Shown layout) : Prop := ∀ b r,
  let n := if b.val < 51 then 15 else if b.val < 54 then 21 else 37; -2 ^ n ≤ y b r ∧ y b r < 2 ^ n
namespace Run
variable (s : Run)
def view (i : Party) : View := (s.sent i (s.round i)).getD .start
/-- The point that the uploader i deals to x, and the sum of the points that an honest party holds. -/
def dealing (i x : Party) : Point :=
  through T N i (s.draws i).dealt (fun j => if j ∈ C then s.named i j else s.streams i j) x
def points (j : Party) : Point := ∑ i ∈ honest N C with i.val < T, s.dealing T N C i j + s.extra j
def share (j : Party) (v : View) : ℕ → Padded :=
  v.share (s.held j) (if j.val < T then (s.draws j).own else 0) (if j = 0 then 1 else 0)
/-- All honest parties have sent in round ι on the view v. -/
def Echo (ι : ℕ) (v : View) : Prop := ∀ j ∈ honest N C, s.sent j ι = some v
/-- The tests of party i on the reply to round ι, which moves its view from v to v'. -/
def Passes (i : Party) (v v' : View) : ℕ → Prop
  | 23 => ∀ b, v'.came (.bit b) = 1
  | 24 => loads v'.table
  | 25 => i.val < T → Fits ((s.draws i).projected v'.bits)
  | 26 => v'.K1 T ∧ v'.K2 T ∧ v'.K3 T
  | 28 => s.Echo N C 28 v ∧ v'.K4 T
  | 29 => v'.lists i = v.list (s.points T N C i) ∧ v'.K5 T N
  | 30 => s.Echo N C 30 v
  | 31 => s.Echo N C 31 v ∧ ∑ j ∈ honest N C, (s.pads j 31).2.2.2 + ∑ c ∈ C with c.val < N, v.commits c = 0
  | _ => True
/-- The parts of a reply that go to party i alone. -/
def note (i : Party) : Reply → Run
  | .opened _ _ x => { s with named := update s.named i x }
  | .sums _ _ x => { s with extra := update s.extra i x }
  | .store handle keys => { s with stored := some (s.stored.getD (handle, keys)) }
  | _ => s
/-- Party i sends in round ι on the view v, where u is a uniform string. -/
def send (i : Party) (ι : ℕ) (v : View) (u : Padded) : Message × Run :=
  let s := { s with round := update s.round i ι, sent := update s.sent i (update (s.sent i) ι v) }
  let x := if ∀ j ∈ honest N C, (s.sent j ι).map (·.padName ι) = some (v.padName ι) then
    ∑ j ∈ honest N C, s.share T j v ι - ∑ j ∈ (honest N C).erase i, s.pads j ι else u
  let f := s.draws i
  (if ι = 24 ∧ i.val < T then
      { padded := x, rows := f.rows v.table
        points := fun c => if c ∈ C ∧ c.val < N ∧ c ∉ follows T N i then s.dealing T N C i c else 0 }
    else if ι = 26 ∧ i.val < T then { padded := x, shown := f.projected v.bits }
    else if ι = 29 then { padded := x, list := v.list (s.points T N C i) } else { padded := x },
    { s with pads := update s.pads i (update (s.pads i) ι x) })
/-- What party i stores. -/
def secrets (i : Party) (v : View) : Secrets := let y := s.stored.getD 0
  ⟨i, T, N, v.table, y.1, coefficientElement fun k => v.opened (.ok k) + (s.points T N C i).1 k,
    fun j => if j ∈ C then y.2 (min i j, max i j) else s.keys (min i j, max i j)⟩
/-- One step of party i. It gives a message, or the secrets to store, or nothing. A reply of another form is ignored, and a
failed test stops the party. -/
def step (i : Party) (r : Reply) : Code (Option (Message ⊕ Secrets) × Run) :=
  let ι := s.round i; let v := s.view i
  match v.take ι r with
  | none => pure (none, s)
  | some p => do
    let v' ← p
    if ¬ s.Passes T N C loads i v v' ι then pure (none, { s with round := update s.round i 0 }) else
    let s := s.note i r
    if ι = 31 then pure (some (.inr (s.secrets T N C i v')), { s with round := update s.round i 32 }) else
    (fun u => let y := s.send T N C i (ι + 1) v' u; (some (.inl y.1), y.2)) <$> sample (unif Padded)
end Run

/-! ## The game -/
variable {E : Evaluator} (F : Primitives E)
/-- The moves of signing, the calls of the streams, and a reply to a party in key generation. -/
abbrev Call := Move (scheme F T N) ⊕ Stream ⊕ Party × Reply
abbrev Call.Ans : Call T N F → Type
  | .inl x => x.Reply | .inr (.inl z) => z.Ans | .inr (.inr _) => Option Message
/-- A move of signing runs if it calls an oracle or goes to a party that has stored. -/
def Open (s : Run) : Move (scheme F T N) → Prop | .oracle _ => True | .step i .. => s.round i = 32 | _ => False
/-- The entries of the record: one for each attempt that a party answers in its last round. The test reads no key. -/
def entries (g : Config (scheme F T N)) := Tamper.Release.entries F T N Tamper.Release.Answered ⟨g.log.pub, 0, 0, 0, 0, 0⟩ g
def onOracle {α : Type} (p : Prog Oracle Oracle.Ans α) : Code α := p.via fun x => call (Sum.inl x)
/-- Key generation followed by signing, as a protocol over the engine. -/
def host : Host (Forgery types) where
  S := Run × Config (scheme F T N) × List Entry
  Z := Oracle ⊕ Stream
  Q := Call T N F
  I := Unit
  V := Two Oracle.Ans Stream.Ans
  R := Call.Ans T N F
  ν | .inl z => z.dist | .inr z => z.dist
  init := do
    let f ← sample (indep fun _ => Draw.law); let x ← sample (unif _); let K ← sample (unif _)
    pure ((), ⟨f, x, K, 0, fun _ => 21, fun _ _ => none, 0, 0, 0, none⟩,
      ⟨⟨View.start.table, C.toList.map .corrupt⟩, fun i => ⟨⟨i, T, N, View.start.table, 0, 0, 0⟩, fun _ => .idle, fun _ => none⟩, ()⟩, [])
  enter h s := pure ({ s.1 with held := h, round := fun _ => 22 }, s.2)
  answer
    | .inl x, (s, g, l) => if Open T N F s x then
        (fun r => (r.1, s, r.2, entries T N F g x r.1 ++ l)) <$> onOracle ((model F T N).answer x g)
      else pure (Tamper.refusal F T N x, s, g, l)
    | .inr (.inl z), s => (·, s) <$> call (Sum.inr z)
    | .inr (.inr (i, r)), (s, g, l) => if i ∉ honest N C then pure (none, s, g, l) else
        (fun | (some (.inl m), s) => (some m, s, g, l)
             | (some (.inr p), s) => (none, s, ⟨{ g.log with pub := p.table },
                 update g.state i ⟨p, fun _ => .idle, fun _ => none⟩, ()⟩, l)
             | (none, s) => (none, s, g, l)) <$> s.step T N C loads i r
  last f s := (s.1.stored.isSome ∧ ·) <$> onOracle (Graupel.Release.goal F T N s.2.2 f s.2.1)
abbrev Adversary := (host T N C loads F).Adversary
/-- The chance that A forges under a key that an honest party stored. -/
def forge (A : Adversary T N C loads F) : ℝ := (host T N C loads F).chance N C A
end Graupel.Keygen.Whole
