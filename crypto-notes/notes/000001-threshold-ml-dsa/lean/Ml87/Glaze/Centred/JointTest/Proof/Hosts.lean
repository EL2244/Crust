import Ml87.Glaze.Centred.JointTest.Statement.Core
import Ml87.Glaze.JointTest.Proof.Charged
-- A copy of `Glaze.Centred.JointTest.Proof.Hosts` at the constants of ML-DSA-87.
/-! # One attempt as a unit, under a fixed function in place of the hash on commitment hashes -/
noncomputable section
namespace JointTest.Test
open Common Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable (T : Test) (κ : T.Known) (k : Key) (ball : Dig → Out)

/-- The 64 challenges under the fixed function. -/
def chals (y : Fin 64 → Out) : Fin 64 → Chal := fun j => sampleInBall (ball (seedOf (y j)))
/-- The pick, with its commitment hash. -/
def picked (A : T.Team) (p : Public) (x : Pad 11) (y : Fin 64 → Out) : Option (Dig × Chal) :=
  ((T.rules A).pick p x (chals ball y)).map fun j => (seedOf (y j), chals ball y j)
/-- The values that a steered attempt writes over the hash. -/
def writes (A : T.Team) (p : Public) (msg : Bytes) (x : Pad 11) (y : Fin 64 → Out) : Writes := [(msg, List.ofFn fun j => ((T.rules A).high p x j, y j))]
variable {T} in
/-- A reply with the values written. -/
abbrev Act.Shows (x : T.Act) := x.Reply × Writes
variable {T} in
/-- The same with the nonces of a release, and the mark of a release outside the safe case. -/
abbrev Act.Full (x : T.Act) := x.Shows × (T.Member → Pair) × Prop
/-- A unit: no state before `start`, and then the allowed calls. -/
def unit {σ : Type} {F : T.Act → Type} (seen : σ → T.Seen) (new : T.Team → σ) (no : (x : T.Act) → F x)
    (run : (x : T.Act) → σ → PMF (F x × σ)) (x : T.Act) : Option σ → PMF (F x × Option σ)
  | none => pure (no x, match x with | .start A => some (new A) | _ => none)
  | some z => if (seen z).Allows x then (run x z).map fun r => (r.1, some r.2) else pure (no x, some z)
variable {T} in
def Act.noShow (x : T.Act) : x.Shows := (x.refuse, [])
variable {T} in
def Act.noFull (x : T.Act) : x.Full := (x.noShow, 0, False)
variable {T} in
/-- The coin is in its last case, or `v` is not safe. -/
def Slot.Marked (z : T.Slot) : Prop := ∃ e ω c b v, z.tossed = some (e, ω) ∧ z.closed = some (some c, b) ∧ z.shown = some v ∧
  ¬ (z.plain ∧ T.safe z.team e ω c v)

/-- One allowed call in the game on fresh values. -/
def realStep : (x : T.Act) → T.Slot → PMF (x.Full × T.Slot)
  | .start _, z => pure ((((), []), 0, False), z)
  | .toss e, z => (T.toss z.team).map fun ω => (((some ω, []), 0, False), { z with tossed := some (e, ω) })
  | .draw i tw, z => (T.draw κ k z.team i tw).map fun d => (((some (image k.1.2 d.2), []), 0, False), z.opened k.1.2 i tw d)
  | .last i tw msg shift, z => (T.draw κ k z.team i tw).bind fun d => (Common.unif (Fin 64 → Out)).map fun y =>
      let x := cellsAt (T.rules z.team).ten (image k.1.2 d.2) + shift
      (((some (image k.1.2 d.2), T.writes z.team k.pub msg x y), 0, False), { z.opened k.1.2 i tw d with
        closed := some ((T.picked ball z.team k.pub x y).map (·.2), z.Others i (z.images · ≠ none)) })
  | .score i c, z => match z.drawn i with
    | none => pure (((none, []), 0, False), z)
    | some d => (T.score κ k z.team i d.2.1 c).bind fun n =>
      let z' := { z with scored := update z.scored i (some c), scores := update z.scores i (some n) }
      if z.Others i (z.scored · ≠ none) then (T.coin z.team).map fun E =>
        let v := E.1 + ∑ j ∈ T.crew z.team, (z'.scores j).elim 0 (·.1)
        (((some v, []), 0, False), { z' with shown := some v, plain := E.2 })
      else pure (((none, []), 0, False), z')
  | .release _, z => pure (((some (∑ j ∈ T.crew z.team, (z.drawn j).elim 0 (·.2.2) + shifted ((z.closed.bind (·.1)).getD 0) k.2), []),
      fun j => if j ∈ T.crew z.team then (z.drawn j).elim 0 (·.2.2) else 0, z.Marked), { z with released := True })
/-- An image and 64 values, given their pick. -/
def givenPick (A : T.Team) (p : Public) (shift : Pad 11) (c : Dig × Chal) : PMF (Common.Vec 8 Fq × (Fin 64 → Out)) :=
  given (inside.bind fun w => (Common.unif (Fin 64 → Out)).map (w, ·)) fun r => T.picked ball A p (cellsAt (T.rules A).ten r.1 + shift) r.2 = some c
/-- One allowed call in the simulator. -/
def fakeStep (L : ℕ) (x : T.Act) (z : T.Plan) : PMF (x.Shows × T.Plan) := fixed ball (T.fake (T.seen κ) L k.pub x z)
/-- One allowed call in the middle host. It differs from the simulator at a steered attempt that is not void and at a release. -/
def midStep : (x : T.Act) → T.Plan → PMF (x.Full × T.Plan)
  | .last i _ msg shift, z =>
    let p := z.ahead.bind (·.pick)
    (p.elim (inside.map (·, z.ahead.elim 0 (·.values))) (T.givenPick ball z.team k.pub shift)).map fun r =>
      (((some r.1, T.writes z.team k.pub msg (cellsAt (T.rules z.team).ten r.1 + shift) r.2), 0, False),
        { z with images := update z.images i (some r.1), closed := some (p.map (·.2), z.Others i (z.images · ≠ none)) })
  | .release _, z => let c := (z.closed.bind (·.1)).getD 0
    (T.onCosets κ k z.team c fun i => (z.images i).getD 0).map fun y =>
      (((some (∑ i, y i + shifted c k.2), []), fun j => if h : j ∈ T.crew z.team then y ⟨j, h⟩ else 0, False), { z with released := True })
  | x, z => (T.fakeStep κ k ball 0 x z).map fun r => ((r.1, 0, False), r.2)
def realUnit := T.unit (·.toSeen) (fun A => ({ team := A } : T.Slot)) Act.noFull (T.realStep κ k ball)
def midUnit := T.unit (·.toSeen) (fun A => ({ team := A } : T.Plan)) Act.noFull (T.midStep κ k ball)
def fakeUnit (L : ℕ) := T.unit (·.toSeen) (fun A => ({ team := A } : T.Plan)) Act.noShow (T.fakeStep κ k ball L)
/-- The middle unit without the extra parts of its replies. -/
def midShows (x : T.Act) (s : Option T.Plan) : PMF (x.Shows × Option T.Plan) := (T.midUnit κ k ball x s).map fun r => (r.1.1, r.2)
variable {T} in
/-- The reply is a release. -/
def Act.Released : (x : T.Act) → x.Shows → Prop | .release _, r => r.1 ≠ none | _, _ => False
/-- The router. -/
def router (N : Counts) (p : Public) : (x : T.Call) → ℕ → Prog (Σ _ : Fin N.a, T.Act) (fun y => y.2.Shows) ((T.Reply x × Writes) × ℕ)
  | .inl _, n => pure ((p, []), n)
  | .inr (a, x), n => if h : a < N.a ∧ (x.isRelease → n < N.s) then
      (fun r => (r, if x.Released r then n + 1 else n)) <$> call (R := fun y : Σ _ : Fin N.a, T.Act => y.2.Shows) ⟨⟨a, h.1⟩, x⟩
    else pure (x.noShow, n)
end JointTest.Test
