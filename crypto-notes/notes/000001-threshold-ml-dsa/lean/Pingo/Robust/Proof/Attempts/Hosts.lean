import Pingo.Robust.Proof.Attempts.Turns
import JointTest.Proof.RealUnit
/-! # One attempt as a unit, with turns and audits -/
noncomputable section
namespace Pingo.Robust.Proof
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical JointTest JointTest.Test JointTest.Proof Units
open Finset hiding image
open scoped ENNReal
variable {T : Test} (a : Turn T) (κ : T.Known) (k : Key) (ball : Seed → Out)

/-- A reply with the values written, and the same with the nonces of a release and its mark. -/
abbrev Shows (x : Act T) := Reply T x × Writes
abbrev Full (x : Act T) := Shows x × (T.Member → Pair) × Prop
def noShow (x : Act T) : Shows x := (refuse x, [])
def noFull (x : Act T) : Full x := (noShow x, 0, False)
/-- The reply is a release. -/
def Released : (x : Act T) → Shows x → Prop | .inl x, r => x.Released r | .inr _, _ => False
/-- The opened sum for the image `w` of signer `i`. -/
def opened (A : T.Team) (i : T.Member) (shift : Pad 10) (w : Common.Vec 6 Fq) : Pad 10 := turnCells (a A i) (cells w) + shift
/-- The team that a call starts. -/
def starts : Act T → Option T.Team | .inl (.start A) => some A | _ => none
/-- A unit: no state before `start`, and then the allowed calls. -/
def unit {σ : Type} {F : Act T → Type} (seen : σ → T.Seen) (new : T.Team → σ) (no : (x : Act T) → F x)
    (run : (x : Act T) → σ → PMF (F x × σ)) (x : Act T) : Option (σ × Set T.Member) → PMF (F x × Option (σ × Set T.Member))
  | none => pure (no x, (starts x).map fun A => (new A, ∅))
  | some z => if Allows a (seen z.1) z.2 x then (run x z.1).map fun r => (r.1, some (r.2, mark z.2 x)) else pure (no x, some z)

/-- A call of the base in the game on fresh values. -/
def stepR : (x : T.Act) → T.Slot → PMF (x.Full × T.Slot)
  | .last i tw msg shift, z => (T.draw κ k z.team i tw).bind fun d => (Common.unif (Fin 64 → Out)).map fun y =>
      let x := opened a z.team i shift (image k.1.2 d.2)
      (((some (image k.1.2 d.2), T.writes k.pub msg x y), 0, False), { z.opened k.1.2 i tw d with
        closed := some ((T.picked ball k.pub x y).map (·.2), z.Others i (z.images · ≠ none)) })
  | .release _, z => pure (((some (∑ j ∈ T.crew z.team, turned (a z.team j) ((z.drawn j).elim 0 (·.2.2)) +
      shifted ((z.closed.bind (·.1)).getD 0) k.2), []),
      fun j => if j ∈ T.crew z.team then (z.drawn j).elim 0 (·.2.2) else 0, z.Marked), { z with released := True })
  | x, z => T.realStep κ k ball x z
def realStep : (x : Act T) → T.Slot → PMF (Full x × T.Slot)
  | .inl x, z => stepR a κ k ball x z
  | .inr x, z => (T.draw κ k z.team x.1 x.2).map fun d => (((some d.2, []), 0, False), z)
/-- An image and 64 values, given their pick. -/
def givenPick (p : Public) (φ : Common.Vec 6 Fq → Pad 10) (c : Seed × Chal) : PMF (Common.Vec 6 Fq × (Fin 64 → Out)) :=
  given (inside.bind fun w => (Common.unif (Fin 64 → Out)).map (w, ·)) fun r => T.picked ball p (φ r.1) r.2 = some c
/-- A call of the base in the middle host. -/
def stepM : (x : T.Act) → T.Plan → PMF (x.Full × T.Plan)
  | .last i _ msg shift, z =>
    let p := z.ahead.bind (·.pick)
    (p.elim (inside.map (·, z.ahead.elim 0 (·.values))) (givenPick (T := T) ball k.pub (opened a z.team i shift))).map fun r =>
      (((some r.1, T.writes k.pub msg (opened a z.team i shift r.1) r.2), 0, False),
        { z with images := update z.images i (some r.1), closed := some (p.map (·.2), z.Others i (z.images · ≠ none)) })
  | .release _, z => let c := (z.closed.bind (·.1)).getD 0
    (onCosets T κ k z.team (fun i => back (a z.team i) c) fun i => (z.images i).getD 0).map fun y =>
      (((some (∑ i : T.crew z.team, turned (a z.team i) (y i) + shifted c k.2), []),
        fun j => if h : j ∈ T.crew z.team then y ⟨j, h⟩ else 0, False), { z with released := True })
  | x, z => T.midStep κ k ball x z
def midStep : (x : Act T) → T.Plan → PMF (Full x × T.Plan)
  | .inl x, z => stepM a κ k ball x z
  | .inr _, z => (audited T k.1.2).map fun y => (((some y, []), 0, False), z)
def fakeStep (L : ℕ) (x : Act T) (z : T.Plan) : PMF (Shows x × T.Plan) := fixed ball (fake a (T.seen κ) L k.pub x z)
def realUnit := unit a (·.toSeen) (fun A => ({ team := A } : T.Slot)) noFull (realStep a κ k ball)
def midUnit := unit a (·.toSeen) (fun A => ({ team := A } : T.Plan)) noFull (midStep a κ k ball)
def fakeUnit (L : ℕ) := unit a (·.toSeen) (fun A => ({ team := A } : T.Plan)) noShow (fakeStep a κ k ball L)
def midShows (x : Act T) (s : Option (T.Plan × Set T.Member)) : PMF (Shows x × Option (T.Plan × Set T.Member)) :=
  (midUnit a κ k ball x s).map fun r => (r.1.1, r.2)
variable (T) in
/-- The router. -/
def router (N : Counts) (p : Public) : (x : Call T) → ℕ → Prog (Σ _ : Fin N.a, Act T) (fun y => Shows y.2) ((Answer T x × Writes) × ℕ)
  | .inl _, n => pure ((p, []), n)
  | .inr (b, x), n => if h : b < N.a ∧ (isRelease x → n < N.s) then
      (fun r => (r, if Released x r then n + 1 else n)) <$> call (R := fun y : Σ _ : Fin N.a, Act T => Shows y.2) ⟨⟨b, h.1⟩, x⟩
    else pure (noShow x, n)

/-- A call of the base that the rules allow where no signer is audited. -/
def Lets (z : T.Seen) (x : T.Act) : Prop := Allows a z ∅ (.inl x)
variable {a} {z : T.Seen} {out : Set T.Member}
theorem lets_of {x : T.Act} (h : Allows a z out (.inl x)) : Lets a z x := by
  cases x <;> first | exact h | exact ⟨h.1, id⟩
theorem Lets.base {x : T.Act} (h : Lets a z x) (hx : ¬ x.isRelease) : z.Allows x := by
  cases x <;> first | exact h | exact h.1 | exact absurd rfl hx

end Pingo.Robust.Proof
