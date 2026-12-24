import Common.Oracle
/-! # A hash commitment of an honest party hides its value, and opens at will

The party draws `r`, reads `G r` as a fingerprint and a pad, and sends the fingerprint with the padded value. It opens by
showing `r`. In the ideal form the commitment is uniform, and `G` is set at a fresh `r` only at the opening. There the value
may come as late as the opening. Here `G` is the random oracle at the inputs of one session, party and step. -/
noncomputable section
namespace Common.Channels.Commit
open Classical Function
variable {Rnd Fp W : Type} [Fintype Rnd] [Inhabited Rnd] [Fintype Fp] [Inhabited Fp] [AddCommGroup W] [Fintype W]

/-- A call of `G`, the commitment, with its value if it is known, and the opening, with a value for the case that none was. -/
inductive Call (Rnd W : Type) | G (r : Rnd) | commit (x : Option W) | reveal (x : W)
/-- The table of `G`, and the commitment with its value and its opening as far as they are fixed. -/
abbrev State (Rnd Fp W : Type) := (Rnd → Option (Fp × W)) × Option ((Fp × W) × Option W × Option Rnd)
def hash (T : Rnd → Option (Fp × W)) (r : Rnd) : PMF (Fp × W) := (T r).elim (unif _) .pure
/-- Each reply has a place for a value of `G` or a commitment, and one for an opening. A commitment with no value is ideal in
both games. -/
def host (real : Bool) : Call Rnd W → State Rnd Fp W → PMF (((Fp × W) × Rnd) × State Rnd Fp W)
  | .G r, s => (hash s.1 r).map fun y => ((y, default), update s.1 r (some y), s.2)
  | .commit x, (T, none) => match real, x with
    | true, some x => (unif Rnd).bind fun r => (hash T r).map fun y =>
        (((y.1, y.2 + x), default), update T r (some y), some ((y.1, y.2 + x), some x, some r))
    | _, x => (unif (Fp × W)).map fun c => ((c, default), T, some (c, x, none))
  | .reveal x, (T, some (c, x', none)) => (unif Rnd).map fun r =>
      ((c, r), update T r (some (c.1, c.2 - x'.getD x)), some (c, x', some r))
  | .reveal _, s@(_, some (c, _, some r)) => .pure ((c, r), s)
  | _, s => .pure (((default, 0), default), s)
/-- **Commitments.** A program that makes `t` calls tells the two forms apart with advantage `2 t / |Rnd|` at most. -/
def Claim : Prop := ∀ (Rnd Fp W : Type) [Fintype Rnd] [Inhabited Rnd] [Fintype Fp] [Inhabited Fp] [AddCommGroup W]
  [Fintype W] (A : Prog (Call Rnd W) (fun _ => (Fp × W) × Rnd) Prop) (t : ℕ), A.Calls (fun _ => true) t →
  (lawWith (host true) A (fun _ => none, none)).map Prod.fst True ≤
    (lawWith (host false) A (fun _ => none, none)).map Prod.fst True + 2 * t / Fintype.card Rnd
end Common.Channels.Commit
