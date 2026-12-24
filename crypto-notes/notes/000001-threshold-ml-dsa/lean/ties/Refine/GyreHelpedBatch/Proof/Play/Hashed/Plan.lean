import Refine.GyreHelpedBatch.Proof.Play.Hashed.Mid
/-! # The steps from the code to the model -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal
variable {c : Scene} {α : Type}

/-- A point with another key. -/
def Point.rekey (s : Bytes) : (z : Point) → Point
  | .dig z => .dig (z.1, s :: z.2.tail) | .mac z => .mac (z.1, s :: z.2.tail) | .val z => .val (z.1, s :: z.2.tail)
/-- The hidden key that an input takes in run `r`. -/
def seatOf (r : Run c.p) (z : Inp) : Run c.p × ℕ × ℕ := match pairOf c z with
  | some x => (r, min (party c x.1) (party c x.2), max (party c x.1) (party c x.2))
  | none => (r, 0, 0)
/-- The values of the spots under a draw. -/
def valueOf (γ : (z : Seat c) → z.V) : (s : Spot c) → s.V
  | .dig z => γ (.inl (.dig z))
  | .mac z => γ (.inl (.mac z))
  | .front z => fun i => flat (γ (.inl (.val z))) i
  | .back z => γ (.inl (.val z))
  | .hid r (.dig z) => γ (.inl (.dig (z.1, ofFn (γ (.inr (seatOf r z))) :: z.2.tail)))
  | .hid r (.mac z) => γ (.inl (.mac (z.1, ofFn (γ (.inr (seatOf r z))) :: z.2.tail)))
  | .hid r (.val z) => γ (.inl (.val (z.1, ofFn (γ (.inr (seatOf r z))) :: z.2.tail)))
/-- All uses answered by one function. -/
def under (u : (s : Spot c) → s.V) (p : Reads c α) : Pg α := p.via fun (x : Use c) => pure (u x.1)
/-- All uses answered by one table, and with fresh values for the model. -/
def lazyOne (p : Reads c α) : Pg α := Prod.fst <$> p.serve (R := Use.V) (fun (x : Use c) (T : Common.Tab Spot.V) => (peek Spot.law x.1 T : Pg _)) fun _ => none
def lazyTwo (p : Reads c α) : Pg α :=
  Prod.fst <$> p.serve (fun (x : Use c) (T : Common.Tab Spot.V) => if x.2 then (·, T) <$> sample x.1.law else peek Spot.law x.1 T) fun _ => none
/-- The program can give `a` when reads are answered by `u`, and fresh values too if `tied`. -/
def Runs (u : (s : Spot c) → s.V) (tied : Bool) : Reads c α → α → Prop
  | .ret b, a => b = a
  | .draw _ k, a => ∃ b, Runs u tied (k b) a
  | .ask x k, a => ∃ v, (x.2 = false ∨ tied → v = u x.1) ∧ Runs u tied (k v) a
/-- A win, or a flag. -/
def Flagged (y : Prop × Trace c) : Prop := y.1 ∨ y.2.bad ∨ y.2.twice
abbrev odds (p : Pg α) (φ : α → Prop) : ℝ≥0∞ := mean (lawOf p) fun a => ind (φ a)

/-- (A) Under each draw, a win of the code is a win or a flag of the game between. -/
def CodeMid : Prop := ∀ [Wide] (c : Scene) (named : Keys c) count n (B : Forger c) γ,
  Sim (fun a b => a → Flagged b) (game named count n B γ) (under (valueOf γ) (mid named count n B))
/-- (K) The hidden spots are apart from the function until the forger guesses a key. -/
def KeysApart : Prop := ∀ [Wide] (c : Scene) (named : Keys c) count n (B : Forger c) Q Qc Qb Rk E a, Bounds B Q Qc Qb Rk E a →
  ENNReal.ofReal (chance (game named count n B)) ≤ odds (lazyOne (mid named count n B)) Flagged + Q * c.runs * (2 ^ 256)⁻¹
/-- (B) Fresh values stand for spots that are used once. -/
def Relabels : Prop := ∀ (c : Scene) (named : Keys c) count n (B : Forger c),
  odds (lazyOne (mid named count n B)) Flagged ≤ odds (lazyTwo (mid named count n B)) Flagged
/-- (D1) A spot is used twice or out of place only after a bad event. -/
def OnlyOnce : Prop := ∀ [Wide] (c : Scene) (named : Keys c) count n (B : Forger c) u y, Runs u false (mid named count n B) y → y.2.twice → y.2.bad
/-- (C) With fresh values the game between is the model's game against the reduction. -/
def MidModel : Prop := ∀ (c : Scene) (named : Keys c) count n (B : Forger c),
  odds (lazyTwo (mid named count n B)) (·.1) ≤ odds (Engine.game H GyreHelped.expand slots count n (toModel named B)) id
/-- (D2) Bad events are rare. -/
def Rare : Prop := ∀ (c : Scene) (named : Keys c) count n (B : Forger c) Q Qc Qb Rk E a, Bounds B Q Qc Qb Rk E a →
  odds (lazyTwo (mid named count n B)) (·.2.bad) ≤
    a * (2 ^ 256)⁻¹ + (Q + 3 * a : ℕ) * (2 ^ 11 * (Q + a) : ℕ) * (2 ^ 512)⁻¹ + Q * ((q : ℝ≥0∞) ^ 11)⁻¹
end Refine.GyreHelpedBatch.Play.Hashed
