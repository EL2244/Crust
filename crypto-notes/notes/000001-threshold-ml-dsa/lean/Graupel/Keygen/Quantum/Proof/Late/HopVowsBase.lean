import Graupel.Keygen.Quantum.Proof.Late.HopPlan
import Common.Channels.Proof.LayerBase
import MoulinUnaided.Proof.EngineWire.Tags
/-! # Commitments of honest parties over the game of hidden names: the code and the two hosts -/
noncomputable section
namespace Graupel.Keygen.Quantum.Late.Hiding
open Classical Function Common Common.Hop Links
open Common.Channels (win)
open scoped ENNReal

theorem box_chance {Q Z σ : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (s : σ)
    (host : (x : Q) → σ → Prog Z V (R x × σ)) (B : Caller R) : (Hop.box ν s host fun _ => True).chance B =
      (mean (lawWith (under (ro ν) host) (B ()) (s, fun _ => none)) fun r => ind (r.1 = true)).toReal := by
  have e : (Hop.box ν s host fun _ => True).play B = (fun r => r.1) <$> (B ()).serve host s := by
    have a (p : Prog Z V _) : raise (lower p) = p := (Hop.plays.1 _ (Unit × σ) _).1 p
    have b : (fun x s => raise (lower (host x s))) = host := funext fun x => funext fun s => (Hop.plays.1 _ _ _).1 _
    refine (congrArg₂ (Hop.play · · _ B) (a _) b).trans (congrArg ((B ()).serve host s).bind (funext fun r => ?_))
    exact congrArg Prog.ret (by simp)
  rw [Program.Quantum.chance_eq, e, Env.pr_eq_mean]
  exact congrArg _ ((mean_pure ..).trans ((mean_lawWith_map ..).trans ((mean_lawWith_map ..).trans (mean_lawWith_serve ..))))

variable {Cx Id Rnd Fp W : Type} [Fintype Rnd] [Inhabited Rnd] [Fintype Fp] [Inhabited Fp] [AddCommGroup W] [Fintype W]
abbrev Val (Cx Id Fp W : Type) : Cx × Id → Type := fun _ => Fp × W
abbrev Ask (Cx Id Rnd : Type) := Keyed.Call (H := Cx × Id) (X := Cx × Id) Rnd (· = ·)
abbrev Ask.Reply (Fp W : Type) : Ask Cx Id Rnd → Type := Keyed.Call.Reply (Val Cx Id Fp W) (· = ·)
abbrev Spot (Cx Id Rnd : Type) := Keyed.Cell Rnd (Cx × Id) (Cx × Id)
abbrev Spot.Ans (Fp W : Type) : Spot Cx Id Rnd → Type := Keyed.Cell.Ans (Val Cx Id Fp W)
abbrev Spot.law : (c : Spot Cx Id Rnd) → PMF (Spot.Ans Fp W c) := Keyed.Cell.law fun _ => unif (Fp × W)
/-- The first table holds the points that the code wrote for commitments with no value. -/
def code : (x : Vows.Call Cx Id Rnd W) → Vows.State Cx Id Rnd Fp W →
    Prog (Ask Cx Id Rnd) (Ask.Reply Fp W) (x.Ans Fp × Vows.State Cx Id Rnd Fp W)
  | .G x, s => (·, s) <$> (s.1 x).elim (call (R := Ask.Reply Fp W) (.ask x.2.2 (x.1, x.2.1))) pure
  | .vow c i x, s => match s.2 i, x with
    | some y, _ => pure (y.2.1, s)
    | none, some x => .ask (.eval (c, i) (c, i) rfl) fun y =>
        .ret ((y.1, y.2 + x), s.1, update s.2 i (some (c, (y.1, y.2 + x), some x, none)))
    | none, none => .draw (unif (Fp × W)) fun y => .ret (y, s.1, update s.2 i (some (c, y, none, none)))
  | .reveal i x, s => match s.2 i with
    | none => pure (default, s)
    | some (_, _, _, some r) => pure (r, s)
    | some (c, y, some x', none) => .ask (.show (c, i)) fun r => .ret (r, s.1, update s.2 i (some (c, y, some x', some r)))
    | some (c, y, none, none) => .draw (unif Rnd) fun r =>
        .ret (r, update s.1 (c, i, r) (some (y.1, y.2 - x)), update s.2 i (some (c, y, none, some r)))
def earlyHost : (x : Ask Cx Id Rnd) → Unit → Prog (Spot Cx Id Rnd) (Spot.Ans Fp W) (Ask.Reply Fp W x × Unit)
  | .ask n x, s => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.name h) fun n => .ask (.base n x) fun y => .ret (y, s)
  | .show h, s => .ask (.name h) fun n => .ret (n, s)
def lateHost : (x : Ask Cx Id Rnd) → List ((Cx × Id) × Rnd) →
    Prog (Spot Cx Id Rnd) (Spot.Ans Fp W) (Ask.Reply Fp W x × List ((Cx × Id) × Rnd))
  | .ask n x, s => match s.find? fun p => p.2 = n ∧ p.1 = x with
    | some p => .ask (.own p.1 x) fun y => .ret (y, s)
    | none => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.own h x) fun y => .ret (y, s)
  | .show h, s => match s.find? (·.1 = h) with
    | some p => .ret (p.2, s)
    | none => .draw (unif Rnd) fun n => .ret (n, s ++ [(h, n)])
theorem early_eq : Keyed.early (N := Rnd) (Y := Val Cx Id Fp W) (· = ·) (fun _ => unif (Fp × W)) =
    Hop.box Spot.law () earlyHost fun _ => True :=
  congrArg (Hop.box _ _ · _) (funext fun x => funext fun s => by cases x <;> rfl)
theorem late_eq : Keyed.late (N := Rnd) (Y := Val Cx Id Fp W) (· = ·) (fun _ => unif (Fp × W)) =
    Hop.box Spot.law [] lateHost fun _ => True := by
  refine congrArg (Hop.box _ _ · _) (funext fun x => funext fun s => ?_)
  cases x <;> simp only [lateHost] <;> congr! <;> (funext _ o _ _; cases o <;> rfl)
end Graupel.Keygen.Quantum.Late.Hiding
