import Ml87.Glaze.Joined.Proof.Engine.Forms
import Ml87.Glaze.Joined.Proof.Engine.Relayed
-- A copy of `Glaze.Joined.Proof.Engine.Below` at the constants of ML-DSA-87.
/-! # The three machines with the engine below the late session -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open Moulin.Engine (World Crs Trapdoor Account Secrets Results honest prior hybrid)
open MoulinUnaided.Engine (honestPart Consistent)
variable [Cap]
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {E : Type}

abbrev Table (Γ : Setting) := Sid × Party Γ.ρ → (ℕ → Quartet) × (ℕ → Quartet)
/-- The shares `u` enter the session that the public output names. -/
def lodge (told : List Moulin.Fp) (u : Transcript Γ → PMF (Party Γ.ρ → ℕ → Quartet)) (l : Pools Γ) : PMF (Pools Γ) :=
  (do let y ← decode told; pure (y, ← l y.1) : Option _).elim (pure l) fun (y, p) => if p.shares = none then (u y.2).map fun x => update l y.1 (some { p with shares := some x }) else pure l
variable (r : ℕ) (s : Crs (setup Γ C)) (π : Trapdoor (setup Γ C))
/-- The real pass. -/
def entered (w : World (setup Γ C)) (a : Lane (setup Γ C)) (l : Unit × Pools Γ) : PMF (Option Unit × Unit × Pools Γ) :=
  (w.entry (rules r) s a).elim (.pure (none, l)) fun e => (lodge e.told (fun _ => pure fun i => quartetAt ((honestPart e).shares i)) l.2).map (some (), (), ·)
/-- The simulator's final call, where `f` acts on a consistent account. -/
def closing (f : Account (setup Γ C) → Secrets → Results → Pools Γ → PMF (Pools Γ)) (w : World (setup Γ C)) (a : Lane (setup Γ C)) (l : E × Pools Γ) : PMF (Option Unit × E × Pools Γ) :=
  (do let κ ← a.kept; pure (κ, ← κ.out) : Option _).elim (.pure (none, l)) fun (κ, out) =>
    if Consistent layout [] (w.past (rules r) s a κ) (a.hid (rules r) s κ) out then (f (w.past (rules r) s a κ) (a.hid (rules r) s κ) out l.2).map (some (), l.1, ·) else .pure (none, l)
/-- The written draw, and the call `finish`. -/
def drawing (a : Account (setup Γ C)) (u : Secrets) (out : Results) : Pools Γ → PMF (Pools Γ) := lodge out.told fun v => if Matches a out v then dealt a u out v else
  (given prior (a.Agrees u)).map fun u' i => quartetAt ((honestPart (a.entry u' out)).shares i)
def finishing (a : Account (setup Γ C)) (u : Secrets) (out : Results) (l : Pools Γ) : PMF (Pools Γ) :=
  (decode (Γ := Γ) out.told).elim (.pure l) fun y => ((late Γ).net (· ∈ C) (.finish y.1 (named a u out)) l).map (·.2)
/-- At a seat the simulator notes shares and values, and names what honest members do not hold. -/
def naming (y : Seat Γ C) (w : World (setup Γ C)) (l : Table Γ × Pools Γ) : Table Γ × Pools Γ :=
  let u := update l.1 (y.1, y.2.1) (w.runs[y.2.2.1]?.elim 0 fun a => (shares a, truth r s a))
  let due := (honest y.2.2.2.old).head?.elim 0 (fun i₀ => (u (y.1, i₀)).2) - ∑ j ∈ y.2.2.2.old \ C, (u (y.1, j)).1
  (u, update l.2 y.1 ((l.2 y.1).map fun p => if ∃ j ∈ p.set, ¬ j ∈ C ∧ j ∉ p.sealed then { p with due := some due } else p))
/-- The engine in the mode `μ` below the late session, from the state `e` beside it. -/
abbrev onLate (μ : Moulin.Engine.Mode (bare (setup Γ C))) (pass : World (setup Γ C) → Lane (setup Γ C) → E × Pools Γ → PMF (Option Unit × E × Pools Γ))
    (hint : Seat Γ C → World (setup Γ C) → E × Pools Γ → E × Pools Γ) (e : E) : Machine (deferred (engine Γ C r)) := stacked (late Γ) C (.pure (({}, fun _ => (0, none)), (⟨[], [], [], []⟩, e), fun _ => none))
  (fun x (z : Coupled Γ C × (World (setup Γ C) × E) × Pools Γ) => (joint r s μ pass hint x z.1 z.2.1.1 (z.2.1.2, z.2.2)).map fun y => (y.1, y.2.1, (y.2.2.1, y.2.2.2.1), y.2.2.2.2))
  fun _ y z => (y.refuse, z)
abbrev realBelow := onLate r s (Moulin.Engine.real (rules r) s) (entered r s) (fun _ _ l => l) ()
abbrev idealBelow := onLate r s (hybrid (rules r) s π r) (closing r s drawing) (fun _ _ l => l) ()
abbrev simBelow := onLate r s (hybrid (rules r) s π r) (closing r s finishing) (naming r s) (0 : Table Γ)
variable (C) in
/-- The common string, and the string with its trapdoors. -/
def strings : PMF (Crs (setup Γ C)) := (engine Γ C r).start.map (·.1)
variable (C) in
def planted : PMF (Crs (setup Γ C) × Trapdoor (setup Γ C)) := (simulating C r).start.map (·.1)
variable {τ : Testing} (n : Numbers) (B : Adversary (scheme₂ Γ τ (deferred (engine Γ C r))) (Forgery (types Γ)))
/-- The chance in the game of a machine that is drawn first. -/
def chance {ι : Type} (μ : PMF ι) (m : ι → Machine (deferred (engine Γ C r))) : ℝ :=
  (world₂ Γ).env.Pr (opening C >>= fun x => sample μ >>= fun i => sample (m i).start >>= (m i).from τ C n.Qa n.Qs B x)
def RealGame : Prop := (((draw C τ n).after layout).real (rules r)).chance (coupled B) = chance r n B (strings C r) (realBelow r)
def IdealGame : Prop := ((draw C τ n).after layout).ideal.chance ((Moulin.Engine.simulator (rules r)).run (coupled B)) = chance r n B (planted C r) fun y => idealBelow r y.1 y.2
def SimGame : Prop := advantage₂ n C ((simulating C r).run C B) = chance r n B (planted C r) fun y => simBelow r y.1 y.2
def RealTie : Prop := advantage₂ n C B = chance r n B (strings C r) (realBelow r)
def IdealTie : Prop := (chance r n B (planted C r) fun y => idealBelow r y.1 y.2) = chance r n B (planted C r) fun y => simBelow r y.1 y.2

end Glaze.Game.Joined.OnEngine
