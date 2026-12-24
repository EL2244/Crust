import Ml87.Glaze.Joined.Proof.Wire.Below
import Ml87.Glaze.SmallPool.Proof.Wire.Names
-- At the constants of ML-DSA-87.
/-! # The three machines on real messages, with the alarm

The steps of the same file of the joined form that read the layout, for both families. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Common hiding Vec
open Common.Threshold Common.Channels Common.KeyOnly Function Classical
open scoped ENNReal
end Glaze.Game.Joined.OnEngine.Squares

namespace Glaze.Game.Joined.OnEngine.Wire.Squares
open Common hiding Vec
open Common.Threshold Common.Channels Common.KeyOnly Function Classical
open scoped ENNReal
open Finset hiding image
open Moulin.Engine (World Crs Trapdoor Account Secrets Results Outputs)
open MoulinUnaided.Engine (honestPart Consistent)
open MoulinUnaided.EngineWire (Suite Parties Named compiling wire)
open Glaze.Game.OnWire (limits desk)
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {Φ : Suite (setup Γ C)} {L E X : Type} (r : ℕ)

/-- The parties' code, where `enter` takes outputs into the state `L`, and the real primitives. -/
def ops (s : Crs (setup Γ C)) (enter : Outputs (setup Γ C) → L → PMF L) : (y : MoulinUnaided.EngineWire.Op (bare (setup Γ C)) ⊕ MoulinUnaided.EngineWire.Prim Φ) → (Parties (setup Γ C) × L) × Keys Φ →
    PMF (Two (MoulinUnaided.EngineWire.Op.Ans _) (MoulinUnaided.EngineWire.Prim.Ans Φ) y × (Parties (setup Γ C) × L) × Keys Φ)
  | .inl y, u => (lawWith (fun | .base y, _ => y.elim | .draw exact l, u => (l.pmf exact).map (·, u) | .enter _ e, u => (enter e u).map (some (), ·))
      (ofCoins (MoulinUnaided.EngineWire.parties (F := bare _) (rules r) s y u.1.1)) u.1.2).map fun y => (y.1.1, (y.1.2, y.2), u.2)
  | .inr y, u => (fixed (fun _ => ()) ((MoulinUnaided.EngineWire.primitives y u.2.1).serve
      (fun y => underKeys (O := Empty) (RO := Nothing) Φ.F (.inr (y.1, Φ.hashed y.2))) u.2.2)).map fun y => (y.1.1, u.1, y.1.2, y.2)
/-- One move on real messages. -/
def playing (s : Crs (setup Γ C)) (enter : Outputs (setup Γ C) → L → PMF L) (x : Act Φ) (u : Lines Φ) (l : L) : PMF (x.Reply × Lines Φ × L) :=
  (lawWith (ops r s enter) ((x.on (F := bare _) ()).serve (wire limits s.W) u.1) ((u.2.1, l), u.2.2)).map fun y => (y.1.1, (y.1.2, y.2.1.1, y.2.2), y.2.1.2)
def realHand (s : Crs (setup Γ C)) : (x : (Act Φ ⊕ Notice Γ C) ⊕ Late.Net Γ) → (Lines Φ × Bool) × Pools Γ → PMF (Both Φ x × (Lines Φ × Bool) × Pools Γ)
  | .inl (.inl x), z => (playing r s lodged x z.1.1 z.2).map fun y => (y.1, (y.2.1, z.1.2), y.2.2)
  | .inl (.inr y), z => .pure ((), (z.1.1, z.1.2 || y.isNone), z.2)
  | .inr x, z => ((late Γ).net (· ∈ C) x z.2).map fun y => (y.1, z.1, y.2)
/-- What lies above the simulator: the functionality, whose final call acts by `f`, and the samplers. -/
def tops (f : Account (setup Γ C) → Secrets → Results → Pools Γ → PMF (Pools Γ)) : (y : Moulin.Engine.Top (boxed (setup Γ C))) → Moulin.Engine.Tossed (setup Γ C) × Pools Γ → PMF (y.Reply _ × Moulin.Engine.Tossed (setup Γ C) × Pools Γ)
  | .base (.final a u out), w => if Consistent layout w.1 a u out then (f a u out w.2).map (some (), w.1, ·) else .pure (none, w)
  | .base (.toss ρ v), w => if w.1.length < Cap.R then (Common.unif _).map fun g => (some g, (ρ, v, g) :: w.1, w.2) else .pure (none, w)
  | .draw exact l, w => (l.pmf exact).map (·, w) | .enter .., w => .pure (none, w)
variable (S : Crs (Names Γ C)) (π : Trapdoor (Names Γ C)) (f : Account (setup Γ C) → Secrets → Results → Pools Γ → PMF (Pools Γ))
/-- A move of the engine's network under the simulator. -/
def moving (y : Moulin.Engine.Move (boxed (setup Γ C))) (u : World (setup Γ C) × Moulin.Engine.Tossed (setup Γ C) × Pools Γ) : PMF (y.Reply × World (setup Γ C) × Moulin.Engine.Tossed (setup Γ C) × Pools Γ) :=
  let ν := MoulinUnaided.EngineWire.naming limits (setup Γ C)
  (lawWith (tops f) (ofCoins (MoulinUnaided.Engine.Shared.answer (rules r) (ν.str S) (MoulinUnaided.Engine.Shared.hybrid (rules r) (ν.str S) (ν.keys π) r) y u.1)) u.2).map fun y => (y.1.1, y.1.2, y.2)
/-- One move on real messages, through the compiler. -/
def netting (x : Act Φ) (u : Links Φ) (l : Pools Γ) : PMF (x.Reply × Links Φ × Pools Γ) :=
  (lawWith (moving r S π f) (((x.on (F := boxed _) ()).serve (wire limits (shown S).W) u.1.1).serve (compiling limits S) u.1.2) (u.2.2, u.2.1, l)).map fun y =>
    (y.1.1.1, ((y.1.1.2, y.1.2), y.2.2.1, y.2.1), y.2.2.2)
def netHand (alarm : E → E) (hint : Seat Γ C → World (setup Γ C) → E × Pools Γ → E × Pools Γ) : (x : (Act Φ ⊕ Notice Γ C) ⊕ Late.Net Γ) → (Links Φ × E) × Pools Γ → PMF (Both Φ x × (Links Φ × E) × Pools Γ)
  | .inl (.inl x), z => (netting r S π f x z.1.1 z.2).map fun y => (y.1, (y.2.1, z.1.2), y.2.2)
  | .inl (.inr none), z => .pure ((), (z.1.1, alarm z.1.2), z.2)
  | .inl (.inr (some y)), z => let u := hint y z.1.1.2.2 (z.1.2, z.2); .pure ((), (z.1.1, u.1), u.2)
  | .inr x, z => ((late Γ).net (· ∈ C) x z.2).map fun y => (y.1, z.1, y.2)
/-- `couple` over a host, from the state `e`. -/
abbrev onLate (s : Crs (setup Γ C)) (hand : (x : (Act Φ ⊕ Notice Γ C) ⊕ Late.Net Γ) → X × Pools Γ → PMF (Both Φ x × X × Pools Γ)) (e : X) : Machine (deferred (wired Φ r)) :=
  stacked (late Γ) C (.pure (({}, fun _ => (0, none)), e, fun _ => none))
    (fun x (z : Coupled Φ × X × Pools Γ) => (lawWith hand (couple r s x z.1) z.2).map fun y => (y.1.1, y.1.2, y.2)) fun _ y z => (y.refuse, z)
variable (Φ)
abbrev realBelow (s : Crs (setup Γ C)) := onLate (Φ := Φ) r s (realHand r s) ((desk s, ⟨[], [], 0⟩, (fun _ _ _ => default, .init _), fun _ => none), false)
abbrev idealBelow := onLate (Φ := Φ) r (shown S) (netHand r S π drawing (fun _ => true) fun _ _ l => l) (unlinked Φ S, false)
abbrev simBelow := onLate (Φ := Φ) r (shown S) (netHand r S π finishing id (OnEngine.Squares.naming r (shown S))) (unlinked Φ S, (0 : Table Γ))
def strings : PMF (Crs (setup Γ C)) := (wired Φ r).start.map (·.1)
def planted : PMF (Crs (Names Γ C) × Trapdoor (Names Γ C)) := (simulating Φ r).start.map (·.1)
variable {Φ} {τ : Testing} (n : Numbers) (B : Adversary (scheme₂ Γ τ (deferred (wired Φ r))) (Forgery (types Γ)))
def chance {ι : Type} (μ : PMF ι) (m : ι → Machine (deferred (wired Φ r))) (flag : ∀ i, (m i).σ → Prop) : ℝ :=
  (world₂ Γ).env.Pr (opening C >>= fun x => sample μ >>= fun i => sample (m i).start >>= (m i).flagged τ C n.Qa n.Qs B (flag i) x)
def realChance : ℝ := chance r n B (strings Φ r) (realBelow Φ r) fun _ z => z.2.1.2
def idealChance : ℝ := chance r n B (planted Φ r) (fun y => idealBelow Φ r y.1 y.2) fun _ z => z.2.1.2
def simChance : ℝ := chance r n B (planted Φ r) (fun y => simBelow Φ r y.1 y.2) fun _ _ => False
def RealGame : Prop := Game.OnWire.chance (rules r) ((above τ n Φ).after layout) (coupled B) = realChance r n B
def IdealGame : Prop := ((alarmedDraw (draw C τ n)).after layout).ideal.chance
  ((MoulinUnaided.Engine.Shared.simulator (MoulinUnaided.EngineWire.naming limits _) (rules r)).run (Game.OnWire.compile (coupled (n := n) B))) = idealChance r n B
def SimGame : Prop := advantage₂ n C ((simulating Φ r).run C B) = simChance r n B
def RealTie : Prop := advantage₂ n C B ≤ realChance r n B
def IdealTie : Prop := idealChance r n B ≤ simChance r n B
end Glaze.Game.Joined.OnEngine.Wire.Squares
