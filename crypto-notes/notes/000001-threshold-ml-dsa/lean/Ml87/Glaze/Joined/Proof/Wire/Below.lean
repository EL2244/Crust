import Ml87.Glaze.Joined.Proof.Engine.Below
import Ml87.Glaze.Joined.Statement.EngineWire
-- A copy of `Glaze.Joined.Proof.Wire.Below` at the constants of ML-DSA-87.
/-! # The three machines on real messages, with the alarm -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Common.Threshold Common.Channels Common.KeyOnly Function Classical
open scoped ENNReal
section
variable {Γ : Setting} (τ : Testing) {S : Session Γ} (C : Finset (Party Γ.ρ)) (m : Machine S) (Qa Qs : ℕ) (B : Adversary (scheme₂ Γ τ S) (Forgery (types Γ)))
/-- The game of a machine, where a raised flag is a win. -/
def Machine.flagged (flag : m.σ → Prop) (x : ((types Γ).Pub × (Party Γ.ρ → Option (State₂ Γ))) × (Party Γ.ρ → State₂ Γ)) (z : m.σ) : Oracles Γ Prop :=
  (B x.1).serve (m.answer τ C Qa Qs) (first τ C x.1.1, x.2, z, {}) >>= fun r => (· ∨ flag r.2.2.2.1) <$> verdict τ Qa Qs r.1 r.2.1
end
namespace Wire
open Finset hiding image
open Moulin.Engine (World Crs Trapdoor Account Secrets Results Outputs)
open MoulinUnaided.Engine (honestPart Consistent)
open MoulinUnaided.EngineWire (Suite Parties Named compiling wire)
open Glaze.Game.OnWire (limits desk)
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {Φ : Suite (setup Γ C)} {L E X : Type} (r : ℕ)

variable (Φ) in
/-- The named keys, the tosses and the keys of honest pairs. -/
abbrev Keys := (Named Φ × MoulinUnaided.EngineWire.Tosses.State Φ.plan) × (MoulinUnaided.EngineWire.Handle (setup Γ C) → Option Φ.K)
/-- The parties' code, where `enter` takes outputs into the state `L`, and the real primitives. -/
def ops (s : Crs (setup Γ C)) (enter : Outputs (setup Γ C) → L → PMF L) : (y : MoulinUnaided.EngineWire.Op (bare (setup Γ C)) ⊕ MoulinUnaided.EngineWire.Prim Φ) → (Parties (setup Γ C) × L) × Keys Φ →
    PMF (Two (MoulinUnaided.EngineWire.Op.Ans _) (MoulinUnaided.EngineWire.Prim.Ans Φ) y × (Parties (setup Γ C) × L) × Keys Φ)
  | .inl y, u => (lawWith (fun | .base y, _ => y.elim | .draw exact l, u => (l.pmf exact).map (·, u) | .enter _ e, u => (enter e u).map (some (), ·))
      (ofCoins (MoulinUnaided.EngineWire.parties (F := bare _) (rules r) s y u.1.1)) u.1.2).map fun y => (y.1.1, (y.1.2, y.2), u.2)
  | .inr y, u => (fixed (fun _ => ()) ((MoulinUnaided.EngineWire.primitives y u.2.1).serve
      (fun y => underKeys (O := Empty) (RO := Nothing) Φ.F (.inr (y.1, Φ.hashed y.2))) u.2.2)).map fun y => (y.1.1, u.1, y.1.2, y.2)
variable (Φ) in
abbrev Lines := MoulinUnaided.EngineWire.Desk (setup Γ C) × Parties (setup Γ C) × Keys Φ
/-- One move on real messages. -/
def playing (s : Crs (setup Γ C)) (enter : Outputs (setup Γ C) → L → PMF L) (x : Act Φ) (u : Lines Φ) (l : L) : PMF (x.Reply × Lines Φ × L) :=
  (lawWith (ops r s enter) ((x.on (F := bare _) ()).serve (wire limits s.W) u.1) ((u.2.1, l), u.2.2)).map fun y => (y.1.1, (y.1.2, y.2.1.1, y.2.2), y.2.1.2)
def lodged (e : Outputs (setup Γ C)) : Pools Γ → PMF (Pools Γ) := lodge e.told fun _ => pure fun i => quartetAt ((honestPart e).shares i)
def realHand (s : Crs (setup Γ C)) : (x : (Act Φ ⊕ Notice Γ C) ⊕ Late.Net Γ) → (Lines Φ × Bool) × Pools Γ → PMF (Both Φ x × (Lines Φ × Bool) × Pools Γ)
  | .inl (.inl x), z => (playing r s lodged x z.1.1 z.2).map fun y => (y.1, (y.2.1, z.1.2), y.2.2)
  | .inl (.inr y), z => .pure ((), (z.1.1, z.1.2 || y.isNone), z.2)
  | .inr x, z => ((late Γ).net (· ∈ C) x z.2).map fun y => (y.1, z.1, y.2)

abbrev Names (Γ : Setting) (C : Finset (Party Γ.ρ)) := (MoulinUnaided.EngineWire.naming limits (setup Γ C)).N
/-- The string that the adversary sees. -/
abbrev shown (S : Crs (Names Γ C)) : Crs (setup Γ C) := (MoulinUnaided.EngineWire.naming limits _).str S ⟨.make 0⟩
variable (Φ) in
abbrev Links := (MoulinUnaided.EngineWire.Desk (setup Γ C) × (ℕ → Option ℕ) × MoulinUnaided.EngineWire.Tables Φ) × Moulin.Engine.Tossed (setup Γ C) × World (setup Γ C)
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
def unlinked : Links Φ := ((desk (shown S), fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩), [], ⟨[], [], [], []⟩)
abbrev idealBelow := onLate (Φ := Φ) r (shown S) (netHand r S π drawing (fun _ => true) fun _ _ l => l) (unlinked Φ S, false)
abbrev simBelow := onLate (Φ := Φ) r (shown S) (netHand r S π finishing id (OnEngine.naming r (shown S))) (unlinked Φ S, (0 : Table Γ))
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

end Wire
end Glaze.Game.Joined.OnEngine
