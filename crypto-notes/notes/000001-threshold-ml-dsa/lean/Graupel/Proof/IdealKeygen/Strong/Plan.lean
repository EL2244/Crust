import Graupel.Proof.IdealKeygen.Plan
import Graupel.Proof.Tamper.Strong.Plan
import Graupel.Statement.IdealKeygen.Strong.Claim
open Graupel.Proof
/-! # Graupel after the ideal key generation: the games and the hops for the strong form by points

The games down to the ideal signer take the choice and the change. The games below the table are those of
Tamper.Strong.Plan, at the law that draws Γ on the coset. -/
noncomputable section
namespace Graupel.IdealKeygen.Strong
open Classical Finset Function Common Common.Threshold
open Common (Game Layer Gains Sends)
open Common.Hop (once)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Two.Up.Held (Ask floods)
open Graupel.Tamper (Change Named Short any Fitting resharing)
open Graupel.Tamper.Release (Opens)
open Graupel.Tamper.Strong (okBelow Turn Low)
open Graupel.Release.Marks (beyondGoal Points)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-! ## The games -/
/-- The real game, won by a packed list that goes beyond the released attempts. -/
def beyond (B : Adversary F T N) : ℝ := (course F T N C Opens).success C (beyondGoal F T N) B
def ideal (strict : Bool) : Game (Given E) (Reply F T N) (Forgery types) := let L := Tamper.Strong.recording F T N C strict
  twice L Move.isOracle (refusal F T N) false
    (fun d s => (decide (Short (d.moved s.1.1)), (s.1.1, d.config F T N C s.1.1 s.1.2.1, s.1.2.2), s.2))
    (fun i => (fun y => (hide y.1, (), y.2)) <$> L.first i) (fun (c : Choice) _ s => c.draw s.1.1)
    fun κ s => (bodies κ, (κ, fillConfig F T N (bodies κ) s.1.2.1, s.1.2.2), s.2)
def listing := relayed (D := Choice) (Tamper.Strong.listing F T N C) (onBelow Wide.Call.isOra) any id id
  fun (b : Bodies) s => (s.1, (below b s.2.1.1, s.2.1.2), s.2.2)
def shares := let L := Graupel.Release.Marks.shares (rosters E T N C) (links F T N C) caps 0
  IdealKeygen.drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Wide.Op.isOra (Prod.map blank id) halves
    fun d κ s => (d.store E T N C κ s.1, s.2)
def middle := let L := Graupel.Release.Marks.middle (rosters E T N C) (links F T N C) caps 0
  IdealKeygen.drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Wide.Op.isOra (Prod.map blank id) halves
    fun d κ s => (d.store E T N C κ s.1, s.2)
variable (E)
def guard := relayed (D := Choice) (Tamper.Strong.guard E T N C) (onBelow Ask.isOra) any (Prod.map bare id) halves
  fun κ s => (s.1, κ, s.2.2)
def holders := let L := Graupel.Release.holders (rosters E T N C) caps 0 Graupel.Release.Marks.given
  IdealKeygen.drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Ask.isOra id id fun d κ s => d.store E T N C κ s
def handed := let L := Graupel.Release.handed (rosters E T N C) caps 0 Graupel.Release.Marks.given
  IdealKeygen.drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Ask.isOra id id fun d κ s => d.store E T N C κ s
def offsets := relayed (D := Choice) (Tamper.Strong.offsets E T N C) (onBelow Ask.isOra) any id id
  fun (κ : Up.Keys engine) s => (s.1, ⟨below (halves κ) s.2.T, s.2.d, s.2.y⟩)
def held := let L := Graupel.Release.held (rosters E T N C) caps 0 Graupel.Release.Marks.given
  IdealKeygen.drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Up.Held.Call.isOra id id fun _ _ s => s
def asks := let L := Graupel.Release.asks (rosters E T N C) caps 0 Graupel.Release.Marks.given
  IdealKeygen.drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Up.Held.Call.isOra id id fun _ _ s => s
variable {E}
def sign := twice (I₀ := Unit) (Graupel.Release.Marks.sign caps engine) Sign.Call.isOra any false
  (fun d s => (true, (Tamper.shifted d s.1.1, s.1.2), s.2))
  (fun _ => (fun κ => (bare κ.table.toPublic, κ, ((κ.k, seedOf κ.x), .start, ()), Points.start)) <$>
    (Up.start engine).via fun z => call (Sum.inr z))
  (fun (c : Choice) κ _ => c.low κ) fun κ s => (halves κ, ((κ.k, seedOf κ.x), s.1.2), s.2)

/-! ## The hops -/
def Split : Prop := ∀ E (F : Primitives E) T N C n (A : Lister F T N), (∀ x, Leaves (·.2.2.length ≤ n) (A x)) →
  forge F T N C Opens A ≤ advMsis F T N C n A + beyond F T N C (sorted F T N n A)
def Outer : Prop := Always fun _ F T N C B => beyond F T N C B ≤ outer F T N C B + 1 / 2 ^ 257 + Game.chance (ideal F T N C false) B
def Mus : Prop := Always fun _ F T N C B => ∀ (v : Gains) (M : ℕ), v.Bounds (isOracle F T N) B → Sends (isOracle F T N) B M →
  (ideal F T N C false).chance B ≤ (ideal F T N C true).chance B + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512)
def Mirrors : Prop := Always fun _ F T N C B => (∀ x, Leaves (fun f : Forgery types => weight f.sig.h ≤ 55) (B x)) →
  (ideal F T N C true).chance B ≤
    (Commit.real (Up.seals caps engine.toEngine)).chance ((shares F T N C).run ((listing F T N C).run ((toWide F T N C).run B)))
def Waits : Prop := Fitting fun _ F T N C => ∀ B,
  (Commit.last (Up.seals caps engine.toEngine)).chance ((shares F T N C).run ((listing F T N C).run B)) ≤
    (Up.Pad.real (Wide.pads (rosters _ T N C) (links F T N C))).chance ((middle F T N C).run ((listing F T N C).run B))
def Agrees : Prop := Fitting fun E F T N C => ∀ B,
  (Up.Pad.ideal (Wide.pads (rosters _ T N C) (links F T N C))).chance ((middle F T N C).run ((listing F T N C).run B)) ≤
    (once Up.Draws.dist false).chance ((holders E T N C).run ((guard E T N C).run ((toHanded F T N C).run ((control F T N C).run B))))
def Fresh : Prop := Fitting fun E _ T N C => ∀ B,
  (once Up.Draws.dist true).chance ((holders E T N C).run B) ≤ Game.chance (handed E T N C) B
def Avoids : Prop := Always fun E F T N C B => ∀ i, Law.Calls (onBelow resharing)
  ((guard E T N C).run ((toHanded F T N C).run ((control F T N C).run ((toWide F T N C).run B))) i) 0
def Relayed : Prop := Fitting fun E _ T N C => ∀ B, (∀ i, Law.Calls (onBelow resharing) (B i) 0) →
  Game.chance (handed E T N C) B ≤ Game.chance (held E T N C) ((offsets E T N C).run B)
def Hop5 : Prop := Fitting fun E _ T N C => ∀ e, 0 ≤ e → Rare E T N C e → ∀ B, Game.chance (held E T N C) B ≤
  (floods (Sign.Top.dist engine.toEngine) N 0 SumRequest.real).chance ((asks E T N C).run B) + e
def Sounds : Prop := ∀ E (F : Primitives E) T N C n (A : Lister F T N) v M i,
  Sign.Low.Gives (okBelow (okBelow (Sign.Low.trueAsk v i.1.rho M))) (Sign.Low.Sound v ⟨i.1.rho, M, high i.1.T⟩)
    ((toHanded F T N C).run ((control F T N C).run ((toWide F T N C).run (sorted F T N n A))) i)
def Known : Prop := Fitting fun E _ T N C => ∀ B,
  (∀ v M i, Sign.Low.Gives (okBelow (okBelow (Sign.Low.trueAsk v i.1.rho M))) (Sign.Low.Sound v ⟨i.1.rho, M, high i.1.T⟩) (B i)) →
  (floods (Sign.Top.dist engine.toEngine) N 0 (SumRequest.ideal (2 ^ caps.bits))).chance
      ((asks E T N C).run ((offsets E T N C).run ((guard E T N C).run B))) ≤
    Game.chance sign ((toSign E T N C).run ((toHeld E T N C).run B))
def Rows : Prop := ∀ B, Game.chance sign B ≤ Game.chance (Tamper.Strong.tableFree drawing) (toCore.run B) +
  (advantage openingLwe (toOpening.run B ()) + advantage circular (toCircular.run B ()))
structure Hops : Prop where
  (split : Split) (outer : Outer) (mus : Mus) (mirrors : Mirrors) (waits : Waits) (agrees : Agrees) (fresh : Fresh) (avoids : Avoids)
  (relayed : Relayed) (hop5 : Hop5) (sounds : Sounds) (known : Known) (rows : Rows) (turn : Turn drawing Drift.real) (low : Low)
end Graupel.IdealKeygen.Strong
