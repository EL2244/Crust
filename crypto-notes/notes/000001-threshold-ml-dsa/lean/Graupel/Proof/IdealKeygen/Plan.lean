import Graupel.Proof.IdealKeygen.Twice
import Graupel.Proof.Tamper.Release.Plan
import Graupel.Statement.IdealKeygen.Claim
open Graupel.Proof
/-! # Graupel after the ideal key generation: the games and the hops -/
noncomputable section
namespace Graupel.IdealKeygen
open Classical Finset Function Common Common.Threshold
open Common (Game Layer Gains Sends)
open Common.Hop (once)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Two.Up.Held (Ask floods)
open Graupel.Proof.Actual (proved)
open Graupel.Tamper (Change Named Near Short any late passing above ora)
open Graupel.Tamper.Release (Opens)
open Graupel.Release (Freed)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-! ## The draw in the terms of the games below -/
def Choice.low (c : Choice) (κ : Up.Keys engine) : PMF (Up.Keys engine) := (c.draw (above κ)).map fun κ' =>
  ⟨κ'.table.below, { κ.k with γ := κ'.Γ }, κ'.sk, κ.x'⟩
def halves (κ : Up.Keys engine) : Bodies := (κ.table.main, κ.table.sub)
def bare {E : Proof.Sign.Engine} (p : Sign.Public E) : Sign.Public E := { p with main := 0, sub := 0 }
def blank {E : Proof.Sign.Engine} (t : Up.Table E) : Up.Table E := { t with toPublic := bare t.toPublic }
/-- A layer that holds the keys beside a state: it shows shown of its view, draws new keys at the choice and replies with reply
of them. At the change it tests the errors, and moves the keys and the state. -/
abbrev drawing {I Q α I' Q' ρ σ Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} [∀ x, Nonempty (R x)] {ν f h l} (o : Q → Bool)
    (shown : I → I) (reply : Up.Keys engine → ρ) (move : Change → Up.Keys engine → σ → σ) :=
  twice (⟨Up.Keys engine × σ, Z, V, ν, f, h, l⟩ : Layer I R α I' R' Bool) o any false (fun d s => (d.passes s.1, d.low s.1, move d s.1 s.2))
    (fun i => (fun y => (shown y.1, (), y.2)) <$> f i) (fun (c : Choice) _ s => c.low s.1) fun κ s => (reply κ, κ, s.2)

/-! ## The games -/
def ideal (strict : Bool) : Game (Given E) (Reply F T N) (Forgery types) := let L := Tamper.Release.recording F T N C strict
  twice L Move.isOracle (refusal F T N) false
    (fun d s => (decide (Short (d.moved s.1.1)), (s.1.1, d.config F T N C s.1.1 s.1.2.1, s.1.2.2), s.2))
    (fun i => (fun y => (hide y.1, (), y.2)) <$> L.first i) (fun (c : Choice) _ s => c.draw s.1.1)
    fun κ s => (bodies κ, (κ, fillConfig F T N (bodies κ) s.1.2.1, s.1.2.2), s.2)
def listing := relayed (D := Choice) (Tamper.Release.listing F T N C) (onBelow Wide.Call.isOra) any id id
  fun (b : Bodies) s => (s.1, (below b s.2.1.1, s.2.1.2), s.2.2)
def shares := let L := Graupel.Release.shares (rosters E T N C) (links F T N C) caps 0
  drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Wide.Op.isOra (Prod.map blank id) halves
    fun d κ s => (d.store E T N C κ s.1, s.2)
def middle := let L := Graupel.Release.middle (rosters E T N C) (links F T N C) caps 0
  drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Wide.Op.isOra (Prod.map blank id) halves
    fun d κ s => (d.store E T N C κ s.1, s.2)
variable (E)
instance : Nonempty (Up.Keys engine) := ⟨(Two.Actual.keys engine).support_nonempty.some⟩
def guard := relayed (D := Choice) (Tamper.Release.guard E T N C) (onBelow Ask.isOra) any (Prod.map bare id) halves
  fun κ s => (s.1, κ, s.2.2)
def holders := let L := Graupel.Release.holders (rosters E T N C) caps 0 Graupel.Release.given
  drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Ask.isOra id id fun d κ s => d.store E T N C κ s
def handed := let L := Graupel.Release.handed (rosters E T N C) caps 0 Graupel.Release.given
  drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Ask.isOra id id fun d κ s => d.store E T N C κ s
def offsets := relayed (D := Choice) (Tamper.Release.offsets E T N C) (onBelow Ask.isOra) any id id
  fun (κ : Up.Keys engine) s => (s.1, ⟨below (halves κ) s.2.T, s.2.d, s.2.y⟩)
def held := let L := Graupel.Release.held (rosters E T N C) caps 0 Graupel.Release.given
  drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Up.Held.Call.isOra id id fun _ _ s => s
def asks := let L := Graupel.Release.asks (rosters E T N C) caps 0 Graupel.Release.given
  drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Up.Held.Call.isOra id id fun _ _ s => s
variable {E}
def sign := twice (I₀ := Unit) (Graupel.Release.sign caps engine) Sign.Call.isOra any false
  (fun d s => (true, (Tamper.shifted d s.1.1, s.1.2), s.2))
  (fun _ => (fun κ => (bare κ.table.toPublic, κ, ((κ.k, seedOf κ.x), .start, ()), Freed.start)) <$> (Up.start engine).via fun z => call (Sum.inr z))
  (fun (c : Choice) κ _ => c.low κ) fun κ s => (halves κ, ((κ.k, seedOf κ.x), s.1.2), s.2)
def tableFree := late (Graupel.Release.core caps engine) Sign.Call.isOra any false
  fun (d : Drift) s => (fun k => (true, ((k, s.1.1.2), s.1.2), s.2)) <$> sample (d.move s.1.1.1)
def tried (m : Sign.Mode) (ok : Mat → Prop := fun _ => True) := late (Graupel.Release.tried caps engine m ok) Sign.Call.isOra any false
  fun (d : Drift) s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (d.move s.1.1)
def plain := Tamper.game (Graupel.Release.plain caps engine.toEngine fun A => Stock.key.map (Common.image A)) Sign.Call.isOra
  fun (d : Drift) s => (true, ({ s.1.1 with r := fun k => s.1.1.r k + (d.1.1 k + d.2.1 k) }, s.1.2), s.2)

/-! ## The hops -/
def Always (p : ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (_ : Finset Party), Adversary F T N → Prop) : Prop :=
  ∀ E F T N C A, T ≤ N → N ≤ 128 → #C < T → p E F T N C A
open Graupel.Tamper (Fitting resharing)
def Outer : Prop := Always fun _ F T N C A => forge F T N C Opens A ≤ outer F T N C A + 1 / 2 ^ 257 + Game.chance (ideal F T N C false) A
def Mus : Prop := Always fun _ F T N C A => ∀ (v : Gains) (M : ℕ), v.Bounds (isOracle F T N) A → Sends (isOracle F T N) A M →
  (ideal F T N C false).chance A ≤ (ideal F T N C true).chance A + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512)
def Mirrors : Prop := Always fun _ F T N C A => (ideal F T N C true).chance A ≤
  (Commit.real (Up.seals caps engine.toEngine)).chance ((shares F T N C).run ((listing F T N C).run ((toWide F T N C).run A)))
def Waits : Prop := Fitting fun _ F T N C => ∀ B,
  (Commit.last (Up.seals caps engine.toEngine)).chance ((shares F T N C).run ((listing F T N C).run B)) ≤
    (Up.Pad.real (Wide.pads (rosters _ T N C) (links F T N C))).chance ((middle F T N C).run ((listing F T N C).run B))
def Agrees : Prop := Fitting fun E F T N C => ∀ B,
  (Up.Pad.ideal (Wide.pads (rosters _ T N C) (links F T N C))).chance ((middle F T N C).run ((listing F T N C).run B)) ≤
    (once Up.Draws.dist false).chance ((holders E T N C).run ((guard E T N C).run ((toHanded F T N C).run ((control F T N C).run B))))
def Fresh : Prop := Fitting fun E _ T N C => ∀ B,
  (once Up.Draws.dist true).chance ((holders E T N C).run B) ≤ Game.chance (handed E T N C) B
def Avoids : Prop := Always fun E F T N C A => ∀ i, Law.Calls (onBelow resharing)
  ((guard E T N C).run ((toHanded F T N C).run ((control F T N C).run ((toWide F T N C).run A))) i) 0
def Relayed : Prop := Fitting fun E _ T N C => ∀ B, (∀ i, Law.Calls (onBelow resharing) (B i) 0) →
  Game.chance (handed E T N C) B ≤ Game.chance (held E T N C) ((offsets E T N C).run B)
variable (E) in
/-- The keys for which some draw and change pass the test and miss the bounds on phases have chance at most e. -/
def Rare (e : ℝ) : Prop := chance (Two.Actual.keys engine) (fun κ => ∃ c : Choice, ∃ κ' ∈ (c.low κ).support, ∃ d : Change,
  d.passes κ' ∧ ¬ (rosters E T N C).Exact (d.low κ')) ≤ .ofReal e
def Ranged : Prop := ∀ (E : Evaluator) T N C ε, 0 ≤ ε → Correct E ε → Rare E T N C (ε + 2 ^ (-194 : ℝ))
def Hop5 : Prop := Fitting fun E _ T N C => ∀ e, 0 ≤ e → Rare E T N C e → ∀ B, Game.chance (held E T N C) B ≤
  (floods (Sign.Top.dist engine.toEngine) N 0 SumRequest.real).chance ((asks E T N C).run B) + e
def Known : Prop := Fitting fun E _ T N C => ∀ B,
  (floods (Sign.Top.dist engine.toEngine) N 0 (SumRequest.ideal (2 ^ caps.bits))).chance
      ((asks E T N C).run ((offsets E T N C).run ((guard E T N C).run B))) ≤
    Game.chance sign ((toSign E T N C).run ((toHeld E T N C).run B))
section
open Graupel.Proof.Sign (Positive eTau eName eCell eSeed eSmooth eApart phi gap Smooth)
def Rows : Prop := ∀ B, Game.chance sign B ≤ Game.chance tableFree (toCore.run B) +
  (advantage openingLwe (toOpening.run B ()) + advantage circular (toCircular.run B ()))
def Hop12 : Prop := ∀ B v, Positive v → v.Bounds ora B → Common.Near (Game.chance tableFree B) (Game.chance (tried .real) (toInner.run B))
  (2 * v.freshX 1 (Sign.own caps) caps.blocks eTau + v.freshX 1 (Sign.own caps) caps.blocks eName)
  (2 * v.freshE 1 (Sign.own caps) caps.blocks eTau + v.freshE 1 (Sign.own caps) caps.blocks eName +
    gap (Sign.blocks engine.toEngine) (toBlocks.run B ()))
def Hop7 : Prop := ∀ B, Game.chance (tried .real) B ≤ Game.chance (tried .real fun A => Smooth A ∧ Sign.Apart A) B + (eSmooth + eApart)
def Hop8 : Prop := ∀ B (v : Gains), v.Bounds ora B → Common.Near (Game.chance (tried .real fun A => Smooth A ∧ Sign.Apart A) B)
  (Game.chance (tried .set) B) (v.freshX 1 (Sign.own caps) caps.tries eCell) (v.freshE 1 (Sign.own caps) caps.tries eCell)
def Hop9 : Prop := ∀ B v, Positive v → v.Bounds ora B → Common.Near (Game.chance (tried .set) B) (Game.chance (tried .ideal) B)
  (2 * v.freshX 1 (Sign.own caps) caps.tries Lock.mass)
  (2 * v.freshE 1 (Sign.own caps) caps.tries Lock.mass + Lock.advantages (Sign.setup caps engine) (toLock.run B))
def Hop10 : Prop := ∀ B v, Positive v → v.Bounds ora B → Common.Near (Game.chance (tried .ideal) B) (Game.chance (tried .hidden) B)
  (v.hideX 1 (Sign.own caps) eSeed) (v.hideE 1 (Sign.own caps) eSeed)
def Hop13 : Prop := ∀ B, Game.chance (tried .hidden) B ≤ phi ^ caps.tries * Game.chance (tried .early) B + eSmooth
def Hop14 : Prop := ∀ B, Game.chance (tried .early) B ≤ proved.CG * Game.chance (tried .sim) B ^ (1 - 1 / 450 : ℝ) + proved.est
def Hop15 : Prop := ∀ B, Game.chance (tried .sim) B ≤ proved.eγ + proved.Fρ * keyTestRate⁻¹ * plain.chance B
def Ending : Prop := ∀ B (v : Gains), Positive v → v.Bounds ora B → (∀ i, Leaves Key.Hinted (B i)) → plain.chance B ≤
  LastMessage.unseen * (√(World.rom.nma65 true (toForger.run B) + v.freshE 1 (Sign.own caps) caps.tries eCell) +
    v.freshX 1 (Sign.own caps) caps.tries eCell) ^ 2 + (max 0 (v.search 1 (Sign.own caps) (1 / 2 ^ 512)) + 1 / 2 ^ 198)
end
structure Hops : Prop where
  (outer : Outer) (mus : Mus) (mirrors : Mirrors) (waits : Waits) (agrees : Agrees) (fresh : Fresh) (avoids : Avoids)
  (relayed : Relayed) (ranged : Ranged) (hop5 : Hop5) (known : Known) (rows : Rows) (hop12 : Hop12) (hop7 : Hop7) (hop8 : Hop8)
  (hop9 : Hop9) (hop10 : Hop10) (hop13 : Hop13) (hop14 : Hop14) (hop15 : Hop15) (ending : Ending)
end Graupel.IdealKeygen
