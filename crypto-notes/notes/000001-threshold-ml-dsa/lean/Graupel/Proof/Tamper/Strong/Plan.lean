import Graupel.Proof.Strong.Release.Plan
import Graupel.Proof.Tamper.Release.Plan
import Graupel.Statement.Tamper.Strong.Claim
open Graupel.Proof
/-! # Graupel after a tampered key generation: the games and the hops for the strong form by points

Each game is a game of the proof for the strong form at a true release that also takes the change. The games below the table
are written for each law of the new Γ, so they serve the proof after the ideal key generation too. -/
noncomputable section
namespace Graupel.Tamper.Strong
open Classical Finset Function Common Common.Threshold
open Common (Game Layer Gains Sends)
open Common.Hop (once)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Two.Up.Held (Ask floods)
open Graupel.Proof.Actual (proved)
open Graupel.Release (recorded)
open Graupel.Release.Marks (beyondGoal Done)
open Graupel.Tamper.Release (Opens entries)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-! ## The games above the table -/
/-- The real game, won by a packed list that goes beyond the released attempts. -/
def beyond (B : Adversary F T N) : ℝ := (course F T N C Opens).success C (beyondGoal F T N) B
/-- The game with fresh coins and the record, before the change is added. -/
def recording (strict : Bool) : Game (Given E) (Moves F T N) (Forgery types) := let Γ := Graupel.ideal F T N .opened C strict
  recorded (keeping F T N C Γ.ν (fun z => call (Sum.inr (Sum.inl z))) [] Γ.host Γ.last) []
    (fun x s r l => entries F T N Opens s.1 s.2.1 x r.1 ++ l)
    fun f s l => (Graupel.Release.Marks.ideal F T N C strict).last f (s.2, blank l)
def ideal (strict : Bool) : Game (Given E) (Named (Moves F T N) Change) (Forgery types) :=
  late (recording F T N C strict) Move.isOracle (refusal F T N) false
    fun d s => pure (decide (Short (d.moved s.1.1)), (s.1.1, d.config F T N C s.1.1 s.1.2.1, s.1.2.2), s.2)
def listing := passing (Graupel.Release.Marks.control (rosters E T N C) (links F T N C) caps) Wide.Call.isOra any ((none, [], []), [])
  id fun (d : Change) s => pure ((d.below s.1.1, s.1.2), s.2)
def shares := late (Graupel.Release.Marks.shares (rosters E T N C) (links F T N C) caps 0) Wide.Op.isOra any false
  fun (d : Change) s => pure (d.passes s.1, d.low s.1, d.store E T N C s.1 s.2.1, s.2.2)
def middle := late (Graupel.Release.Marks.middle (rosters E T N C) (links F T N C) caps 0) Wide.Op.isOra any false
  fun (d : Change) s => pure (d.passes s.1, d.low s.1, d.store E T N C s.1 s.2.1, s.2.2)
variable (E)
def guard := passing (Graupel.Release.Marks.guard (rosters E T N C)) Ask.isOra any (none, []) id
  fun (d : Change) s => pure (d.low s.1, s.2)
def holders := late (Graupel.Release.holders (rosters E T N C) caps 0 Graupel.Release.Marks.given) Ask.isOra any false
  fun (d : Change) s => pure (d.passes s.1, d.low s.1, d.store E T N C s.1 s.2)
def handed := game (Graupel.Release.handed (rosters E T N C) caps 0 Graupel.Release.Marks.given) Ask.isOra
  fun (d : Change) s => (d.passes s.1, d.low s.1, d.store E T N C s.1 s.2)
def offsets := passing (Graupel.Release.passing (Reductions.toHeld (rosters E T N C) (Sign.Output × List Done)) (Up.Keys engine))
  Ask.isOra any (none, []) id fun (d : Change) s => pure ⟨d.below s.T, d.disks E T N C 0 s.d, s.y⟩
def held := game (Graupel.Release.held (rosters E T N C) caps 0 Graupel.Release.Marks.given) Up.Held.Call.isOra
  fun (d : Change) s => (d.passes s.1, d.low s.1, s.2)
def asks := late (Graupel.Release.asks (rosters E T N C) caps 0 Graupel.Release.Marks.given) Up.Held.Call.isOra any false
  fun (d : Change) s => pure (d.passes s.1, d.low s.1, s.2)
variable {E}
def sign := game (Graupel.Release.Marks.sign caps engine) Sign.Call.isOra fun d s => (true, (shifted d s.1.1, s.1.2), s.2)

/-! ## The games below the table -/
section
variable {D : Type} (law : D → Pair → Gamma → PMF Gamma) (shift : D → Fin 128 → ℝ)
/-- The layer between the games with and without labels, which passes the change on. -/
abbrev inner (D : Type) := passing Reductions.toInner Sign.Call.isOra any none (id : D → D) fun _ s => pure s
def tableFree := late (Graupel.Release.Marks.core caps engine) Sign.Call.isOra any false
  fun (d : D) s => (fun k => (true, ((k, s.1.1.2), s.1.2), s.2)) <$> sample (turned law d s.1.1.1)
def tried (m : Sign.Mode) (ok : Mat → Prop := fun _ => True) := late (Graupel.Release.Marks.tried caps engine m ok) Sign.Call.isOra any
  false fun (d : D) s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (turned law d s.1.1)
def plain := game (Graupel.Release.Marks.plain caps engine.toEngine fun A => Stock.key.map (Common.image A)) Sign.Call.isOra
  fun (d : D) s => (true, ({ s.1.1 with r := fun k => s.1.1.r k + shift d k }, s.1.2), s.2)
/-- What the hops use of the law and the shift. The new Γ lies near its centre, its rounding error is forgotten beside the
shift, and the shift tilts the rate of acceptance by little. -/
structure Turn : Prop where
  near : ∀ d s, ∀ γ ∈ (roundedGamma (gammaCentre s)).support, ∀ γ' ∈ (law d s γ).support,
    ∑ k, ((γ' k : ℤ) - gammaCentre s k) ^ 2 ≤ (109000 : ℝ) ^ 2
  forgets : ∀ d s P, avg (roundedGamma (gammaCentre s)) (fun γ => avg (law d s γ) fun γ' =>
      Gamma.worth engine.toEngine caps.tries P (fun k => γ' k - gammaCentre s k) 0) ≤ .ofReal (2 ^ (0.0001 : ℝ)) *
    avg (Rejection.gridGaussian caps.bits) fun r => Gamma.worth engine.toEngine caps.tries P (fun k => r k + shift d k) 0
  tilt : ∀ d c, GoodChallenge c → |∑ k, (autocorrelation c k : ℝ) * shift d k| ≤ 128 * (12 * 1) + 136 * 11900
end

/-! ## The hops above the table -/
/-- Two signatures at one point solve MSIS, and otherwise the valid signatures are packed. -/
def Split : Prop := ∀ E (F : Primitives E) T N C n (A : Lister F T N), (∀ x, Leaves (·.2.2.length ≤ n) (A x)) →
  forge F T N C Opens A ≤ advMsis F T N C n A + beyond F T N C (sorted F T N n A)
def Outer : Prop := Always fun _ F T N C B => beyond F T N C B ≤ outer F T N C B + 1 / 2 ^ 257 + (ideal F T N C false).chance B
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
def Fresh : Prop := Fitting fun E _ T N C => ∀ B, (once Up.Draws.dist true).chance ((holders E T N C).run B) ≤ (handed E T N C).chance B
def Avoids : Prop := Fitting fun E _ T N C => ∀ B, (∀ i, Law.Calls resharing (B i) 0) → ∀ i, Law.Calls resharing ((guard E T N C).run B i) 0
def Relayed : Prop := Fitting fun E _ T N C => ∀ B, (∀ i, Law.Calls resharing (B i) 0) →
  (handed E T N C).chance B ≤ (held E T N C).chance ((offsets E T N C).run B)
def Hop5 : Prop := Fitting fun E _ T N C => ∀ e, 0 ≤ e → Rare E T N C e → ∀ B,
  (held E T N C).chance B ≤ (floods (Sign.Top.dist engine.toEngine) N 0 SumRequest.real).chance ((asks E T N C).run B) + e
/-- The test ok on the replies to the calls in Q, and no test on further calls. -/
def okBelow {Q D : Type} {R : Q → Type} {W : D → Type} (ok : (x : Q) → R x → Prop) : (x : Q ⊕ D) → Two R W x → Prop
  | .inl x, r => ok x r
  | .inr _, _ => True
/-- Under exact replies of the hash and of the matrix, the packed list holds valid signatures with distinct commitments. -/
def Sounds : Prop := ∀ E (F : Primitives E) T N C n (A : Lister F T N) v M i, Sign.Low.Gives (okBelow (Sign.Low.trueAsk v i.1.rho M))
  (Sign.Low.Sound v ⟨i.1.rho, M, high i.1.T⟩) ((toHanded F T N C).run ((control F T N C).run ((toWide F T N C).run (sorted F T N n A))) i)
def Known : Prop := Fitting fun E _ T N C => ∀ B,
  (∀ v M i, Sign.Low.Gives (okBelow (Sign.Low.trueAsk v i.1.rho M)) (Sign.Low.Sound v ⟨i.1.rho, M, high i.1.T⟩) (B i)) →
  (floods (Sign.Top.dist engine.toEngine) N 0 (SumRequest.ideal (2 ^ caps.bits))).chance
      ((asks E T N C).run ((offsets E T N C).run ((guard E T N C).run B))) ≤
    sign.chance ((Release.toSign E T N C).run ((toHeld E T N C).run B))
def Rows : Prop := ∀ B, sign.chance B ≤ splitFactor * (Game.chance (tableFree moving) (toCore.run B) +
  (advantage openingLwe (toOpening.run B ()) + advantage circular (toCircular.run B ()) + proved.eK))

/-! ## The hops below the table -/
section
open Graupel.Proof.Sign (Positive eTau eName eCell eSeed eSmooth eApart phi gap Smooth)
/-- One statement for all changes and laws. -/
def Laws (p : ∀ {D : Type}, (D → Pair → Gamma → PMF Gamma) → Prop) : Prop := ∀ D (law : D → Pair → Gamma → PMF Gamma), p law
/-- One statement for all changes, laws and shifts that meet Turn. -/
def Turns (p : ∀ {D : Type}, (D → Pair → Gamma → PMF Gamma) → (D → Fin 128 → ℝ) → Prop) : Prop :=
  ∀ D (law : D → Pair → Gamma → PMF Gamma) shift, Turn law shift → p law shift
def Hop12 : Prop := Laws fun law => ∀ B v, Positive v → v.Bounds ora B →
  Common.Near (Game.chance (tableFree law) B) (Game.chance (tried law .real) ((inner _).run B))
    (2 * v.freshX 1 (Sign.own caps) caps.blocks eTau + v.freshX 1 (Sign.own caps) caps.blocks eName)
    (2 * v.freshE 1 (Sign.own caps) caps.blocks eTau + v.freshE 1 (Sign.own caps) caps.blocks eName +
      gap (Sign.blocks engine.toEngine) ((toBlocks law).run B ()))
def Hop7 : Prop := Laws fun law => ∀ B,
  Game.chance (tried law .real) B ≤ Game.chance (tried law .real fun A => Smooth A ∧ Sign.Apart A) B + (eSmooth + eApart)
def Hop8 : Prop := Laws fun law => ∀ B (v : Gains), v.Bounds ora B →
  Common.Near (Game.chance (tried law .real fun A => Smooth A ∧ Sign.Apart A) B) (Game.chance (tried law .set) B)
    (v.freshX 1 (Sign.own caps) caps.tries eCell) (v.freshE 1 (Sign.own caps) caps.tries eCell)
def Hop9 : Prop := Laws fun law => ∀ B v, Positive v → v.Bounds ora B →
  Common.Near (Game.chance (tried law .set) B) (Game.chance (tried law .ideal) B) (2 * v.freshX 1 (Sign.own caps) caps.tries Lock.mass)
    (2 * v.freshE 1 (Sign.own caps) caps.tries Lock.mass + Lock.advantages (Sign.setup caps engine) ((toLock law).run B))
def Hop10 : Prop := Laws fun law => ∀ B v, Positive v → v.Bounds ora B →
  Common.Near (Game.chance (tried law .ideal) B) (Game.chance (tried law .hidden) B)
    (v.hideX 1 (Sign.own caps) eSeed) (v.hideE 1 (Sign.own caps) eSeed)
def Hop13 : Prop := Laws fun law => ∀ B,
  Game.chance (tried law .hidden) B ≤ phi ^ caps.tries * Game.chance (tried law .early) B + eSmooth
def Hop14 : Prop := Turns fun law _ => ∀ B, Game.chance (tried law .early) B ≤
  proved.CG * Game.chance (tried law .sim) B ^ (1 - 1 / 450 : ℝ) + proved.est
def Hop15 : Prop := Turns fun law shift => ∀ B,
  Game.chance (tried law .sim) B ≤ proved.eγ + proved.Fρ * keyTestRate⁻¹ * (plain shift).chance B
def Ending : Prop := Turns fun _ shift => ∀ B (v : Gains), v.Bounds ora B → (plain shift).chance B ≤
  LastMessage.unseen * (√(World.rom.nma65 true ((toForger shift).run B) + v.freshE 1 (OneMore.own caps + 2) caps.tries eCell) +
    v.freshX 1 (OneMore.own caps + 2) caps.tries eCell) ^ 2 +
    (max 0 (v.search 1 (Sign.own caps) (1 / 2 ^ 512)) + (1 / 2 ^ 198 + 1 / 2 ^ 300))
end
structure Low : Prop where
  (hop12 : Hop12) (hop7 : Hop7) (hop8 : Hop8) (hop9 : Hop9) (hop10 : Hop10) (hop13 : Hop13) (hop14 : Hop14) (hop15 : Hop15)
  (ending : Ending)
structure Hops : Prop where
  (split : Split) (outer : Outer) (mus : Mus) (mirrors : Mirrors) (waits : Waits) (agrees : Agrees) (fresh : Fresh) (avoids : Avoids)
  (relayed : Relayed) (hop5 : Hop5) (sounds : Sounds) (known : Known) (rows : Rows) (turn : Turn moving Near.real) (low : Low)
end Graupel.Tamper.Strong
