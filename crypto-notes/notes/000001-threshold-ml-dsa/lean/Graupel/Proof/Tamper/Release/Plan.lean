import Graupel.Proof.Release.Plan
import Graupel.Proof.Tamper.Plan
import Graupel.Statement.Tamper.Release.Costs
open Graupel.Proof
/-! # Graupel after a tampered key generation: the games and the hops for the count at a true release -/
noncomputable section
namespace Graupel.Tamper.Release
open Classical Finset Function Common Common.Threshold
open Common (Game Layer Gains Sends)
open Common.Hop (once)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Two.Up.Held (Ask floods)
open Graupel.Proof.Actual (proved)
open Graupel.Release (recorded)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-! ## The games -/
/-- The game with fresh coins and the record, before the change is added. -/
def recording (strict : Bool) : Game (Given E) (Moves F T N) (Forgery types) := let Γ := Graupel.ideal F T N .opened C strict
  recorded (keeping F T N C Γ.ν (fun z => call (Sum.inr (Sum.inl z))) [] Γ.host Γ.last) []
    (fun x s r l => entries F T N Opens s.1 s.2.1 x r.1 ++ l) fun f s l => (Graupel.Release.ideal F T N C strict).last f (s.2, l)
def ideal (strict : Bool) : Game (Given E) (Named (Moves F T N) Change) (Forgery types) :=
  late (recording F T N C strict) Move.isOracle (refusal F T N) false
    fun d s => pure (decide (Short (d.moved s.1.1)), (s.1.1, d.config F T N C s.1.1 s.1.2.1, s.1.2.2), s.2)
def listing := passing (Graupel.Release.control (rosters E T N C) (links F T N C) caps) Wide.Call.isOra any ((none, []), [])
  id fun (d : Change) s => pure ((d.below s.1.1, s.1.2), s.2)
def shares := late (Graupel.Release.shares (rosters E T N C) (links F T N C) caps 0) Wide.Op.isOra any false
  fun (d : Change) s => pure (d.passes s.1, d.low s.1, d.store E T N C s.1 s.2.1, s.2.2)
def middle := late (Graupel.Release.middle (rosters E T N C) (links F T N C) caps 0) Wide.Op.isOra any false
  fun (d : Change) s => pure (d.passes s.1, d.low s.1, d.store E T N C s.1 s.2.1, s.2.2)
variable (E)
def guard := passing (Graupel.Release.guard (rosters E T N C)) Ask.isOra any (none, []) id fun (d : Change) s => pure (d.low s.1, s.2)
def holders := late (Graupel.Release.holders (rosters E T N C) caps 0 Graupel.Release.given) Ask.isOra any false
  fun (d : Change) s => pure (d.passes s.1, d.low s.1, d.store E T N C s.1 s.2)
def handed := game (Graupel.Release.handed (rosters E T N C) caps 0 Graupel.Release.given) Ask.isOra
  fun (d : Change) s => (d.passes s.1, d.low s.1, d.store E T N C s.1 s.2)
/-- The layer toHeld for a caller that is shown the keys. -/
def offsets := passing (Graupel.Release.passing (Reductions.toHeld (rosters E T N C) (Sign.Output × List Bytes)) (Up.Keys engine))
  Ask.isOra any (none, []) id fun (d : Change) s => pure ⟨d.below s.T, d.disks E T N C 0 s.d, s.y⟩
def held := game (Graupel.Release.held (rosters E T N C) caps 0 Graupel.Release.given) Up.Held.Call.isOra
  fun (d : Change) s => (d.passes s.1, d.low s.1, s.2)
def asks := late (Graupel.Release.asks (rosters E T N C) caps 0 Graupel.Release.given) Up.Held.Call.isOra any false
  fun (d : Change) s => pure (d.passes s.1, d.low s.1, s.2)
variable {E}
def sign := game (Graupel.Release.sign caps engine) Sign.Call.isOra fun d s => (true, (shifted d s.1.1, s.1.2), s.2)
def tableFree := game (Graupel.Release.core caps engine) Sign.Call.isOra
  fun (d : Near) s => (true, ((d.move s.1.1.1, s.1.1.2), s.1.2), s.2)
def tried (m : Sign.Mode) (ok : Mat → Prop := fun _ => True) := game (Graupel.Release.tried caps engine m ok) Sign.Call.isOra
  fun (d : Near) s => (true, (d.move s.1.1, s.1.2), s.2)
def plain := game (Graupel.Release.plain caps engine.toEngine fun A => Stock.key.map (Common.image A)) Sign.Call.isOra
  fun (d : Near) s => (true, ({ s.1.1 with r := fun k => s.1.1.r k + d.1 k }, s.1.2), s.2)

/-! ## The hops -/
def Outer : Prop := Always fun _ F T N C A => forge F T N C Opens A ≤ outer F T N C A + 1 / 2 ^ 257 + (ideal F T N C false).chance A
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
def Fresh : Prop := Fitting fun E _ T N C => ∀ B, (once Up.Draws.dist true).chance ((holders E T N C).run B) ≤ (handed E T N C).chance B
def Avoids : Prop := Fitting fun E _ T N C => ∀ B, (∀ i, Law.Calls resharing (B i) 0) → ∀ i, Law.Calls resharing ((guard E T N C).run B i) 0
def Relayed : Prop := Fitting fun E _ T N C => ∀ B, (∀ i, Law.Calls resharing (B i) 0) →
  (handed E T N C).chance B ≤ (held E T N C).chance ((offsets E T N C).run B)
def Hop5 : Prop := Fitting fun E _ T N C => ∀ e, 0 ≤ e → Rare E T N C e → ∀ B,
  (held E T N C).chance B ≤ (floods (Sign.Top.dist engine.toEngine) N 0 SumRequest.real).chance ((asks E T N C).run B) + e
def Known : Prop := Fitting fun E _ T N C => ∀ B,
  (floods (Sign.Top.dist engine.toEngine) N 0 (SumRequest.ideal (2 ^ caps.bits))).chance
      ((asks E T N C).run ((offsets E T N C).run ((guard E T N C).run B))) ≤
    sign.chance ((toSign E T N C).run ((toHeld E T N C).run B))
section
open Graupel.Proof.Sign (Positive eTau eName eCell eSeed eSmooth eApart phi gap Smooth)
def Rows : Prop := ∀ B, sign.chance B ≤ splitFactor * (tableFree.chance (toCore.run B) +
  (advantage openingLwe (toOpening.run B ()) + advantage circular (toCircular.run B ()) + proved.eK))
def Hop12 : Prop := ∀ B v, Positive v → v.Bounds ora B → Common.Near (tableFree.chance B) ((tried .real).chance (toInner.run B))
  (2 * v.freshX 1 (Sign.own caps) caps.blocks eTau + v.freshX 1 (Sign.own caps) caps.blocks eName)
  (2 * v.freshE 1 (Sign.own caps) caps.blocks eTau + v.freshE 1 (Sign.own caps) caps.blocks eName +
    gap (Sign.blocks engine.toEngine) (toBlocks.run B ()))
def Hop7 : Prop := ∀ B, (tried .real).chance B ≤ (tried .real fun A => Smooth A ∧ Sign.Apart A).chance B + (eSmooth + eApart)
def Hop8 : Prop := ∀ B (v : Gains), v.Bounds ora B → Common.Near ((tried .real fun A => Smooth A ∧ Sign.Apart A).chance B)
  ((tried .set).chance B) (v.freshX 1 (Sign.own caps) caps.tries eCell) (v.freshE 1 (Sign.own caps) caps.tries eCell)
def Hop9 : Prop := ∀ B v, Positive v → v.Bounds ora B → Common.Near ((tried .set).chance B) ((tried .ideal).chance B)
  (2 * v.freshX 1 (Sign.own caps) caps.tries Lock.mass)
  (2 * v.freshE 1 (Sign.own caps) caps.tries Lock.mass + Lock.advantages (Sign.setup caps engine) (toLock.run B))
def Hop10 : Prop := ∀ B v, Positive v → v.Bounds ora B → Common.Near ((tried .ideal).chance B) ((tried .hidden).chance B)
  (v.hideX 1 (Sign.own caps) eSeed) (v.hideE 1 (Sign.own caps) eSeed)
def Hop13 : Prop := ∀ B, (tried .hidden).chance B ≤ phi ^ caps.tries * (tried .early).chance B + eSmooth
def Hop14 : Prop := ∀ B, (tried .early).chance B ≤ proved.CG * (tried .sim).chance B ^ (1 - 1 / 450 : ℝ) + proved.est
def Hop15 : Prop := ∀ B, (tried .sim).chance B ≤ proved.eγ + proved.Fρ * keyTestRate⁻¹ * plain.chance B
def Ending : Prop := ∀ B (v : Gains), Positive v → v.Bounds ora B → (∀ i, Leaves Key.Hinted (B i)) → plain.chance B ≤
  LastMessage.unseen * (√(World.rom.nma65 true (toForger.run B) + v.freshE 1 (Sign.own caps) caps.tries eCell) +
    v.freshX 1 (Sign.own caps) caps.tries eCell) ^ 2 + (max 0 (v.search 1 (Sign.own caps) (1 / 2 ^ 512)) + 1 / 2 ^ 198)
end
structure Hops : Prop where
  (outer : Outer) (mus : Mus) (mirrors : Mirrors) (waits : Waits) (agrees : Agrees) (fresh : Fresh) (avoids : Avoids)
  (relayed : Relayed) (hop5 : Hop5) (known : Known) (rows : Rows) (hop12 : Hop12) (hop7 : Hop7) (hop8 : Hop8)
  (hop9 : Hop9) (hop10 : Hop10) (hop13 : Hop13) (hop14 : Hop14) (hop15 : Hop15) (ending : Ending)
end Graupel.Tamper.Release
