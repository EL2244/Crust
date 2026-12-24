import Graupel.Proof.Top.KeyEnd
import Graupel.Proof.Top.NumRanged
import Graupel.Proof.Top.RowHop
import Graupel.Proof.TwoUpHeldPlan
import Graupel.Statement.Tamper.Claim
open Graupel.Proof
/-! # Graupel after a tampered key generation: the games and the hops

Each game is a game of the proof on signing that also takes the change. The games down to the noisy sums test the errors
at the change, and they are lost if the test fails. -/
noncomputable section
namespace Graupel.Tamper
open Classical Finset Function Common Common.Threshold
open Common (Game Layer Gains Sends)
open Common.Hop (once)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Up.Held (forging)
open Graupel.Proof.Two.Up.Held (Ask floods)
open Graupel.Proof.Actual (proved)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-! ## The change in the terms of the games below -/
def above (κ : Up.Keys engine) : Keys := ⟨.above κ.table, κ.k.s, κ.k.γ, κ.k.D, κ.x, κ.x'⟩
def Change.low (d : Change) (κ : Up.Keys engine) : Up.Keys engine :=
  ⟨d.below κ.table, d.gamma.move κ.k, (κ.x.1, κ.x.2 + d.seed), κ.x'⟩
def Change.passes (d : Change) (κ : Up.Keys engine) : Bool := decide (Short (d.moved (above κ)))
variable (E) in
/-- The records of the parties' shares after the change. -/
def Change.records (d : Change) (κ : Up.Keys engine) : Up.Held.Disks (setup E T N C) → Up.Held.Disks (setup E T N C) :=
  d.disks E T N C (ringElement κ.x')
variable (E) in
def Change.store (d : Change) (κ : Up.Keys engine) (s : Wide.Store (setup E T N C)) : Wide.Store (setup E T N C) :=
  (s.1, d.records E T N C κ s.2)
/-- The last step reads the caller's output alone. -/
abbrev given {E : Two.Sign.Engine} {S : Two.Up.Setup E} : Up.Held.Look S Sign.Output Sign.Output := fun a _ _ => a

/-! ## The games -/
/-- A game that takes a change, with a move that makes no call. -/
abbrev game {I Q α D : Type} {R : Q → Type} [∀ x, Nonempty (R x)] (Γ : Game I R α) (o : Q → Bool) (move : D → Γ.σ → Bool × Γ.σ) :
    Game I (Named R D) α := late Γ o any false fun d s => pure (move d s)
def ideal (moment : Moment) (strict : Bool) : Game (Given E) (Named (Moves F T N) Change) (Forgery types) :=
  let Γ := Graupel.ideal F T N moment C strict
  playing F T N C Γ.ν (fun z => call (Sum.inr (Sum.inl z))) [] false Γ.host Γ.last
def shares := late (Wide.shares (rosters E T N C) (links F T N C) caps 0 given forging) Wide.Op.isOra any false
  fun (d : Change) s => pure (d.passes s.1, d.low s.1, d.store E T N C s.1 s.2.1, s.2.2)
def middle := late (Wide.middle (rosters E T N C) (links F T N C) caps 0 given forging) Wide.Op.isOra any false
  fun (d : Change) s => pure (d.passes s.1, d.low s.1, d.store E T N C s.1 s.2.1, s.2.2)
variable (E)
def holders := late (Wide.holders (rosters E T N C) caps 0 given forging) Ask.isOra any false
  fun (d : Change) s => pure (d.passes s.1, d.low s.1, d.store E T N C s.1 s.2)
def handed := game (Up.Held.handedWith (rosters E T N C) caps 0 given forging) Ask.isOra
  fun (d : Change) s => (d.passes s.1, d.low s.1, d.store E T N C s.1 s.2)
def held := game (Up.Held.held (rosters E T N C) caps 0 forging) Up.Held.Call.isOra fun (d : Change) s => (d.passes s.1, d.low s.1, s.2)
def asks := late (Up.Held.asks (rosters E T N C) caps 0 forging) Up.Held.Call.isOra any false
  fun (d : Change) s => pure (d.passes s.1, d.low s.1, s.2)
variable {E}
def sign := game (Two.Sign.sign caps engine) Sign.Call.isOra fun d s => (true, shifted d s.1, s.2)
def tableFree := game (Two.Sign.core caps engine) Sign.Call.isOra fun (d : Near) s => (true, (d.move s.1.1, s.1.2), s.2)
def tried (m : Sign.Mode) (ok : Mat → Prop := fun _ => True) := game (Two.Sign.tried caps engine m ok) Sign.Call.isOra
  fun (d : Near) s => (true, d.move s.1, s.2)
def plain := game (Sign.plain caps engine.toEngine fun A => Stock.key.map (Common.image A)) Sign.Call.isOra
  fun (d : Near) s => (true, { s.1 with r := fun k => s.1.r k + d.1 k }, s.2)

/-! ## The hops down to the game on single attempts -/
def Always (p : ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (_ : Finset Party), Adversary F T N → Prop) : Prop :=
  ∀ E F T N C A, T ≤ N → N ≤ 128 → #C < T → p E F T N C A
def Outer (moment : Moment) : Prop := Always fun _ F T N C A =>
  forge F T N C moment A ≤ outer F T N C A moment + 1 / 2 ^ 257 + (ideal F T N C moment false).chance A
def Mus (moment : Moment) : Prop := Always fun _ F T N C A => ∀ (v : Gains) (M : ℕ), v.Bounds (isOracle F T N) A →
  Sends (isOracle F T N) A M →
  (ideal F T N C moment false).chance A ≤ (ideal F T N C moment true).chance A + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512)
def Mirrors : Prop := Always fun _ F T N C A => (ideal F T N C .opened true).chance A ≤
  (Commit.real (Up.seals caps engine.toEngine)).chance ((shares F T N C).run ((control F T N C).run ((toWide F T N C).run A)))

/-! ## The hops down to the ideal signer -/
/-- One statement for all evaluators, primitives and committees that fit. -/
def Fitting (p : ∀ (E : Evaluator) (_ : Primitives E) (_ _ : ℕ) (_ : Finset Party), Prop) : Prop :=
  ∀ E F T N C, (rosters E T N C).Fits → p E F T N C
def Waits : Prop := Fitting fun _ F T N C => ∀ B,
  (Commit.last (Up.seals caps engine.toEngine)).chance ((shares F T N C).run ((control F T N C).run B)) ≤
    (Up.Pad.real (Wide.pads (rosters _ T N C) (links F T N C))).chance ((middle F T N C).run ((control F T N C).run B))
def Agrees : Prop := Fitting fun E F T N C => ∀ B,
  (Up.Pad.ideal (Wide.pads (rosters _ T N C) (links F T N C))).chance ((middle F T N C).run ((control F T N C).run B)) ≤
    (once Up.Draws.dist false).chance ((holders E T N C).run ((toHanded F T N C).run ((control F T N C).run B)))
def Fresh : Prop := Fitting fun E _ T N C => ∀ B, (once Up.Draws.dist true).chance ((holders E T N C).run B) ≤ (handed E T N C).chance B
/-- Marks the steps of resharing and the lists. -/
def resharing {E : Two.Sign.Engine} {S : Two.Up.Setup E} : Ask S ⊕ Change → Bool | .inl (.hand _) | .inl (.list ..) => true | _ => false
def Avoids : Prop := Always fun _ F T N C A => ∀ i,
  Law.Calls resharing ((toHanded F T N C).run ((control F T N C).run ((toWide F T N C).run A)) i) 0
def Relayed : Prop := Fitting fun E _ T N C => ∀ B, (∀ i, Law.Calls resharing (B i) 0) →
  (handed E T N C).chance B ≤ (held E T N C).chance ((toHeld E T N C).run B)
variable (E) in
/-- The keys for which some change passes the test and misses the bounds on phases have chance at most e. -/
def Rare (e : ℝ) : Prop := chance (Two.Actual.keys engine) (fun κ => ∃ d : Change, d.passes κ ∧ ¬ (rosters E T N C).Exact (d.low κ)) ≤ .ofReal e
def Ranged : Prop := ∀ (E : Evaluator) T N C ε, 0 ≤ ε → Correct E ε → Rare E T N C (ε + 2 ^ (-194 : ℝ))
def Hop5 : Prop := Fitting fun E _ T N C => ∀ e, 0 ≤ e → Rare E T N C e → ∀ B,
  (held E T N C).chance B ≤ (floods (Sign.Top.dist engine.toEngine) N 0 SumRequest.real).chance ((asks E T N C).run B) + e
def Known : Prop := Fitting fun E _ T N C => ∀ B,
  (floods (Sign.Top.dist engine.toEngine) N 0 (SumRequest.ideal (2 ^ caps.bits))).chance ((asks E T N C).run B) ≤
    sign.chance ((toSign E T N C).run B)

/-! ## The hops below the ideal signer -/
section
open Graupel.Proof.Sign (Positive eTau eName eCell eSeed eSmooth eApart phi gap Smooth)
/-- Marks the calls of oracles in the games with one signer. -/
abbrev ora {Z β D : Type} : Sign.Call Z β ⊕ D → Bool := onBelow Sign.Call.isOra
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
def Hop10 : Prop := ∀ B v, Positive v → v.Bounds ora B →
  Common.Near ((tried .ideal).chance B) ((tried .hidden).chance B) (v.hideX 1 (Sign.own caps) eSeed) (v.hideE 1 (Sign.own caps) eSeed)
def Hop13 : Prop := ∀ B, (tried .hidden).chance B ≤ phi ^ caps.tries * (tried .early).chance B + eSmooth
def Hop14 : Prop := ∀ B, (tried .early).chance B ≤ proved.CG * (tried .sim).chance B ^ (1 - 1 / 450 : ℝ) + proved.est
def Hop15 : Prop := ∀ B, (tried .sim).chance B ≤ proved.eγ + proved.Fρ * keyTestRate⁻¹ * plain.chance B
def Ending : Prop := ∀ B (v : Gains), v.Bounds ora B → (∀ i, Leaves Key.Hinted (B i)) →
  plain.chance B ≤ World.rom.nma65 true (toForger.run B) + max 0 (v.search 1 (Sign.own caps) (1 / 2 ^ 512))
end

/-- All hops of the plan. -/
structure Hops : Prop where
  (outer : Outer .opened) (mus : Mus .opened) (mirrors : Mirrors) (waits : Waits) (agrees : Agrees) (fresh : Fresh) (avoids : Avoids)
  (relayed : Relayed) (ranged : Ranged) (hop5 : Hop5) (known : Known) (rows : Rows) (hop12 : Hop12) (hop7 : Hop7) (hop8 : Hop8)
  (hop9 : Hop9) (hop10 : Hop10) (hop13 : Hop13) (hop14 : Hop14) (hop15 : Hop15) (ending : Ending)
end Graupel.Tamper
