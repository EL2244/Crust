import Graupel.Proof.IdealKeygen.Plan
import Graupel.Turns.Keys.Statement.Tokens.Claim
import Graupel.Turns.Whole.Proof.Pass.Plan
open Graupel.Proof
/-! # After key generation, Graupel with tokens: the games and the hops

Each game is a game of the proof at a pass that also takes the choice and the change. The games down to the ideal signer
draw new keys at the choice, and those down to the noisy sums test the errors at the change. -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens
open Classical Finset Function Common Common.Threshold
open Common (Game Layer Gains Sends)
open Common.Hop (once)
open Graupel.Proof.Two Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Two.Up.Tokens.Held (Ask Fits floods)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Sign.Tokens (flag eMask eToken)
open Graupel.Tamper (Change Named Near Short any late above ora shifted)
open Graupel.Tamper.Release (Opens)
open Graupel.IdealKeygen (halves bare blank below)
open Graupel.Release (Freed given)
variable {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party)

/-! ## The draw in the terms of the games below -/
def low (c : o.Choice) (κ : Up.Keys engine) : PMF (Up.Keys engine) := (o.draw c (above κ)).map fun κ' =>
  ⟨κ'.table.below, { κ.k with γ := κ'.Γ }, κ'.sk, κ.x'⟩
/-- A layer that holds the keys beside a state: it shows shown of its view, draws new keys at the choice and replies with reply
of them. At the change it tests the errors, and moves the keys and the state. -/
abbrev drawing {I Q α I' Q' ρ σ Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} [∀ x, Nonempty (R x)] {ν f h l} (mark : Q → Bool)
    (shown : I → I) (reply : Up.Keys engine → ρ) (move : Change → Up.Keys engine → σ → σ) :=
  IdealKeygen.twice (⟨Up.Keys engine × σ, Z, V, ν, f, h, l⟩ : Layer I R α I' R' Bool) mark any false (fun d s => (d.passes s.1, d.low s.1, move d s.1 s.2))
    (fun i => (fun y => (shown y.1, (), y.2)) <$> f i) (fun (c : o.Choice) _ s => low o c s.1) fun κ s => (reply κ, κ, s.2)
variable (E) in
/-- The records of the parties' shares after the change. -/
def store (d : Change) (κ : Up.Keys engine) (s : Tokens.Store (setup E Z C)) : Tokens.Store (setup E Z C) :=
  (s.1, d.records E (Z.f + 1) Z.N C κ s.2)

/-! ## The games -/
def ideal (strict : Bool) : Game (Whole.Given E) (Reply o (Whole.Moves F Z) Shift) (Forgery Crew.types) :=
  let Γ := Whole.ideal F Z C strict
  (dealt F Z C).playing o C Γ.ν (fun z => call (Sum.inr (Sum.inl z))) [] Γ.host (noting F Z Opens)
    (fun f l g => (Whole.Pass.ideal F Z C strict).last f (g, l)) false
def listing := both o (Whole.Pass.control (rosters E Z C) (links F Z C) caps) Tokens.Call.isOra ((none, []), []) id
  (fun (d : Change) s => ((d.below s.1.1, s.1.2), s.2)) fun b s => ((below b s.1.1, s.1.2), s.2)
def shares := let L := Whole.Pass.shares (rosters E Z C) (links F Z C) caps 0
  drawing o (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Tokens.Op.isOra (Prod.map blank id) halves
    fun d κ s => (store E Z C d κ s.1, s.2)
def middle := let L := Whole.Pass.middle (rosters E Z C) (links F Z C) caps 0
  drawing o (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Tokens.Op.isOra (Prod.map blank id) halves
    fun d κ s => (store E Z C d κ s.1, s.2)
variable (E)
def guard := IdealKeygen.relayed (D := o.Choice) (Tamper.passing (Whole.Pass.guard (rosters E Z C)) Ask.isOra any (none, []) id
  fun (d : Change) s => pure (d.low s.1, s.2)) (onBelow Ask.isOra) any (Prod.map bare id) halves fun κ s => (s.1, κ, s.2.2)
def holders := let L := Whole.Pass.holders (rosters E Z C) caps 0 given
  drawing o (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Ask.isOra id id fun d κ s => store E Z C d κ s
def handed := let L := Whole.Pass.handed (rosters E Z C) caps 0 given
  drawing o (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Ask.isOra id id fun d κ s => store E Z C d κ s
/-- The layer toHeld for a caller that is shown the keys. -/
def offsets := IdealKeygen.relayed (D := o.Choice) (Tamper.passing (Graupel.Release.passing
    (Up.Tokens.Held.toHeld (rosters E Z C) (Sign.Output × List Bytes)) (Up.Keys engine)) Ask.isOra any (none, []) id
    fun (d : Change) s => pure ⟨d.below s.T, d.disks E (Z.f + 1) Z.N C 0 s.d, s.y⟩) (onBelow Ask.isOra) any id id
  fun (κ : Up.Keys engine) s => (s.1, ⟨below (halves κ) s.2.T, s.2.d, s.2.y⟩)
def held := let L := Whole.Pass.held (rosters E Z C) caps 0 given
  drawing o (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Up.Tokens.Held.Call.isOra id id fun _ _ s => s
def asks := let L := Whole.Pass.asks (rosters E Z C) caps 0 given
  drawing o (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Up.Tokens.Held.Call.isOra id id fun _ _ s => s
variable {E}
def tokens := IdealKeygen.twice (I₀ := Unit) (Whole.Pass.tokens caps engine) Sign.Tokens.Call.isOra any false
  (fun d s => (true, (shifted d s.1.1, s.1.2), s.2))
  (fun _ => (fun κ => (bare κ.table.toPublic, κ, ((κ.k, seedOf κ.x), (.start, ()), fun _ => none), Freed.start)) <$>
    (Up.start engine).via fun z => call (Sum.inr z))
  (fun (c : o.Choice) κ _ => low o c κ) fun κ s => (halves κ, ((κ.k, seedOf κ.x), s.1.2), s.2)
def sign := IdealKeygen.twice (I₀ := Unit) (Whole.Pass.sign caps engine) Sign.Call.isOra any false
  (fun d s => (true, (shifted d s.1.1, s.1.2), s.2))
  (fun _ => (fun κ => (bare κ.table.toPublic, κ, ((κ.k, seedOf κ.x), .start, ()), Freed.start)) <$> (Up.start engine).via fun z => call (Sum.inr z))
  (fun (c : o.Choice) κ _ => low o c κ) fun κ s => (halves κ, ((κ.k, seedOf κ.x), s.1.2), s.2)
def tableFree := late (Whole.Pass.core caps engine) Sign.Call.isOra any false
  fun (d : Moved o) s => (fun k => (true, ((k, s.1.1.2), s.1.2), s.2)) <$> sample (move o d s.1.1.1)
def tried (m : Sign.Mode) (ok : Mat → Prop := fun _ => True) := late (Whole.Pass.tried caps engine m ok) Sign.Call.isOra any false
  fun (d : Moved o) s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (move o d s.1.1)
/-- The same games, in which the flag is no win. -/
def unflagged (m : Sign.Mode) := late (Graupel.Release.tried caps engine m) Sign.Call.isOra any false
  fun (d : Moved o) s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (move o d s.1.1)
/-- The caller on fresh blocks, which returns r if the flag is up. -/
def fresh (r : Sign.Output) (B : Sign.Public engine.toEngine → Prog _ (Reply o (Sign.Tokens.Call.Reply engine.toEngine) (GeneratorSeed × Near))
    Sign.Output) := (toInner o).run ((toCore o).run ((toTokens o r).run B))
/-- The adversary against the signer with tokens. -/
def central (A : Forger F Z o) :=
  (toSign E Z o C).run ((toHeld E Z o C).run ((toHanded F Z o C).run ((control F Z o C).run ((toWide F Z o C).run A))))

/-! ## The hops down to the signer with tokens -/
def Always (p : ∀ (E : Evaluator) (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (_ : Finset Party), Forger F Z o → Prop) : Prop :=
  ∀ E F Z o C A, Z.Fit → #C ≤ Z.f → p E F Z o C A
def Fitting (p : ∀ (E : Evaluator) (_ : Whole.Primitives E) (_ : Whole.Sizes) (_ : Origin) (_ : Finset Party), Prop) : Prop :=
  ∀ E F Z o C, Fits (rosters E Z C) → p E F Z o C
def Split : Prop := Always fun _ F Z o C A =>
  forge F Z o C Opens A ≤ chance F Z o C Opens (barred F Z) A + chance F Z o C Opens (Whole.Pass.clean F Z) A
def Outer : Prop := Always fun _ F Z o C A =>
  chance F Z o C Opens (Whole.Pass.clean F Z) A ≤ outer F Z o C A + 1 / 2 ^ 257 + (ideal F Z o C false).chance A
def Mus : Prop := Always fun _ F Z o C A => ∀ (v : Gains) (M : ℕ), v.Bounds (isOracle o) A → Sends (isOracle o) A M →
  (ideal F Z o C false).chance A ≤ (ideal F Z o C true).chance A + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512)
def Mirrors : Prop := Always fun _ F Z o C A => (ideal F Z o C true).chance A ≤
  (Commit.real (Up.seals caps engine.toEngine)).chance ((shares F Z o C).run ((listing F Z o C).run ((toWide F Z o C).run A)))
def Waits : Prop := Fitting fun _ F Z o C => ∀ B,
  (Commit.last (Up.seals caps engine.toEngine)).chance ((shares F Z o C).run ((listing F Z o C).run B)) ≤
    (Up.Pad.real (Tokens.pads (rosters _ Z C) (links F Z C))).chance ((middle F Z o C).run ((listing F Z o C).run B))
def Agrees : Prop := Fitting fun E F Z o C => ∀ B,
  (Up.Pad.ideal (Tokens.pads (rosters _ Z C) (links F Z C))).chance ((middle F Z o C).run ((listing F Z o C).run B)) ≤
    (once Up.Tokens.Draws.dist false).chance ((holders E Z o C).run ((guard E Z o C).run ((toHanded F Z o C).run ((control F Z o C).run B))))
def Fresh : Prop := Fitting fun E _ Z o C => ∀ B,
  (once Up.Tokens.Draws.dist true).chance ((holders E Z o C).run B) ≤ Game.chance (handed E Z o C) B
/-- Marks the steps of resharing and the lists. -/
def resharing {E : Two.Sign.Engine} {S : Two.Up.Setup E} {D₀ : Type} : (Ask S ⊕ Change) ⊕ D₀ → Bool
  | .inl (.inl (.hand _)) | .inl (.inl (.list ..)) => true | _ => false
def Avoids : Prop := Always fun E F Z o C A => ∀ i, Law.Calls resharing
  ((guard E Z o C).run ((toHanded F Z o C).run ((control F Z o C).run ((toWide F Z o C).run A))) i) 0
def Relayed : Prop := Fitting fun E _ Z o C => ∀ B, (∀ i, Law.Calls resharing (B i) 0) →
  Game.chance (handed E Z o C) B ≤ Game.chance (held E Z o C) ((offsets E Z o C).run B)
variable (E) in
/-- The keys for which some draw and change pass the test and miss the bounds on phases have chance at most e. -/
def Rare (e : ℝ) : Prop := Graupel.chance (Two.Actual.keys engine) (fun κ => ∃ c : o.Choice, ∃ κ' ∈ (low o c κ).support, ∃ d : Change,
  d.passes κ' ∧ ¬ (rosters E Z C).Exact (d.low κ')) ≤ .ofReal e
def Ranged : Prop := ∀ (E : Evaluator) Z (o : Origin) C ε, 0 ≤ ε → o.Correct E ε → Rare E Z o C (ε + 2 ^ (-194 : ℝ))
def Hop5 : Prop := Fitting fun E _ Z o C => ∀ e, 0 ≤ e → Rare E Z o C e → ∀ B, Game.chance (held E Z o C) B ≤
  (floods (Sign.Top.dist engine.toEngine) Z.N 0 SumRequest.real).chance ((asks E Z o C).run B) + e
def Known : Prop := Fitting fun E _ Z o C => ∀ B,
  (floods (Sign.Top.dist engine.toEngine) Z.N 0 (SumRequest.ideal (2 ^ caps.bits))).chance
      ((asks E Z o C).run ((offsets E Z o C).run ((guard E Z o C).run B))) ≤
    Game.chance (tokens o) ((toSign E Z o C).run ((toHeld E Z o C).run B))

/-! ## The hops at the ideal signer -/
section
open Graupel.Proof.Sign (Positive eTau eName eCell eSeed eSmooth eApart phi gap Smooth)
def Masked : Prop := ∀ o B, Game.chance (tokens o) B ≤ Game.chance (tokens o) ((ownMasks o).run B)
def Carried : Prop := ∀ o B, Game.chance (tokens o) B ≤ Game.chance (sign o) ((toTokens o flag).run B) + eMask
def Rows (o : Origin) : Prop := ∀ B, Game.chance (sign o) B ≤ splitFactor * (Game.chance (tableFree o) ((toCore o).run B) +
  (advantage (openingLwe o) ((toOpening o).run B ()) + advantage (circular o) ((toCircular o).run B ()) + proved.eK))
def Hop12 : Prop := ∀ o B v, Positive v → v.Bounds ora B →
  Common.Near (Game.chance (tableFree o) B) (Game.chance (tried o .real) ((toInner o).run B))
  (2 * v.freshX 1 (Sign.own caps) caps.blocks eTau + v.freshX 1 (Sign.own caps) caps.blocks eName)
  (2 * v.freshE 1 (Sign.own caps) caps.blocks eTau + v.freshE 1 (Sign.own caps) caps.blocks eName +
    gap (Sign.blocks engine.toEngine) ((toBlocks o).run B ()))
def Hop7 : Prop := ∀ o B,
  Game.chance (tried o .real) B ≤ Game.chance (tried o .real fun A => Smooth A ∧ Sign.Apart A) B + (eSmooth + eApart)
def Hop8 : Prop := ∀ o B (v : Gains), v.Bounds ora B → Common.Near (Game.chance (tried o .real fun A => Smooth A ∧ Sign.Apart A) B)
  (Game.chance (tried o .set) B) (v.freshX 1 (Sign.own caps) caps.tries eCell) (v.freshE 1 (Sign.own caps) caps.tries eCell)
def Hop9 : Prop := ∀ o B v, Positive v → v.Bounds ora B → Common.Near (Game.chance (tried o .set) B) (Game.chance (tried o .ideal) B)
  (2 * v.freshX 1 (Sign.own caps) caps.tries Lock.mass)
  (2 * v.freshE 1 (Sign.own caps) caps.tries Lock.mass + Lock.advantages (Sign.setup caps engine) ((toLock o).run B))
def Raised : Prop := ∀ o B,
  Game.chance (tried o .ideal) (fresh o flag B) ≤ Game.chance (unflagged o .ideal) (fresh o none B) + caps.tries * eToken
def Hidden : Prop := ∀ o B, let B' := fresh o none ((ownMasks o).run B)
  Game.chance (unflagged o .ideal) B' ≤ Game.chance (unflagged o .hidden) B' + (caps.tries + caps.tries) * eSeed
/-- The rejection test, the simulator and the key-only forger, as after the two earlier games. -/
def Ending : Prop := ∀ o B (v : Gains), Positive v → v.Bounds ora B → (∀ i, Leaves Key.Hinted (B i)) →
  let y := 2 ^ (1.21 : ℝ) * World.rom.nma65 true ((toForger o).run B) + (3 * v.freshE 1 (Sign.own caps) caps.tries eCell +
    2 ^ 14 * v.freshX 1 (Sign.own caps) caps.tries eCell ^ 2 + (max 0 (v.search 1 (Sign.own caps) (1 / 2 ^ 512)) + 1 / 2 ^ 198))
  0 ≤ proved.eγ + proved.Fρ * keyTestRate⁻¹ * y ∧ Game.chance (unflagged o .hidden) B ≤
    phi ^ caps.tries * (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + proved.est) + eSmooth
end
structure Hops : Prop where
  (split : Split) (outer : Outer) (mus : Mus) (mirrors : Mirrors) (waits : Waits) (agrees : Agrees) (fresh : Fresh)
  (avoids : Avoids) (relayed : Relayed) (ranged : Ranged) (hop5 : Hop5) (known : Known) (masked : Masked) (carried : Carried)
  (rows : ∀ o, Rows o) (hop12 : Hop12) (hop7 : Hop7) (hop8 : Hop8) (hop9 : Hop9) (raised : Raised) (hidden : Hidden) (ending : Ending)
end Graupel.Turns.Keys.WithTokens
