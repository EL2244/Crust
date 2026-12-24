import Graupel.Proof.Strong.Release.Plan
import Graupel.Turns.Keys.Proof.Tokens.Plan
import Graupel.Turns.Keys.Strong.Statement.Lists
open Graupel.Proof
/-! # After key generation, the strong forms: the games with one ideal signer, and their hops

Each game is one of the proof for the strong forms at a true release, with the stages, and it also counts the outputs that
up names as wins. -/
noncomputable section
namespace Graupel.Turns.Keys.Strong
open Classical Finset Function Common Common.Threshold
open Common (Game Layer Gains Sends)
open Graupel.Proof.Two
open Graupel.Proof.Actual (proved)
open Graupel.Tamper (Named Near any late ora shifted)
open Graupel.IdealKeygen (halves bare)
open Graupel.Release (relast)
open Graupel.Release.Marks (Points)
open WithTokens (Moved move low toCore toInner)
variable (o : Origin) (up : Sign.Output → Prop)

/-- The game Γ on oracles alone, in which the outputs that up names are wins. -/
def raised {I Q : Type} {R : Q → Type} (Γ : Game I R Sign.Output) : Game I R Sign.Output :=
  relast Γ fun y s => if up y then pure true else Γ.last y s
def sign := IdealKeygen.twice (I₀ := Unit) (raised up (Graupel.Release.Marks.sign caps engine)) Sign.Call.isOra any false
  (fun d s => (true, (shifted d s.1.1, s.1.2), s.2))
  (fun _ => (fun κ => (bare κ.table.toPublic, κ, ((κ.k, seedOf κ.x), .start, ()), Points.start)) <$> (Up.start engine).via fun z => call (Sum.inr z))
  (fun (c : o.Choice) κ _ => low o c κ) fun κ s => (halves κ, ((κ.k, seedOf κ.x), s.1.2), s.2)
def tableFree := late (raised up (Graupel.Release.Marks.core caps engine)) Sign.Call.isOra any false
  fun (d : Moved o) s => (fun k => (true, ((k, s.1.1.2), s.1.2), s.2)) <$> sample (move o d s.1.1.1)
/-- The games on fresh blocks. A game is lost unless the matrix meets ok. -/
def tried (m : Sign.Mode) (ok : Mat → Prop := fun _ => True) :=
  let Γ := raised up (Graupel.Release.Marks.tried caps engine m)
  late (relast Γ fun y s => (· && decide (ok s.1.1.pk.A)) <$> Γ.last y s) Sign.Call.isOra any false
    fun (d : Moved o) s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (move o d s.1.1)
def plain := late (Graupel.Release.Marks.plain caps engine.toEngine fun A => Stock.key.map (Common.image A)) Sign.Call.isOra any false
  fun (d : Moved o) s => pure (true, ({ s.1.1 with r := fun k => s.1.1.r k + slide o d k }, s.1.2), s.2)

/-! ## The hops -/
open Graupel.Proof.Sign (Positive eTau eName eCell eSeed eSmooth eApart phi gap Smooth)
def Rows (o : Origin) : Prop := ∀ up B, Game.chance (sign o up) B ≤ splitFactor * (Game.chance (tableFree o up) ((toCore o).run B) +
  (advantage (WithTokens.openingLwe o) ((toOpening up o).run B ()) + advantage (WithTokens.circular o) ((toCircular up o).run B ()) +
    proved.eK))
def Hop12 : Prop := ∀ o up B v, Positive v → v.Bounds ora B →
  Common.Near (Game.chance (tableFree o up) B) (Game.chance (tried o up .real) ((toInner o).run B))
  (2 * v.freshX 1 (Sign.own caps) caps.blocks eTau + v.freshX 1 (Sign.own caps) caps.blocks eName)
  (2 * v.freshE 1 (Sign.own caps) caps.blocks eTau + v.freshE 1 (Sign.own caps) caps.blocks eName +
    gap (Sign.blocks engine.toEngine) ((toBlocks o up).run B ()))
def Hop7 : Prop := ∀ o up B,
  Game.chance (tried o up .real) B ≤ Game.chance (tried o up .real fun A => Smooth A ∧ Sign.Apart A) B + (eSmooth + eApart)
def Hop8 : Prop := ∀ o up B (v : Gains), v.Bounds ora B →
  Common.Near (Game.chance (tried o up .real fun A => Smooth A ∧ Sign.Apart A) B) (Game.chance (tried o up .set) B)
  (v.freshX 1 (Sign.own caps) caps.tries eCell) (v.freshE 1 (Sign.own caps) caps.tries eCell)
def Hop9 : Prop := ∀ o up B v, Positive v → v.Bounds ora B →
  Common.Near (Game.chance (tried o up .set) B) (Game.chance (tried o up .ideal) B) (2 * v.freshX 1 (Sign.own caps) caps.tries Lock.mass)
  (2 * v.freshE 1 (Sign.own caps) caps.tries Lock.mass + Lock.advantages (Sign.setup caps engine) ((toLock o up).run B))
/-- The games in which no output is a win by itself. -/
abbrev bare' (m : Sign.Mode) := tried o (fun _ => False) m
def Hop13 : Prop := ∀ o B, Game.chance (bare' o .hidden) B ≤ phi ^ caps.tries * Game.chance (bare' o .early) B + eSmooth
def Hop14 : Prop := ∀ o B, Game.chance (bare' o .early) B ≤ proved.CG * Game.chance (bare' o .sim) B ^ (1 - 1 / 450 : ℝ) + proved.est
def Hop15 : Prop := ∀ o B, Game.chance (bare' o .sim) B ≤ proved.eγ + proved.Fρ * keyTestRate⁻¹ * Game.chance (plain o) B
/-- A valid signature at a point that no released attempt picked gives a key-only forgery. -/
def Ending : Prop := ∀ o B (v : Gains), Positive v → v.Bounds ora B → Game.chance (plain o) B ≤
  LastMessage.unseen * (√(World.rom.nma65 true ((toForger o).run B) + v.freshE 1 (OneMore.own caps + 2) caps.tries eCell) +
    v.freshX 1 (OneMore.own caps + 2) caps.tries eCell) ^ 2 +
    (max 0 (v.search 1 (Sign.own caps) (1 / 2 ^ 512)) + (1 / 2 ^ 198 + 1 / 2 ^ 300))
structure LowHops : Prop where
  (rows : ∀ o, Rows o) (hop12 : Hop12) (hop7 : Hop7) (hop8 : Hop8) (hop9 : Hop9) (hop13 : Hop13) (hop14 : Hop14) (hop15 : Hop15)
  (ending : Ending)
end Graupel.Turns.Keys.Strong
