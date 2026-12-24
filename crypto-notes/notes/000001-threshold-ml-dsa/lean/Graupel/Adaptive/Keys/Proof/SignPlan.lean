import Graupel.Adaptive.Keys.Statement.Claim
import Graupel.Adaptive.Whole.Proof.SignPlan
import Graupel.Proof.Tamper.Plan
/-! # After influenced keys: the games with one ideal signer, and their hops -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Finset Function Common Graupel.Falls Graupel.Proof
open Common (Game)
open Graupel.Tamper (any late shifted above)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Sign (Mode eSmooth eApart eCell eTau eName)
variable (S : Source) (rel : Bool)

/-- The keys of the games below, with the parts that the source drew. -/
def put (κ : Up.Keys engine) (y : Bodies × Gamma × (Fin 3 → Parts)) : Up.Keys engine :=
  ⟨(fill y.1 (.above κ.table)).below, { κ.k with γ := y.2.1 }, (κ.x.1, y.2.2), κ.x'⟩
/-- The game with one ideal signer, which holds the keys until the change. -/
def sign : Game (Public engine) (Signing S) Sign.Output := let G := Signer.sign caps engine rel
  staged (τ := Up.Keys engine) G.ν G.host G.last false
    (fun _ => (fun κ => (blank κ.table.toPublic, κ)) <$> (Two.Up.start engine).via fun z => call (Sum.inr z))
    (fun | .ora z, κ => (·, κ) <$> call (Sum.inr z) | x, κ => pure (any x, κ))
    (fun c κ => (fun y => (y.1, put κ y)) <$> sample (S.draw c (above κ)))
    fun d κ => pure (true, shifted d (κ.k, seedOf κ.x), (.start, ()), .start)
variable {S} (D : Drift S)
/-- The game with no table, and the games on fresh blocks. -/
def core := late (Signer.core caps engine rel) Signer.Call.isOra any false
  fun (d : D.Δ) s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (D.move d s.1.1)
def tried (m : Mode) (bare : Bool) (ok : Mat → Prop := fun _ => True) := late (Signer.tried caps engine rel m bare ok) Signer.Call.isOra any false
  fun (d : D.Δ) s => (fun k => (true, k, s.2)) <$> sample (D.move d s.1)
/-- The static game in which a shut lock shows nothing, for the count that rel chooses. -/
def hidden : Game Sign.Given (Named Sign.InReply D.Δ) Sign.Output :=
  if rel then late (Release.tried caps engine .hidden) Sign.Call.isOra any false
    fun (d : D.Δ) s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (D.move d s.1.1)
  else late (Two.Sign.tried caps engine .hidden) Sign.Call.isOra any false
    fun (d : D.Δ) s => (fun k => (true, k, s.2)) <$> sample (D.move d s.1)

/-! ## The hops -/
/-- The table becomes uniform at the price of the two terms that table gives. -/
def Rows (table : Bool → Caller S → ℝ) : Prop := ∀ rel B,
  (sign S rel).chance B ≤ splitFactor * (Game.chance (core rel D) (tableless D B) + (table rel B + proved.eK))
/-- Blocks become fresh. -/
def Hop12 : Prop := ∀ S (D : Drift S) rel B (n : ℕ), (∀ i, Law.Calls (onBelow Signer.Call.isOra) (B i) n) →
  Game.chance (core rel D) B ≤ Game.chance (tried rel D .real false) ((toInner D).run B) +
    ((n + Sign.own caps) * caps.blocks * (2 * eTau + eName) + Sign.gap (Sign.blocks engine.toEngine) ((toBlocks rel D).run B ()))
/-- The matrix A is good, and the 16 ranked points get new values. -/
def Hop8 : Prop := ∀ S (D : Drift S) rel B (n : ℕ), (∀ i, Law.Calls (onBelow Signer.Call.isOra) (B i) n) →
  Game.chance (tried rel D .real false) B ≤ Game.chance (tried rel D .set false) B +
    (eSmooth + eApart + (n + Sign.own caps) * caps.tries * eCell)
/-- The lock hides its centre, for a caller with n calls of any kind. -/
def Hop9 : Prop := ∀ S (D : Drift S) rel B (n : ℕ), (∀ i, Law.Calls (fun _ => true) (B i) n) →
  Game.chance (tried rel D .set false) B ≤ Game.chance (tried rel D .set true) B +
    (2 * ((128 * n + 6 + caps.tries) * caps.tries * Lock.mass) + Centre.advantages (Sign.setup caps engine) ((toLock rel D).run B))
/-- Strings are drawn when they are shown, and a lock that opens is decoded. -/
def Hop10 : Prop := ∀ S (D : Drift S) rel B (n : ℕ), (∀ i, Law.Calls (fun _ => true) (B i) n) →
  Game.chance (tried rel D .set true) B ≤ (hidden rel D).chance ((toStatic D).run B) + (n / 2 ^ 256 + n / 2 ^ 960)
/-- The static game ends in key-only forgery. -/
def Ends : Prop := ∀ rel X (n : ℕ), (∀ i, Law.Calls (onBelow Sign.Call.isOra) (X i) n) → (∀ i, Leaves Key.Hinted (X i)) → n ≤ 2 ^ 256 →
  (hidden rel D).chance X ≤ rejection ((if rel then 2 ^ (1.21 : ℝ) else 1) * World.rom.nma65 true ((toForger rel D).run X))
/-- The whole chain, for a caller that makes at most n calls of any kind. -/
def Chain (table : Bool → Caller S → ℝ) : Prop := ∀ rel (B : Caller S) (n : ℕ), (∀ i, Law.Calls (fun _ => true) (B i) n) →
  (∀ i, Leaves Key.Hinted (B i)) → n ≤ 2 ^ 256 →
  (sign S rel).chance B ≤ splitFactor * (table rel B + advGenerator rel D B + advLock rel D B + 1.25 * (n + 2 ^ 66) / 2 ^ 256 +
    1 / 2 ^ 197 + rejection ((if rel then 2 ^ (1.21 : ℝ) else 1) * advForgery rel D B))
/-- The hops give the chain. -/
def Chained : Prop := Hop12 → Hop8 → Hop9 → Hop10 → ∀ S (D : Drift S) table, Rows D table → Ends D → Chain D table
end Graupel.Adaptive.After
