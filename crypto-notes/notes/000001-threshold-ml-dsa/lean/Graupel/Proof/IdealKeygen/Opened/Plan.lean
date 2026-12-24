import Graupel.Proof.IdealKeygen.Plan
import Graupel.Statement.IdealKeygen.Opened
open Graupel.Proof
/-! # Graupel after the ideal key generation: the games and the parts of the proof for the first online round -/
noncomputable section
namespace Graupel.IdealKeygen.Opened
open Classical Finset Function Common Common.Threshold
open Common (Game Layer Gains Sends)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Up.Held (forging)
open Graupel.Proof.Actual (proved)
open Graupel.Tamper (Change Named Near Short any late ora given)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-! ## The games at which the parts meet -/
def shares := let L := Wide.shares (rosters E T N C) (links F T N C) caps 0 given forging
  drawing (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Wide.Op.isOra (Prod.map blank id) halves
    fun d κ s => (d.store E T N C κ s.1, s.2)
def sign := twice (I₀ := Unit) (Two.Sign.sign caps engine) Sign.Call.isOra any false (fun d s => (true, Tamper.shifted d s.1, s.2))
  (fun _ => (fun κ => (bare κ.table.toPublic, κ, (κ.k, seedOf κ.x), .start, ())) <$> (Up.start engine).via fun z => call (Sum.inr z))
  (fun (c : Choice) κ _ => c.low κ) fun κ s => (halves κ, (κ.k, seedOf κ.x), s.2)
def tableFree := late (Two.Sign.core caps engine) Sign.Call.isOra any false
  fun (d : Drift) s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (d.move s.1.1)

/-! ## The parts -/
/-- The real game against the PRF's game. -/
def Real : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary F T N),
  forge F T N C A ≤ (prf F true).chance fun _ => (toPrf F T N C).run A ()
/-- From random functions down to real commitments. -/
def Upper : Prop := Always fun _ F T N C A => ∀ (v : Gains) (M : ℕ), v.Bounds (isOracle F T N) A → Sends (isOracle F T N) A M →
  (prf F false).chance (fun _ => (toPrf F T N C).run A ()) ≤ collision F ((toCollision F T N C).run A ()) + 1 / 2 ^ 257 +
    v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) +
    (Commit.real (Up.seals caps engine.toEngine)).chance ((shares F T N C).run ((control F T N C).run ((toWide F T N C).run A)))
/-- From ideal commitments down to the ideal signer. -/
def Middle : Prop := Always fun E F T N C A => ∀ e y, 0 ≤ e → Rare E T N C e → Game.chance sign (central F T N C A) ≤ y →
  (Commit.last (Up.seals caps engine.toEngine)).chance ((shares F T N C).run ((control F T N C).run ((toWide F T N C).run A))) ≤
    Up.Held.Z1 N 0 e 4096 y
/-- The table becomes uniform. -/
def Rows : Prop := ∀ B, Game.chance sign B ≤ Game.chance tableFree (toCore.run B) +
  (advantage openingLwe (toOpening.run B ()) + advantage circular (toCircular.run B ()))
set_option exponentiation.threshold 600 in
/-- The advantages against the lock's module-LWE and the generator. -/
def lowTerms (B : Sign.Given → Prog _ (Named Sign.MidReply Drift) Sign.Output) : ℝ :=
  ∑ m, advantage lockLwe ((Lock.reduction (Sign.setup caps engine) m).run (toLock.run (toInner.run B)) ()) +
    advantage generator (toBlocks.run B ())
open Graupel.Proof.Sign (Positive phi eb xb) in
set_option exponentiation.threshold 600 in
/-- The game with no table, bounded by the lock's module-LWE, the generator and key-only forgery. -/
def Lower : Prop := ∀ B (v : Gains), Positive v → v.Bounds ora B → (∀ i, Leaves Key.Hinted (B i)) →
  Game.chance tableFree B ≤ (√(eb caps v + lowTerms B + phi ^ caps.tries * (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ *
    (World.rom.nma65 true (toForger.run (toInner.run B)) + max 0 (v.search 1 (Sign.own caps) (1 / 2 ^ 512)))) ^ (1 - 1 / 450 : ℝ) +
      proved.est)) + xb caps v) ^ 2
end Graupel.IdealKeygen.Opened
