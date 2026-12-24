import Rep3.Spec.AdaptiveQuantum
import Rep3.Spec.RealSanity
import Rep3.Spec.Statement
import Rep3.Spec.Plans
import Rep3.Spec.ListingStatement
import Rep3.Spec.KeyGenListing
/-!
# Theorem `thm:e2e`

The parties of `RealGame.lean` run the three-party protocol of `Party.lean`, with valid listings of the adversary's choice. No box is
ideal, and no primitive is. The channels are ideal, also those for pair keys and dealt shares, and the adversary loses if it violates
single use (`Callers.lean` removes this condition). The bound is `Scenario.bound` in `Composition.lean`. The proofs are in `Rep3/EndToEnd/Final.lean`.

**Differences from the paper.** Those in the headers of `Composition.lean` and `Statement.lean`, and for the quantum and the adaptive
case those in `QuantumComposition.lean` and `AdaptiveGame.lean`. The listings at the end of this file are reconstructed from the
paper's description; see the headers of `ListingStatement.lean` and `KeyGenListing.lean`.
-/
namespace Faest.Rep3.E2E

structure Menu (C : Ctx) where
  /-- the listing and the settings that an extended identifier names, for a party that holds `pk` -/
  choice : Job → PK C.P → Bits → Three.Choice
  /-- a bound on the bits that they read from a stream -/
  length : Job → Nat

namespace Scenario
variable (D : Scenario) (L : Menu D.C)

/-- `D`, with the three-party protocol in the place of the box. -/
abbrev running : Scenario := { D with protocol := fun job pk => Three.protocol (D.program job pk).inputs (L.choice job pk) }

def ValidMenu : Prop := ∀ job pk ident, job.Proper → (L.choice job pk ident).Valid (D.program job pk) (L.length job)

def simulation : Simulation D.C := ⟨L.length, fun job pk => Three.simulator (D.program job pk).inputs (L.choice job pk)⟩

end Scenario

/-- Quantify over the four sets with `λ = 128`, all tables, hashes and PRFs, dealt and generated keys, 2-of-3 and 2-of-2 with a
helper, at most one corruption, and all valid listings. -/
def ForAllDeployments (P : (D : Scenario) → Simulation D.C → Prop) : Prop :=
  ∀ (D : Scenario) L, D.Standard → D.ValidMenu L → P (D.running L) (D.simulation L)

def Unforgeable : Prop := ForAllDeployments fun D M => ∀ (A : Adversary D.C) qr qs, A.Bounded qr qs → ∀ strong η, 0 ≤ η →
  D.advantage strong A ≤ D.bound M strong A qr η

def QuantumUnforgeable : Prop := ForAllDeployments fun D M => ∀ (A : QuantumAdversary D.C) qh qr qs, A.Bounded qh qr qs →
  ∀ strong η, 0 ≤ η → D.quantumAdvantage strong A ≤ D.quantumBound M strong A qr η

open Adaptive in
def AdaptiveUnforgeable : Prop := ForAllDeployments fun D M => ∀ (A : Attacker D.C) qr qs, A.Bounded qr qs → ∀ strong η, 0 ≤ η →
  advantage D strong A ≤ overGuesses fun c => (D.corrupting c).bound M strong (guessing D c A) qr η

open Adaptive in
def QuantumAdaptiveUnforgeable : Prop := ForAllDeployments fun D M => ∀ (A : QuantumAttacker D.C) qh qr qs, A.Bounded qh qr qs →
  ∀ strong η, 0 ≤ η → quantumAdvantage D strong A ≤ overGuesses fun c => (D.corrupting c).quantumBound M strong (quantumGuessing D c A) qr η

/-- These deployments meet the hypothesis of `Sanity.HonestRunSigns`. It allows a stop in step V1, which `Completeness.lean` shows to
be rare for a uniform stream. -/
def DeploymentsComplete : Prop := ForAllDeployments fun D _ => ∀ ident, ∃ schedule : Job → PK D.C.P → Sanity.Schedule,
  ∀ job pk, job.Proper → Sanity.Completes (D.protocol job pk) (D.program job pk) ident (schedule job pk)

/-! ## The listings of `ListingStatement.lean` and `KeyGenListing.lean` are covered -/

/-- The gadgets, the schedule and the check of an instance. -/
structure Tuning where
  /-- in presigning it may depend on the `iv_pre` of the sessions -/
  plan : (Nat → Bits) → List Stretch
  maskedH5 : Bool
  sched : Scheduler
  settings : Three.Settings

/-- Leave out the openings to the helper. -/
def skipHelper (helper : Option Party) : Listing → Listing
  | .done => .done
  | .step i next =>
    .step (match i with | .give x => .give fun j => if helper = some j then none else x j | i => i) fun v => skipHelper helper (next v)

def ourListing (D : Scenario) {s : ParamSet} {T : Tables s.params} {sk : Bool} (e : D.C = faest s T sk) (t : Tuning) :
    Job → PK D.C.P → Listing
  | .keyGen, _ => skipHelper D.helper (keyGenListing s T sk t.sched (t.plan fun _ => []) D.retries)
  | .presign b _, pk => (e ▸ Presigner.mk D.H pk b t.plan t.maskedH5 t.sched : Presigner (faest s T sk)).listing

/-- If `H₅` is SHAKE128, these listings make a valid menu with any valid checks, of which `Plans.lean` gives two kinds. The identifier
picks one of `n` tunings. `StreamLengths.lean` gives values of `length`. -/
def OurListingsQualify : Prop := ∀ (D : Scenario) s T sk (e : D.C = faest s T sk), s.params.lam = 128 → IsShake D.H →
  ∀ (n : Nat) (tuning : Job → PK D.C.P → Fin n → Tuning) (pick : Bits → Fin n),
  (∀ job pk k, (tuning job pk k).sched.Sound ∧ (∀ before, ((tuning job pk k).settings.plan before).Valid (unchecked before)) ∧
    Three.Choice.Keeps ⟨ourListing D e (tuning job pk k) job pk, (tuning job pk k).settings⟩ ∧ ∀ ivpre, (((tuning job pk k).plan ivpre).map Stretch.depth).sum = if job = .keyGen then 10 else forestDepth s) →
  ∃ length, D.ValidMenu ⟨fun job pk ident => let t := tuning job pk (pick ident); ⟨ourListing D e t job pk, t.settings⟩, length⟩

end Faest.Rep3.E2E
