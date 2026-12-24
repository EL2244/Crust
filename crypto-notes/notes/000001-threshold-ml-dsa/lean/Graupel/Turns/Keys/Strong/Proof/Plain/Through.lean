import Graupel.Proof.Strong.Release.Upward
import Graupel.Turns.Keys.Proof.Tokens.Through
import Graupel.Turns.Keys.Strong.Proof.Plain.Plan
open Common.Hop Graupel.Proof
/-! # After key generation, the strong forms of Graupel: the calls of the layers above the ideal signer -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Plain
open Classical Finset Function Common Common.Threshold
open Common (Sends)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Whole (Tallied)
open Graupel.Proof.Up (tests)
open Graupel.Proof.Two.Up.Held (Ask)
open Graupel.Tamper (ora)
open Graupel.IdealKeygen (tallied_relayed counts_relayed)
open WithTokens (below₂)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (o : Origin) (C : Finset Party)

theorem tallied_toWide : Tallied (toWide F T N o C) (isOracle o) (below₂ Wide.Call.isOra) (max · 1) 16 112 312 :=
  tallied_relayed (Tamper.tallied_toWide F T N C) (by decide)
theorem tallied : Tallied (control F T N o C) (below₂ Wide.Call.isOra) (below₂ Wide.Op.isOra) id 32 128 0 ∧
    Tallied (toHanded F T N o C) (below₂ Wide.Op.isOra) (below₂ Ask.isOra) (max · 2) 3 1 128 ∧
    Tallied (toHeld E T N o C) (below₂ Ask.isOra) (below₂ Up.Held.Call.isOra) id 3 1 128 ∧
    Tallied (toSign E T N o C) (below₂ Up.Held.Call.isOra) (below₂ Sign.Call.isOra) id 133 1 0 :=
  let ⟨a, b, c, d⟩ := Tamper.Release.tallied F T N C
  ⟨tallied_relayed a (by decide), tallied_relayed b le_rfl, tallied_relayed c le_rfl, tallied_relayed d le_rfl⟩
theorem counts_toWide : Up.Counts (toWide F T N o C) (isOracle o) (below₂ Wide.Call.isOra) (max · 1) 16 112 :=
  counts_relayed (Tamper.counts_toWide F T N C) (by decide)
theorem counts_control : Up.Counts (control F T N o C) (below₂ Wide.Call.isOra) (below₂ Wide.Op.isOra) id 32 128 :=
  counts_relayed (Tamper.counts_control F T N C) (by decide)
theorem counts_toHanded : Up.Counts (toHanded F T N o C) (below₂ Wide.Op.isOra) (below₂ Ask.isOra) (max · 2) 3 1 :=
  counts_relayed (Tamper.counts_toHanded F T N C) le_rfl
variable (E) in
theorem counts_toHeld : Up.Counts (toHeld E T N o C) (below₂ Ask.isOra) (below₂ Up.Held.Call.isOra) id 3 1 :=
  counts_relayed (Tamper.counts_toHeld E T N C) le_rfl
variable (E) in
theorem counts_toSign : Up.Counts (toSign E T N o C) (below₂ Up.Held.Call.isOra) (below₂ Sign.Call.isOra) id 133 1 :=
  counts_relayed (Tamper.Release.counts_toSign E T N C) le_rfl
theorem counts_listing : Up.Counts (listing F T N o C) (below₂ Wide.Call.isOra) (below₂ Wide.Op.isOra) id 32 128 :=
  WithTokens.counts_both o (Release.Marks.counts_control ..) (by decide)
theorem counts_shares : Up.Counts (shares F T N o C) (below₂ Wide.Op.isOra) Commit.Call.isOra id 6 1 := by
  unfold shares
  refine IdealKeygen.counts_twice ?_
  exact Release.Marks.counts_shares ..
/-- The messages below the layers control and toHanded. -/
theorem light {A M} (m : Sends (below₂ Wide.Call.isOra) A M) :
    Sends (below₂ Ask.isOra) ((toHanded F T N o C).run ((control F T N o C).run A)) (tests M) :=
  fun i => Law.calls_mono ((counts_toHanded F T N o C).sent ((counts_control F T N o C).sent m) i) (one_mul _).le
variable (E) in
theorem fits (tn : T ≤ N) (most : N ≤ 128) (few : #C < T) : (rosters E T N C).Fits :=
  ⟨fun _ => Actual.fits _ _ _ E.host _ _ _ tn most few, fun _ => le_rfl, most⟩
end Graupel.Turns.Keys.Strong.Plain
