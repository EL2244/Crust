import Rime.Estimates.Proof.Recorded.WitSpec
import Rime.Estimates.Repair.Proof.Recorded.Spec
import Rime.Estimates.Repair.Witness.Live.Spec
/-! # Suites 7 and 11: witnesses for the win on the challenge hash

Won and Flagged stand on runs at 5 of 7, with the limits of Witness.Live.Spec. -/
noncomputable section
namespace Rime.Estimates.Repair.Recorded
open Rime.Estimates.Recorded
variable [Caps]
open Classical Finset Shared.Games Common
open Rime.Estimates.Live (Play script sizes Hinted Fair Sound)
open Rime.Estimates.Repair.Live (Keyed made)
variable {G : Setting}
/-- The win can be reached. -/
def Won : Prop := ∀ z ∈ sizes, ∃ ρ ∈ rows, ρ.t = z.1 ∧ ρ.n = z.2.1 ∧ Hinted ρ ∧ ∃ W, Fair W ρ.t z.2.2 ∧
  ∃ A, 0 < (game (Masked.signer ρ W) Released).chance A
export Rime.Estimates.Recorded (Never Once)
/-- The game plays l, and then the verdict on f is a under the notion N and b under Released. -/
def Judges (T : Signer G) (l : Play (Call.Reply (T := T))) (f : Forgery G) (N : Notion G) (a b : Bool) : Prop :=
  (l, a, b) ∈ (fixed (fun _ => ()) (aside (game T Released).ν (do
    let y ← (game T Released).first ()
    let r ← (script l).serve (game T Released).host y.2
    let v ← (game T N).last f r.2
    let w ← (game T Released).last f r.2
    pure (r.1, v, w)))).support
/-- A flag alone releases an attempt. In a play with no Respond a forgery wins while one honest signer has not signed, and
after that signer's Sign sets the flag it still verifies and loses. -/
def Flagged : Prop := ∀ z ∈ sizes, ∃ ρ ∈ rows, ρ.t = z.1 ∧ ρ.n = z.2.1 ∧ Hinted ρ ∧ ∃ W, Fair W ρ.t z.2.2 ∧ Sound W ∧
  ∃ S : SignerSet (Masked.setting ρ W), ∃ i ∈ S.1, ∃ j ∈ S.1, i ≠ j ∧ Honest i ∧ Honest j ∧
  ∃ (l : Play (Call.Reply (T := Masked.signer ρ W))) (f : Forgery (Masked.setting ρ W)), ∃ cms sealed sd m s k u flags,
    Keyed l ∧ (∀ a ∈ S.1, Honest a → ∃ s' k' u', (made l)[s']? = some a ∧
      ⟨.request s' k' (.reveal u' S cms sealed f.ctx f.msg), some (sd a)⟩ ∈ l ∧
      if a = j then (s', k', u') = (s, k, u) else ∃ flags', ⟨.request s' k' (.sign u' sd), some flags'⟩ ∈ l ∧ flags' m = true) ∧
    (∀ s' k' u' sd' r, (made l)[s']? = some j → ⟨.request s' k' (.sign u' sd'), r⟩ ∉ l) ∧
    (∀ s' k' u' want r, ⟨.request s' k' (.answer u' want), r⟩ ∉ l) ∧ flags m = true ∧
    Judges _ l f Once false true ∧ Judges _ (l ++ [⟨.request s k (.sign u sd), some flags⟩]) f Never true false
export Rime.Estimates.Recorded (at' Bites Tests)
/-- The last term of Masked is needed: a released input with a zero challenge hash wins here and is no released win. -/
def Zero : Prop := ∀ (ρ : Row) (W : World ρ.n) (S : SignerSet (Masked.setting ρ W)) (k : PK), S.1.Nonempty → ∃ y l,
  at' 0 (verdict Released call k l [] [] y) true ∧ at' 0 (Repair.verdict (Masked.signer ρ W) .released call k l [] [] y y) false
/-- The witnesses together. -/
def Witnessed : Prop := Won ∧ Flagged ∧ Bites ∧ Tests ∧ Zero
end Rime.Estimates.Repair.Recorded
