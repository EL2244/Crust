import Rime.Estimates.Repair.Proof.JoinSpec
import Rime.Estimates.Repair.Witness.Live.Spec
/-! # Suites 7 and 11: a run and wins on both hashes

At 5 of 7, with toy primitives, each honest party starts, certifies and recovers, and the adversary wins by luck on
SHAKE256. No session is shown in this game. -/
open Rime.Estimates.Recorded
noncomputable section
namespace Rime.Estimates.Repair.Join
variable [Caps]
open Classical Finset Shared.Games Common Rime.Estimates.Repair.Live
variable {G : Setting} {T : Signer G}
def sent (C : Whole.Coding T) (l : Play (Call.Reply (T := T))) (ok : ∀ x ∈ l, C.Fair x.1) :
    Play (Wide.Ask.Reply Whole.Ask.Reply (ok := Wide.Bare C)) :=
  l.pmap (fun x h => ⟨.send (.send x.1 h) fun _ e => (by cases e), x.2⟩) ok
/-- Each honest party certifies and recovers on both hashes, and the adversary wins with a chance above 0. -/
def Lives (C : Whole.Coding T) (E : Notion G) : Prop :=
  ∀ e, (∃ c, e = (game T c).last) ∨ e = (Recorded.game T E).last →
    ∃ l ok, ∃ f : Forgery G, Live.Keyed l ∧ Live.Plays (Wide.both C e) (sent C l ok) ∧
      (∀ i, Honest i → ⟨.recover i f.recoveryData, (true, [])⟩ ∈ l) ∧ let A := (fun _ => f) <$> script (sent C l ok)
      (∀ o, Law.Calls o A l.length) ∧ 0 < (Wide.both C e).chance fun _ => A
/-- Lives at each of the sizes. -/
def Runs : Prop := ∀ z ∈ sizes, ∃ ρ ∈ rows, ρ.t = z.1 ∧ ρ.n = z.2.1 ∧ Hinted ρ ∧ ∃ W C' ld w, Fair W ρ.t z.2.2 ∧ Sound W ∧
  Bound.Fit (G := Masked.setting ρ W) C' ld ∧ Whole.Wired w "rime/flags-65/" ∧
  Lives (T := Strict.Masked.signer ρ W) (again (Whole.codeFlags w)) Released
end Rime.Estimates.Repair.Join
