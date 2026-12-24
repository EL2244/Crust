import Sylvanite.Proof.Math.Passwords.LiveRaid
import Sylvanite.Proof.Math.Passwords.LiveLin
/-! Lemma for the hardening ledgers: replacing one ledger and tally by a `Sound` pair keeps every pair `Sound`. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Sylvanite.Comp Limit
variable [Channel] {shape : Bytes → Option Shape} {rates : Rate × Rate} {r : Rate} {u t₀ t₁ : ℕ}

omit [Channel] in
theorem sound_update {L : Fin u → Limit.Ledger} {T : Fin u → Tally} (h : ∀ l, Sound r (L l) (T l)) (l) {x y} (e : Sound r x y) :
    ∀ k, Sound r (Function.update L l x k) (Function.update T l y k) := fun k => by
  by_cases c : k = l
  · subst c; simpa using e
  · simpa [c] using h k

end Sylvanite.Pw.Raid
