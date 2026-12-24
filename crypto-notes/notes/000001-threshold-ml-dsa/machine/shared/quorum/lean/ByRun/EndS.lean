import ByRun.Top
import ByRun.TopQ
import MoulinBinary.End
/-! The end theorems under static corruption, counted by run. -/
namespace Threshold.Moulin.ByRun
open On
open Skel Skel.Q Classical Processor
open E2E (Y)

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {tr : ι → Entry → Processor.Place → List Nat → Tr}
  {room : E2E.Setup → E2E.Head → Nat → Nat → Prop} {Rep : (Num → Com) → E2E.Setup → Spec.Ops → Option Spec.SP → Lang.Store → Prop}
theorem secure_on (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hR : Refines code room Rep) (hT : Tidy code) :
    SecureOn B code (reduceOn tr code room) := by
  intro m W A q n k r g γ hW hm hγ hq hn h0 h1 h2 h3 h4 h5
  have s := secure_of (refines_opened hR) m W (wrap tr A) q n k r g γ hW hm hγ hq hn (budget_wrap h1) (budget_wrap h2) (budget_wrap h3)
    (budget_wrap h4) (budget_wrap h5)
  exact ⟨Rat.le_trans (wins_le hB hT hW _ A h0) s.1, s.2⟩
theorem secure_onQ (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hR : Refines code room Rep) (hT : Tidy code) :
    SecureOnQ B code (reduceOnQ tr code room) := by
  intro m G W A x q n k r g γ hW hm hγ hq hn hp h0 h1 h2 h3 h4 h5
  have s := secureQ_of (refines_opened hR) m G W (wrapQ tr A) q n k r g γ hW hm hγ hq hn (plain_wrap hp) (budgetQ_wrap h1) (budgetQ_wrap h2)
    (budgetQ_wrap h3) (budgetQ_wrap h4) (budgetQ_wrap h5)
  have w := wins_le hB hT hW Fips.verify (A.den fun U => (asXof U).mapQ (·, x))
    ((budget_bind (lift_free x _) fun t => born_free t h0 _).mono (Nat.le_refl _))
  have e : wrap tr (A.den fun U => (asXof U).mapQ (·, x)) = (wrapQ tr A).den asXof := by
    unfold QP.den
    rw [wrap_lift]
    simp only [wrap_born]
  rw [e] at w
  obtain ⟨⟨z₀, s1⟩, s2⟩ := s
  refine ⟨⟨z₀, fun z a b => ?_⟩, s2⟩
  obtain ⟨z₁, s3⟩ := s1 z a b
  exact ⟨z₁, fun z' a' b' => Rat.le_trans w (s3 z' a' b')⟩
noncomputable def reduction := reduce JCode.entry fits
noncomputable def reductionQ := reduceQ JCode.entry fits
noncomputable def reductionOn := reduceOn (shows JCode.entry) JCode.entry fits
noncomputable def reductionOnQ := reduceOnQ (shows JCode.entry) JCode.entry fits
/-- **Unforgeability with g / m for g: program text and binaries, classical queries and calls in superposition.** -/
theorem secure : Secure JCode.entry reduction := refines.elim fun _ h => secure_of h.1
theorem secureQ : SecureQ JCode.entry reductionQ := refines.elim fun _ h => secureQ_of h.1
theorem secureOn : SecureOn (moulin JCode.entry) JCode.entry reductionOn :=
  refines.elim fun _ h => secure_on (fun i => (carried i).1) h.1 tidy
theorem secureOnQ : SecureOnQ (moulin JCode.entry) JCode.entry reductionOnQ :=
  refines.elim fun _ h => secure_onQ (fun i => (carried i).1) h.1 tidy
end Threshold.Moulin.ByRun
