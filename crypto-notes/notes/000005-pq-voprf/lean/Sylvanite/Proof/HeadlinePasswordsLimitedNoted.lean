import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Passwords.LimitHarden
import Sylvanite.Proof.Math.Passwords.LimitBlind
import Sylvanite.Proof.Math.Passwords.LimitLive
import Sylvanite.Proof.HeadlineTrace
import Sylvanite.Proof.Math.Leak.QListSuites
import Sylvanite.Proof.Math.Leak.QExtraWork
import Sylvanite.Proof.Math.Quantum.QDefined
import Sylvanite.Proof.HeadlinePasswordsRogueQ
import Sylvanite.Proof.Math.Passwords.LimitNotedFree
import Sylvanite.Proof.Defs.Lemmas.Eqns.Impl.Final.ApiWith
import Sylvanite.Spec.Lemmas.Eqns.Spec.Uc.QWrap
/-! Steps towards the claims of Challenge/Hardening.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Final.Uc Suites Pw Pw.Harden Pw.Login Quantum Nizk ENNReal
set_option maxRecDepth 8000

variable {Leak : Type} (f : ℕ → Leak) (hard : Stretch → Final.Bytes → Final.Bytes → Final.Bytes)
  (shape : Final.Bytes → Option Pw.Shape) (M : Reg Final.Bytes) {r : Rate} (u : ℕ) {t₀ t₁ : ℕ} (W : Window (r, r) t₀ t₁)

section
variable {u hard shape}
include W
private theorem rogue {M L} {Γ : Pw.Played M L} {o : Oprf M L} {w δ} (x : Undeniable Γ shape (o.tried hard (units 1 r u t₀ t₁)) ∧
    Unseen shape Γ (o.tried hard (units 1 r u t₀ t₁)) w δ) : Harden.Limited Γ shape (o.cap (units 1 r u t₀ t₁)) r u t₀ t₁ ∧
    Blinded r u t₀ t₁ Γ shape (o.cap (units 1 r u t₀ t₁)) w δ :=
  ⟨Harden.limited_of W (Oprf.tried_caps ..) x.1, blinded_of W (Oprf.tried_caps ..) x.2.1 x.2.2.1 x.2.2.2⟩
private theorem unseen {M L} {Γ : Pw.Played M L} {o w δ} (x : Unseen shape Γ o w δ) : Blinded r u t₀ t₁ Γ shape o w δ :=
  blinded_of W (.refl (fun _ _ _ => []) _ _) x.1 x.2.1 x.2.2
end

private theorem mixed_le (q) : mixedCost q ≤ callPrice (2 ^ 47) q := by
  cases q <;> simp only [mixedCost, callPrice] <;> norm_num
section
include W

/-! ### A malicious service: nothing is assumed

Classically `freePlain` needs `T` to grow with the responses, and `freeVer` pays for each unit instead. `unveiled` has the error of
`oblivious`. Quantumly only `denying` pays for responses. -/

theorem pw_rogue_free_limited (s : SuiteId) (ht : s.tagged) : let w := rogueWork (2 ^ 31) (2 ^ 42)
    Blinded r u t₀ t₁ (s.D.played f hard) shape (freePlain s.plain 0) w (romErr 0) ∧ (s.verifiable →
    Harden.Limited (s.D.played f hard) shape ((freeVer s.plain 0).cap (units 1 r u t₀ t₁)) r u t₀ t₁ ∧
    Blinded r u t₀ t₁ (s.D.played f hard) shape ((freeVer s.plain 0).cap (units 1 r u t₀ t₁)) w (romErr 0)) := by
  have z (n : Count) : n.told 0 = n := by simp [Count.told]
  simp only [freePlain, freeVer, z]
  exact ⟨unseen W (unseen_plain hard shape s.supplies f (s.oneInput ht)),
    fun hv => rogue W (rogue_tried_plain hard shape _ s.supplies f (s.devCore hv) (s.oneInput ht))⟩

theorem pw_q_rogue_free_limited (s : SuiteId) (ht : s.tagged) : let w := rogueWork 57 (2 ^ 47)
    Blinded r u t₀ t₁ (s.D.played f hard) shape (qfreeOprf M s.plain false) w (qromErr 0) ∧ (s.verifiable →
    Harden.Limited (s.D.played f hard) shape ((qfreeOprf M s.plain true).cap (units 1 r u t₀ t₁)) r u t₀ t₁) := by
  obtain ⟨a, -⟩ := pw_q_rogue_free f hard shape M s ht
  have p := binding_free (M := M) (a := 57) (b := 2 ^ 47) s.std f hard shape (by norm_num) (by norm_num)
  refine ⟨unseen W ⟨a.1, a.2, p⟩, fun hv => ?_⟩
  have d := qundeniable_tried hard shape (units 1 r u t₀ t₁) s.std f (s.uc_lite_foreign_costs M) mixed_le
    (s.foreignLite ht M (v := true) fun _ => hv)
  exact Harden.limited_of W (Oprf.tried_caps hard ..) d

end

end Sylvanite.Headline
