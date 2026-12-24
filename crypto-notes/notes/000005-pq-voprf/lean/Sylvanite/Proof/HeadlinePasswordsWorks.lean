import Sylvanite.Spec.Suite
import Sylvanite.Proof.Impl.Pw.Shim
import Sylvanite.Proof.Math.Passwords.WorksKit
import Sylvanite.Proof.Impl.Pw.WorksHarden
import Sylvanite.Proof.Impl.Pw.Clip
import Sylvanite.Proof.Math.Passwords.WorksHarden
/-! Steps towards the claims of Challenge/Hardening.lean, which states their limits. -/
namespace Sylvanite.Headline
open Aeneas Final Suites Pw Impl.Pw ENNReal
set_option maxRecDepth 8000
variable {Leak : Type} (f : ℕ → Leak) (g : Given)

private theorem num₁ {b : ℕ} (h : 121 ≤ b) : (20 * (3 / 2 ^ 72 + (2 ^ 43 + 128 : ℕ) * (2 ^ b)⁻¹ +
    (2 ^ 43 + 2 ^ 42 : ℕ) ^ 2 / 2 ^ num(digestBits - 6)) + (2 ^ 43 : ℕ) ^ 2 / 2 ^ num(digestBits) + (Nat.choose 2 2 : ℕ) * (1 / 2 ^ num(digestBits - 23)) : ℝ≥0∞) ≤
    1 / 2 ^ 66 := by
  calc _ ≤ (20 * (3 / 2 ^ 72 + (2 ^ 43 + 128 : ℕ) * (2 ^ 121)⁻¹ + (2 ^ 43 + 2 ^ 42 : ℕ) ^ 2 / 2 ^ 200) +
      (2 ^ 43 : ℕ) ^ 2 / 2 ^ 200 + (Nat.choose 2 2 : ℕ) * (1 / 2 ^ 200) : ℝ≥0∞) := by gcongr <;> norm_num
    _ ≤ _ := by
      refine (toReal_le_toReal (by finiteness) (by finiteness)).1 ?_
      simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_inv, toReal_pow, toReal_natCast,
        toReal_ofNat, toReal_one]
      norm_num [Nat.choose]

section
variable (s : SuiteId) (hs : s.tagged) (h : g.Shipped s.rust.id) {c₁ c₂ : Stretch} (h₁ : c₁.ok) (h₂ : c₂.ok)
include hs h h₁ h₂

/-- Hardening: enrolment, checks, a move to a new key and a change of password. -/
theorem pw_harden_works {rates tenant account t decoy pw pw'} (h₀ : tenant.length < 256)
    (ht : ∀ i, Login.Tables.Room (t i) rates) :
    Works ((g.on s).S.mapLeak f) g.hard [c₁, c₂] (ofTwo (Harden.story (g.on s).shapes rates tenant account t decoy pw pw'))
      (1 / 2 ^ 66) := by
  rw [show (g.on s).S = Final.scheme s.setting.W (attempts s.setting.W) s.setting.Good s.setting.β by simp only [Given.on]; rfl]
  exact (works_two _ _ f (spread_of s.freshCore) (p := Harden.story (g.on s).shapes rates tenant account t decoy pw pw')
    (s.story hs (fun kid => (s.honestShape hs h kid).imp fun _ h => ⟨h.1, h.2.2⟩) h₀ ht h₁ h₂)).mono (num₁ (by cases s <;> decide))

end

end Sylvanite.Headline
