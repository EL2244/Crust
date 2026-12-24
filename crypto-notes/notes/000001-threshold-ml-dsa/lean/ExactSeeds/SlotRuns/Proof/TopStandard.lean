import ExactSeeds.SlotRuns.Proof.TopClaims
import ExactSeeds.SlotRuns.Statement.Standard
/-! From slots to the standard as written. -/
set_option exponentiation.threshold 600
namespace ExactSeeds.SlotRuns.Proof
open Common Online Finset Fips204 Engine
open ExactSeeds.Proof (whole_arith sizes_of designDelta meanWide meanKept)

theorem asWritten : AsWritten := fun X b Γ G ρ C strong Q L M k B n pre solver fits hn small tries ball =>
  have few : #C ≤ Γ.f := (card_le_card fits.corrupt).trans G.plus.2.le
  have h := as_written X b Γ.setting strong Q L M _ pre solver (bounded _ Γ ρ C Q (G.toValues ρ _ C B)) small tries ball
  ⟨(reduces _ _ Γ G ρ C Q k strong B n fits hn).trans ((add_comm _ _).le.trans
    (add_le_add le_rfl ((ExactSeeds.reduces _ _ Γ ρ C Q strong _ fits.profile few).trans h.1))), h.2⟩
theorem atDesign : AtDesign := by
  intro X Γ G ρ C strong brief Q B n pre solver fits sized slots f12 hQ hn h₁ h₂ h₃ h₄ W S B' F hard premises
  have few : #C ≤ Γ.f := (card_le_card fits.corrupt).trans G.plus.2.le
  have e : Γ.setting = ⟨design, Γ.f, Γ.carry⟩ := by rw [Profile.setting, slots]
  have s := sizes_of designDelta meanWide meanKept Γ.f Q Γ.carry f12 hQ
  have d : Γ.σ.delta < 1 := by rw [slots]; exact s.1
  have top := atSize _ _ Γ G ρ C Q strong brief B n fits sized hn h₁ h₂ h₃ h₄
  have h := (ExactSeeds.reduces _ _ Γ ρ C Q strong _ fits.profile few).trans (as_written X .least Γ.setting strong Q 813 (2 ^ 38) _ pre solver
    (bounded _ Γ ρ C Q (G.toValues ρ _ C B)) d rfl (by decide)).1
  have c : LowBits.cone (2 ^ 38) ≤ 1 / 2 ^ 256 := LowBits.Main.count
  have q0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have low := whole_arith (k := 1) ENNReal.toReal_nonneg one_pos (one_le_pow₀ (ExactSeeds.Proof.Terms.one_le_theta Γ.setting d))
    (by rw [e]; exact s.2.1) (h.trans (one_mul _).ge) (by
      have r : ((Q : ℝ) + (2 ^ 38 : ℕ)) ^ 2 ≤ (5.14 * 2 ^ 64 + 2 ^ 38) ^ 2 := pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2
      have r' : ((Q : ℝ) + (2 ^ 38 : ℕ)) ^ 2 / 2 ^ 256 ≤ (5.14 * 2 ^ 64 + 2 ^ 38) ^ 2 / 2 ^ 256 :=
        div_le_div_of_nonneg_right r (by positivity)
      have v : (Q : ℝ) / 2 ^ 299 ≤ 5.14 * 2 ^ 64 / 2 ^ 299 := div_le_div_of_nonneg_right hQ (by positivity)
      have : (5.14 * 2 ^ 64 + 2 ^ 38 : ℝ) ^ 2 / 2 ^ 256 + 1 / 2 ^ 256 + ((2 ^ 38 : ℕ) : ℝ) / 2 ^ 512 + 5.14 * 2 ^ 64 / 2 ^ 299 ≤
          1 / 2 ^ 123 := by
        push_cast; norm_num
      linarith)
  rw [mul_one] at low
  exact top.trans ((add_comm _ _).le.trans (add_le_add le_rfl low))
end ExactSeeds.SlotRuns.Proof
