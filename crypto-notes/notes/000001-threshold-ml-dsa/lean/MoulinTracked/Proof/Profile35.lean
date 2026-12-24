import MoulinTracked.Proof.Data35.D60Check
import MoulinTracked.Proof.Data35.D64Check
import MoulinTracked.Proof.Data35.P60Check
import MoulinTracked.Proof.Data35.P64Check
import MoulinTracked.Proof.Game.Row
import MoulinTracked.Proof.Lines35.Attempt
import MoulinTracked.Proof.Lines35.HighTop
import MoulinTracked.Proof.Lines35.MixTop
import MoulinTracked.Proof.Lines35.OneBlock
import MoulinTracked.Proof.Lines35.Sign
import MoulinTracked.Proof.Lines35.Tie
open MoulinTracked.Proof.Closing

open Finset
open scoped ENNReal

namespace MoulinTracked.Proof.Profile35

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 Moulin.Proof.Outcomes MoulinTracked.Proof.Lines35 MoulinTracked.Rejection MoulinTracked.Proof.Game

set_option maxRecDepth 100000

structure Good (K : Consts) (c : StepC) : Prop where
  n : K.n = 240
  H : K.H = 675840
  nk : ∀ k ∈ K1, K.nk k = R1.nkPRO k
  step : K.step = c
  gb : (K.gb : ℝ) = 369 / 500
  cb : (K.cb : ℝ) = 989 / 1000
  r0 : (K.r0 : ℝ) = 1 / 2 ^ 41
theorem good_low (v : ℚ) : Good (lowK v) low35 :=
  ⟨rfl, rfl, by simp only [lowK, Consts.nk]; decide +kernel, by simp only [Consts.step, low35, lowK]; norm_num,
    by norm_num [lowK], by norm_num [lowK], by norm_num [lowK]⟩
theorem good_high (v : ℚ) : Good (highK v) high35 :=
  ⟨rfl, rfl, by simp only [highK, Consts.nk]; decide +kernel, by simp only [Consts.step, high35, highK]; norm_num,
    by norm_num [highK], by norm_num [highK], by norm_num [highK]⟩

def Steps (B₀ : ℝ) (c : StepC) : Prop := ∀ {V : Type} {A : Acts (tries P35.tie.fits) V} {B : ℝ}, 0.048 ≤ B → B ≤ B₀ →
  Gate rho (1.0000005 * B) (9 * B) (16.8 * B) (369 / 500) (989 / 1000) (1 / 2 ^ 41) A →
  StepOK rho (9 * B) (16.8 * B) (369 / 500) (1 / 2 ^ 41) A c
theorem steps_high : Steps 0.0573 high35 := fun h0 h1 hG =>
  high35_ok rho_pos rho_sq (by linarith) (by linarith) (by linarith) (by linarith) hG

theorem old_of {D : Data 51} {K K' : Consts} {c : StepC} {hi : ℕ × ℕ} {B₀ : ℝ} {C : ℝ≥0∞} (h : D.OK K) (h' : D.OK K')
    (g : Good K low35) (g' : Good K' c) (f : FitsF D Sign.tab Mix.tab 110000 hi) (hS : Steps B₀ c)
    (v : (1.0000005 * 0.048) ^ 2 / rho ^ 2 ≤ K.vb2 ∨ ∃ d : ℕ, C = d ∧ (d : ℝ) ^ 2 / source35.variance / rho ^ 2 ≤ K.vb2)
    (v' : (1.0000005 * B₀) ^ 2 / rho ^ 2 ≤ K'.vb2 ∨ ∃ d : ℕ, C = d ∧ (d : ℝ) ^ 2 / source35.variance / rho ^ 2 ≤ K'.vb2) :
    Old P35.tie.fits rho (rho / √source35.variance) B₀ C fun O =>
      Concl law rho O (D.a2 + 2) (1 + D.s0m) (1 + D.sigm) D.eps := by
  intro k hk A _ n O B hB
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hσ : (0 : ℝ) ≤ D.sigm := by exact_mod_cast h.signs.2.2.2.2.2.2.2.2.2.2.2.1
  refine concl_of_blockAvg law (by rw [rho_sq]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i => (hB i).2.2.1) (fun i => ?_) (by omega) (by linarith)
  obtain ⟨b0, b1, hG, hv⟩ := hB i
  have one {K : Consts} {c : StepC} (h : D.OK K) (g : Good K c)
      (hS : StepOK rho (9 * B i) (16.8 * B i) (369 / 500) (1 / 2 ^ 41) (O i).one c)
      (hv : ∀ j b g, (O i).one.vt rho j b g ^ 2 ≤ K.vb2) :
      BlockAvg law rho (9 * B i) (16.8 * B i) (O i) (D.a2 + 2) (1 + D.s0m) (1 + D.sigm) D.eps :=
    block_fair h g.n g.H g.nk f (fun s hs => by simpa [Lines35.dy] using Sign.bound s hs)
      (fun m hm => by simpa [Lines35.dy] using Mix.bound m hm) High.high_le (Fintype.card_fin _)
      (by rw [g.gb, g.cb, g.r0]; exact hG) (by rw [g.gb, g.r0, g.step]; exact hS) hv
  rcases le_total (B i) 0.048 with b2 | b2
  · exact one h g (low35_ok rho_pos rho_sq (by linarith) (by linarith) (by linarith) (by linarith) (gate_one hG))
      (vt_le rho_pos P35.tie.var_pos b0.le b2 hG hv v)
  · exact one h' g' (hS b2 b1 (gate_one hG)) (vt_le rho_pos P35.tie.var_pos b0.le b1 hG hv v')

theorem d60_fits : FitsF d60 Sign.tab Mix.tab 110000 d60Hi :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem d60_row : Row source35 0.0573 7841 464 (391 / 2 ^ 57) (111 / 2 ^ 65) (29 / 2 ^ 185) (2 ^ 60) (1037 / 1000) (1 / 2 ^ 128) := by
  have := row_of (B₀ := 0.0573) (D := 7841) P35.tie (d60.a2 + 2) (old_of d60_low d60_high (good_low _) (good_high _) d60_fits steps_high
    (.inr ⟨7841, by norm_num, by rw [rho_sq]; norm_num [lowK, source35]⟩)
    (.inr ⟨7841, by norm_num, by rw [rho_sq]; norm_num [highK, source35]⟩))
    391 57 111 65 29 185 (2 ^ 60) 1037 128 (37293 / 2 ^ 20) (by decide +kernel)
  rw [show d60.a2 + 2 = 464 from rfl] at this
  simpa only [Nat.cast_ofNat] using this

theorem d64_fits : FitsF d64 Sign.tab Mix.tab 110000 d64Hi :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem d64_row : Row source35 0.0573 7841 256 (407 / 2 ^ 59) (375 / 2 ^ 68) (57 / 2 ^ 190) (2 ^ 64) (1355 / 1000) (1 / 2 ^ 128) := by
  have := row_of (B₀ := 0.0573) (D := 7841) P35.tie (d64.a2 + 2) (old_of d64_low d64_high (good_low _) (good_high _) d64_fits steps_high
    (.inr ⟨7841, by norm_num, by rw [rho_sq]; norm_num [lowK, source35]⟩)
    (.inr ⟨7841, by norm_num, by rw [rho_sq]; norm_num [highK, source35]⟩))
    407 59 375 68 57 190 (2 ^ 64) 1355 128 (318277 / 2 ^ 20) (by decide +kernel)
  rw [show d64.a2 + 2 = 256 from rfl] at this
  simpa only [Nat.cast_ofNat] using this

theorem p60_fits : FitsF p60 Sign.tab Mix.tab 110000 p60Hi :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem p60_row : Row source35 0.0573 ∞ 464 (191 / 2 ^ 53) (295 / 2 ^ 66) (29 / 2 ^ 185) (2 ^ 60) (1258 / 1000) (1 / 2 ^ 128) := by
  have := row_of (B₀ := 0.0573) (D := ∞) P35.tie (p60.a2 + 2) (old_of p60_low p60_high (good_low _) (good_high _) p60_fits steps_high
    (.inl (by rw [rho_sq]; norm_num [lowK]))
    (.inl (by rw [rho_sq]; norm_num [highK])))
    191 53 295 66 29 185 (2 ^ 60) 1258 128 (240622 / 2 ^ 20) (by decide +kernel)
  rw [show p60.a2 + 2 = 464 from rfl] at this
  simpa only [Nat.cast_ofNat] using this

theorem p64_fits : FitsF p64 Sign.tab Mix.tab 110000 p64Hi :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem p64_row : Row source35 0.0573 ∞ 144 (63 / 2 ^ 55) (415 / 2 ^ 69) (29 / 2 ^ 191) (2 ^ 64) (2785 / 1000) (1 / 2 ^ 130) := by
  have := row_of (B₀ := 0.0573) (D := ∞) P35.tie (p64.a2 + 2) (old_of p64_low p64_high (good_low _) (good_high _) p64_fits steps_high
    (.inl (by rw [rho_sq]; norm_num [lowK]))
    (.inl (by rw [rho_sq]; norm_num [highK])))
    63 55 415 69 29 191 (2 ^ 64) 2785 130 (1073107 / 2 ^ 20) (by decide +kernel)
  rw [show p64.a2 + 2 = 144 from rfl] at this
  simpa only [Nat.cast_ofNat] using this

theorem claim : Claim35 := ⟨d60_row, d64_row, p60_row, p64_row⟩

end MoulinTracked.Proof.Profile35
