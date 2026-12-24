import MoulinTracked.Proof.Data18.D60Check
import MoulinTracked.Proof.Data18.D64Check
import MoulinTracked.Proof.Data18.P60Check
import MoulinTracked.Proof.Data18.P64Check
import MoulinTracked.Proof.Data18.W60Check
import MoulinTracked.Proof.Data18.W64Check
import MoulinTracked.Proof.Game.Row
import MoulinTracked.Proof.Lines18.Attempt
import MoulinTracked.Proof.Lines18.HighTop
import MoulinTracked.Proof.Lines18.MixTop
import MoulinTracked.Proof.Lines18.OneBlock
import MoulinTracked.Proof.Lines18.Sign
import MoulinTracked.Proof.Lines18.Tie
open MoulinTracked.Proof.Closing

open Finset
open scoped ENNReal

namespace MoulinTracked.Proof.Profile18

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs Moulin.Proof.Outcomes MoulinTracked.Proof.Lines18 MoulinTracked.Rejection MoulinTracked.Proof.Game

set_option maxRecDepth 100000

structure Good (K : Consts) (c : StepC) : Prop where
  n : K.n = 238
  H : K.H = 670400
  nk : ∀ k ∈ K1, K.nk k = R1.nkBIG k
  step : K.step = c
  gb : (K.gb : ℝ) = 369 / 500
  cb : (K.cb : ℝ) = 989 / 1000
  r0 : (K.r0 : ℝ) = 1 / 2 ^ 41
theorem good_low (v : ℚ) : Good (lowK v) low18 :=
  ⟨rfl, rfl, by simp only [lowK, Consts.nk]; decide +kernel, by simp only [Consts.step, low18, lowK]; norm_num,
    by norm_num [lowK], by norm_num [lowK], by norm_num [lowK]⟩
theorem good_high (v : ℚ) : Good (highK v) high18 :=
  ⟨rfl, rfl, by simp only [highK, Consts.nk]; decide +kernel, by simp only [Consts.step, high18, highK]; norm_num,
    by norm_num [highK], by norm_num [highK], by norm_num [highK]⟩
theorem good_wide (v : ℚ) : Good (wideK v) wide18 :=
  ⟨rfl, rfl, by simp only [wideK, Consts.nk]; decide +kernel, by simp only [Consts.step, wide18, wideK]; norm_num,
    by norm_num [wideK], by norm_num [wideK], by norm_num [wideK]⟩

def Steps (B₀ : ℝ) (c : StepC) : Prop := ∀ {V : Type} {A : Acts (tries P18.tie.fits) V} {B : ℝ}, 0.048 ≤ B → B ≤ B₀ →
  Gate rho (1.0000005 * B) (9 * B) (16.8 * B) (369 / 500) (989 / 1000) (1 / 2 ^ 41) A →
  StepOK rho (9 * B) (16.8 * B) (369 / 500) (1 / 2 ^ 41) A c
theorem steps_high : Steps 0.0546 high18 := fun h0 h1 hG =>
  high18_ok rho_pos rho_sq (by linarith) (by linarith) (by linarith) (by linarith) hG
theorem steps_wide : Steps 0.0627 wide18 := fun h0 h1 hG =>
  wide18_ok rho_pos rho_sq (by linarith) (by linarith) (by linarith) (by linarith) hG

theorem old_of {D : Data 51} {K K' : Consts} {c : StepC} {hi : ℕ × ℕ} {B₀ : ℝ} {C : ℝ≥0∞} (h : D.OK K) (h' : D.OK K')
    (g : Good K low18) (g' : Good K' c) (f : FitsF D Sign.tab Mix.tab 112000 hi) (hS : Steps B₀ c)
    (v : (1.0000005 * 0.048) ^ 2 / rho ^ 2 ≤ K.vb2 ∨ ∃ d : ℕ, C = d ∧ (d : ℝ) ^ 2 / source18.variance / rho ^ 2 ≤ K.vb2)
    (v' : (1.0000005 * B₀) ^ 2 / rho ^ 2 ≤ K'.vb2 ∨ ∃ d : ℕ, C = d ∧ (d : ℝ) ^ 2 / source18.variance / rho ^ 2 ≤ K'.vb2) :
    Old P18.tie.fits rho (rho / √source18.variance) B₀ C fun O =>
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
    block_fair h g.n g.H g.nk f (fun s hs => by simpa [Lines18.dy] using Sign.bound s hs)
      (fun m hm => by simpa [Lines18.dy] using Mix.bound m hm) High.high_le (Fintype.card_fin _)
      (by rw [g.gb, g.cb, g.r0]; exact hG) (by rw [g.gb, g.r0, g.step]; exact hS) hv
  rcases le_total (B i) 0.048 with b2 | b2
  · exact one h g (low18_ok rho_pos rho_sq (by linarith) (by linarith) (by linarith) (by linarith) (gate_one hG))
      (vt_le rho_pos P18.tie.var_pos b0.le b2 hG hv v)
  · exact one h' g' (hS b2 b1 (gate_one hG)) (vt_le rho_pos P18.tie.var_pos b0.le b1 hG hv v')

theorem d60_fits : FitsF d60 Sign.tab Mix.tab 112000 d60Hi :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem d60_row : Row source18 0.0546 7841 1680 (197 / 2 ^ 54) (395 / 2 ^ 65) (59 / 2 ^ 188) (2 ^ 60) (1040 / 1000) (1 / 2 ^ 130) := by
  have := row_of (B₀ := 0.0546) (D := 7841) P18.tie (d60.a2 + 2) (old_of d60_low d60_high (good_low _) (good_high _) d60_fits steps_high
    (.inr ⟨7841, by norm_num, by rw [rho_sq]; norm_num [lowK, source18]⟩)
    (.inr ⟨7841, by norm_num, by rw [rho_sq]; norm_num [highK, source18]⟩))
    197 54 395 65 59 188 (2 ^ 60) 1040 130 (40769 / 2 ^ 20) (by decide +kernel)
  rw [show d60.a2 + 2 = 1680 from rfl] at this
  simpa only [Nat.cast_ofNat] using this

theorem d64_fits : FitsF d64 Sign.tab Mix.tab 112000 d64Hi :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem d64_row : Row source18 0.0546 7841 672 (45 / 2 ^ 55) (275 / 2 ^ 67) (29 / 2 ^ 192) (2 ^ 64) (1216 / 1000) (1 / 2 ^ 131) := by
  have := row_of (B₀ := 0.0546) (D := 7841) P18.tie (d64.a2 + 2) (old_of d64_low d64_high (good_low _) (good_high _) d64_fits steps_high
    (.inr ⟨7841, by norm_num, by rw [rho_sq]; norm_num [lowK, source18]⟩)
    (.inr ⟨7841, by norm_num, by rw [rho_sq]; norm_num [highK, source18]⟩))
    45 55 275 67 29 192 (2 ^ 64) 1216 131 (204694 / 2 ^ 20) (by decide +kernel)
  rw [show d64.a2 + 2 = 672 from rfl] at this
  simpa only [Nat.cast_ofNat] using this

theorem p60_fits : FitsF p60 Sign.tab Mix.tab 112000 p60Hi :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem p60_row : Row source18 0.0546 ∞ 1120 (47 / 2 ^ 51) (325 / 2 ^ 65) (119 / 2 ^ 191) (2 ^ 60) (1105 / 1000) (1 / 2 ^ 132) := by
  have := row_of (B₀ := 0.0546) (D := ∞) P18.tie (p60.a2 + 2) (old_of p60_low p60_high (good_low _) (good_high _) p60_fits steps_high
    (.inl (by rw [rho_sq]; norm_num [lowK]))
    (.inl (by rw [rho_sq]; norm_num [highK])))
    47 51 325 65 119 191 (2 ^ 60) 1105 132 (104170 / 2 ^ 20) (by decide +kernel)
  rw [show p60.a2 + 2 = 1120 from rfl] at this
  simpa only [Nat.cast_ofNat] using this

theorem p64_fits : FitsF p64 Sign.tab Mix.tab 112000 p64Hi :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem p64_row : Row source18 0.0546 ∞ 336 (7 / 2 ^ 52) (457 / 2 ^ 69) (59 / 2 ^ 194) (2 ^ 64) (1494 / 1000) (1 / 2 ^ 132) := by
  have := row_of (B₀ := 0.0546) (D := ∞) P18.tie (p64.a2 + 2) (old_of p64_low p64_high (good_low _) (good_high _) p64_fits steps_high
    (.inl (by rw [rho_sq]; norm_num [lowK]))
    (.inl (by rw [rho_sq]; norm_num [highK])))
    7 52 457 69 59 194 (2 ^ 64) 1494 132 (420529 / 2 ^ 20) (by decide +kernel)
  rw [show p64.a2 + 2 = 336 from rfl] at this
  simpa only [Nat.cast_ofNat] using this

theorem w60_fits : FitsF w60 Sign.tab Mix.tab 112000 w60Hi :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem w60_row : Row source18 0.0627 9409 1424 (305 / 2 ^ 54) (459 / 2 ^ 65) (119 / 2 ^ 187) (2 ^ 60) (1071 / 1000) (1 / 2 ^ 128) := by
  have := row_of (B₀ := 0.0627) (D := 9409) P18.tie (w60.a2 + 2) (old_of w60_low w60_high (good_low _) (good_wide _) w60_fits steps_wide
    (.inr ⟨9409, by norm_num, by rw [rho_sq]; norm_num [lowK, source18]⟩)
    (.inr ⟨9409, by norm_num, by rw [rho_sq]; norm_num [wideK, source18]⟩))
    305 54 459 65 119 187 (2 ^ 60) 1071 128 (70957 / 2 ^ 20) (by decide +kernel)
  rw [show w60.a2 + 2 = 1424 from rfl] at this
  simpa only [Nat.cast_ofNat] using this

theorem w64_fits : FitsF w64 Sign.tab Mix.tab 112000 w64Hi :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem w64_row : Row source18 0.0627 9409 480 (217 / 2 ^ 57) (185 / 2 ^ 67) (57 / 2 ^ 192) (2 ^ 64) (1339 / 1000) (1 / 2 ^ 130) := by
  have := row_of (B₀ := 0.0627) (D := 9409) P18.tie (w64.a2 + 2) (old_of w64_low w64_high (good_low _) (good_wide _) w64_fits steps_wide
    (.inr ⟨9409, by norm_num, by rw [rho_sq]; norm_num [lowK, source18]⟩)
    (.inr ⟨9409, by norm_num, by rw [rho_sq]; norm_num [wideK, source18]⟩))
    217 57 185 67 57 192 (2 ^ 64) 1339 130 (305466 / 2 ^ 20) (by decide +kernel)
  rw [show w64.a2 + 2 = 480 from rfl] at this
  simpa only [Nat.cast_ofNat] using this

theorem claim : Claim18 := ⟨d60_row, d64_row, p60_row, p64_row, w60_row, w64_row⟩

end MoulinTracked.Proof.Profile18
