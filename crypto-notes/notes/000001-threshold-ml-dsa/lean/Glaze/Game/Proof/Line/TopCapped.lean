import Glaze.Game.Proof.Line.BitsTop
import Glaze.Game.Proof.Capped.Ends
import Glaze.Game.Statement.LineCapped
/-! # The bounds with the cap -/
noncomputable section
set_option exponentiation.threshold 600
namespace Glaze.Game.Line
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine

theorem capped_le (adv : Capped.Advantages) (fig : Capped.Figures) {Γ : Setting} {Qa Qs q qM : ℕ} (a : Qa ≤ 2 ^ 72) (C Qr) (U : PieceSet Γ.ρ) (j A) :
    hardness U (solver C (.proved Qa Qs q qM) Qr U j A) ≤ hardness U (Capped.solver 36 C (.proved Qa Qs q qM) Qr U j A) + 2⁻¹ ^ 210 := by
  have h := (abs_le.1 (adv Γ 36 C (.proved Qa Qs q qM) Qr U j A (by simp only [Numbers.proved]; norm_num)).1).1
  have f := (fig (.proved Qa Qs q qM) rfl a).2
  have : (3.001 * 2⁻¹ ^ 212 : ℝ) ≤ 2⁻¹ ^ 210 := by norm_num
  linarith
attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Law.Calls All.unseeded Draws.recast hardness engineAdvantages solver Capped.solver in
theorem withCap {E : Cost.Library} {ρ : Row} {M : Cost.Code} (all : Serving E ρ M) : WithCap E ρ M := fun L Qa Qs q qM a b cap => by
  have adv := Capped.advantages; have fig := Capped.figures; have same := Capped.sameCalls
  have hZ : 1 ≤ (Numbers.proved Qa Qs q qM).Z := by simp only [Numbers.proved]; norm_num
  obtain ⟨-, coins', -, -, printed, numbers⟩ := all L Qa Qs q qM a b cap
  refine ⟨fun C Qr U j A sub cnt => ⟨(coins' C Qr U j A sub cnt).1.trans ?_, fun o k => same _ 36 C _ Qr U j A hZ o k _ ((coins' C Qr U j A sub cnt).2 o k)⟩,
    fun P oneKey C R Qr Φ r U j A m q' meets sub hB hA tot hQr hr hm hq tag =>
      ⟨(numbers P oneKey C R Qr Φ r U j A m q' meets sub hB hA tot hQr hr hm hq tag).trans ?_,
        fun o k => same _ 36 C _ Qr U j _ hZ o k _ ((printed P oneKey C R Qr Φ r U j A m q' meets sub hB hA).2 o k)⟩⟩
  · exact Capped.inPrint_mono _ (by simp only [Numbers.proved]; norm_num) Qr (capped_le adv fig a C Qr U j A)
  · have := capped_le adv fig (Qs := Qs) (q := q) (qM := qM) a C Qr U j (P.draws.recast (All.unseeded C (OnWire.reduce r A)))
    refine add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (max_le_max_left _ ?_) (by positivity)) (by norm_num)) _
    linarith
theorem closesCapped : ClosesCapped := fun _ hρ M s => ⟨fun L K n C U j A o k =>
  Capped.only_imp (fun _ h w e r hr => let ⟨a, b, c, d⟩ := h w e; (s.1.2 _ _ _ _ a b c d r hr).2)
    ((Capped.atMost (coded coins _ L M) K n C U j A o k).2 hρ), withCap (serving hρ s.2.2)⟩
theorem bitsCapped : BitsCapped := fun ρ hρ => let ⟨_, M, _, t, _, _, s⟩ := onFairBits ρ hρ
  ⟨M, t, fun L K n C U j A o k => Capped.only_imp (fun _ h w e r hr => let ⟨a, b, c, d⟩ := h w e; (t.2 _ _ _ _ a b c d r hr).2)
    ((Capped.atMost (coded bits ρ L M) K n C U j A o k).2 hρ), withCap s⟩

end Glaze.Game.Line
