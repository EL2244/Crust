import Ml87.Glaze.Centred.Proof.Dealt.Tools
import Ml87.Glaze.Centred.Game.Proof.Whole
import Ml87.Glaze.Groups.Statement.Whole
import Ml87.Glaze.Groups.Statement.Ripple
-- A copy of `Ml87.Glaze.Joined.Proof.Whole.Boarded` for keys on small groups.
/-! # The layers from the board down give the bound -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Real Finset

theorem rate_ge {β : Type} {p : PMF β} {s : Set β} {R : ℝ} (e : (p.toOuterMeasure s).toReal * R = 1) : 1 ≤ R := by
  have le : (p.toOuterMeasure s).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    rw [ENNReal.ofReal_one, PMF.toOuterMeasure_apply]
    exact (ENNReal.tsum_le_tsum fun x => Set.indicator_le_self _ _ x).trans_eq (PMF.tsum_coe _))
  by_contra! c
  have ge := ENNReal.toReal_nonneg (a := p.toOuterMeasure s)
  rcases ge.eq_or_lt with z | z
  · rw [← z, zero_mul] at e; exact zero_ne_one e
  · linarith [mul_lt_mul_of_pos_left c z]
theorem OnLines.narrow {Γ : Setting} (h : Γ.OnLines) : 0 < Γ.ρ.T ∧ Γ.ρ.m ≤ 9 ∧ Γ.ρ.N ≤ 25 :=
  (by decide +kernel : ∀ L ∈ lines, 0 < L.T ∧ L.m ≤ 9 ∧ L.N ≤ 25) _ (h.2 0)
theorem few_of {ρ : Row} (row : ρ ∈ keys) {C : Finset (Party ρ)} {U : PieceSet ρ} (sub : C ⊆ U.1) : #C < ρ.T := by
  have := card_le_card sub
  have := (by decide +kernel : ∀ ρ ∈ keys, 0 < ρ.T) _ row
  have := U.2; omega
theorem Setting.Specified.fits {Γ : Setting} {n n' : Numbers} (sp : Γ.Specified n) (hF : Figured) (hR : Rippled)
    (same : n'.R = n.R ∧ n'.Z = n.Z ∧ n'.tail = n.tail ∧ n'.fail = n.fail ∧ n'.rare = n.rare ∧ n'.α = n.α ∧ n'.L = n.L ∧ n'.spill = n.spill) : Γ.Fits n' := by
  obtain ⟨z, t, f, r, α, l⟩ := sp.figures
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩ := same
  refine ⟨sp.lines, e₁ ▸ sp.dealer, fun s => ?_, e₂ ▸ e₈ ▸ sp.covers, ?_⟩
  · rw [e₂, e₃, e₄, e₅, z, t, f, r]; exact ⟨hF _ sp.rotation _ (sp.lines.2 s), hR _ (sp.lines.2 s)⟩
  · rw [e₅, e₆, e₇, r, α, l]; norm_num
theorem boarded_of (hI : Ideally) (hC : RecastCounts) (hP : Realizes) (hK : ToKeyOnly) (hN : ForgerCounts) (hF : Figured) (hR : Rippled) (hB : Reading) (hE : Ends) :
    Boarded := by
  intro Γ n C U j A sp sub cnt cap B
  have fit : Γ.Fits n.realized := sp.fits hF hR ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨z, t, f, r, α, l⟩ := sp.figures
  have nar := OnLines.narrow sp.lines
  have tests : Γ.Tests C n.Qa n.tests := fun S s h => (hC.2 Γ C n.Qa sp.lines S s h).trans (Nat.mul_le_mul_right _ (le_max_right ..))
  have a₃ := hI Γ _ C n n.tests A tests
  obtain ⟨a₂, c₂⟩ := hP Γ idealTest C n (recast A) sp.lines sp.dealer (few_of sp.lines.1 sub) (hC.1 _ _ _ _ _ _ cnt)
  have a₁ := hK Γ n.realized C U j _ fit sub c₂
  have one := rate_ge sp.dealer.rate
  have caps : n.realized.AtCaps := ⟨⟨z, t, f, by rw [show n.realized.rare = _ from r]; positivity, by rw [show n.realized.rare = _ from r]; norm_num⟩,
    ⟨α, l, one, (sp.covers 0).1⟩, sp.caps.1, sp.caps.2, cap⟩
  have rd := hB n.realized caps Γ.ρ.m nar.2.1 _ (keyOnly_nonneg (shownDeal U) B)
  have up := hE _ sp.lines.1 U B
  have R0 : (0 : ℝ) ≤ 2 ^ (0.52 : ℝ) * n.R := mul_nonneg (by positivity) (zero_le_one.trans one)
  have mx := mul_le_mul_of_nonneg_left (max_le_max_left (2⁻¹ ^ 192 : ℝ)
    (add_le_add_left (add_le_add_left up (n.Qa * n.spill)) (((n.realized.calls : ℝ) + 2 ^ 114) ^ 2 / 2 ^ 513))) R0
  refine ⟨a₃.trans ((add_comm ..).trans_le (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) _)), fun o k => ?_⟩
  · exact (a₂.trans (add_le_add_left (a₁.trans (rd.trans (add_le_add_right mx _))) _)).trans_eq (by simp only [Numbers.realized]; ring)
  · refine Law.calls_mono (hN Γ n.realized C U j _ fit sub c₂ o k) (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
    rw [show n.realized.L = _ from l]; norm_num

end Glaze.Game.Joined
