import Ml87.Glaze.Centred.Game.Proof.Generated.PickNoise
import Ml87.Glaze.Centred.Game.Proof.Generated.PickView
import Ml87.Glaze.Centred.Game.Proof.Generated.PickCount
-- A copy of `Glaze.Centred.Game.Proof.Generated.PickTop` at the constants of ML-DSA-87.
/-! # A guess of the deal -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Named
open Finset hiding image
open scoped ENNReal
namespace Pick
section Any
variable {Q α ι : Type} {A : Q → Type} (E : Env Q A)
theorem law_draw (l : PMF α) (f : α → Prog Q A Prop) : E.law (sample l >>= f) True = mean l fun a => E.law (f a) True := by
  rw [E.law_sample_seq]; rfl
/-- A win at the index that the run names is a win at some index. -/
theorem law_named [Fintype ι] (p : Prog Q A α) (at' : α → Option ι) (f : ι → α → Prog Q A Prop) :
    E.law (p >>= fun a => (at' a).elim (pure False) (f · a)) True ≤ ∑ i, E.law (p >>= f i) True := by
  simp only [Env.law_true, mean_lawWith_seq, ← mean_sum]
  refine mean_mono _ fun s _ => mean_mono _ fun a _ => ?_
  cases at' a.1 with
  | none => simp
  | some i => exact single_le_sum (f := fun i => mean (lawWith E.answer (f i a.1) a.2) fun r => ind r.1) (fun _ _ => zero_le) (mem_univ i)
theorem law_below {p p' : Prog Q A Prop} (h : p.Below p') : E.law p True ≤ E.law p' True := by
  simp only [Env.law_true]; exact mean_mono _ fun s _ => h _ _ s
end Any
variable {Γ : Setting} {R : ℕ}
theorem drawing_ratio {ρ : Row} (row : ρ ∈ rows) {k : ℕ} (hk : ρ.m ≤ k) : RatioLe (.ofReal (1 + 2⁻¹ ^ 53)) (drawing (summed ρ k))
    ((drawing (deal ρ)).bind fun x => (total (k - ρ.m) (ownNoise ρ)).map (moved x)) := by
  have e : ((drawing (deal ρ)).bind fun x => (total (k - ρ.m) (ownNoise ρ)).map (moved x)) =
      drawing ((deal ρ).bind fun d => (total (k - ρ.m) (ownNoise ρ)).map (shift d)) := ext_mean fun g => by
    simp only [drawing, mean_bind, mean_bind', mean_pure', mean_map, moved]
    exact mean_congr _ fun _ _ => mean_congr _ fun _ _ => mean_comm ..
  rw [e]
  exact .bind_right _ fun _ _ => (summed_ratio row hk).bind_left _
variable {D : Draws Γ.Δ Γ.R} (test : ℕ → Pair → Prop) (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) (n : Numbers) (Qr : ℕ) (A : Chooser D R)
theorem offered_le : offered test C U n Qr A ≤ (∑ r, mean (draws C R) fun X => (Env.random laws₇).law (readAt test C U n Qr r X A) True).toReal := by
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun r _ => mean_ne_top _ fun _ => PMF.coe_le_one ..) ((law_draw ..).trans_le ?_)
  rw [← mean_sum]
  exact mean_mono _ fun X _ => law_named (Env.random laws₇) ((A fun r => early U.1 C (X r)).serve (offering test C n Qr X) fun _ => none)
    (fun a => a.1.1) fun r a => (signing D).verdict (model₇ D n.Qa n.Qs Qr) test C (X r).2.1 a.1.2 (a.2 r)
theorem shifted_eq [NeZero R] : (signing D).shifted (model₇ D n.Qa n.Qs Qr) test C U (picking test C U n Qr A) =
    (mean (drawing (deal Γ.ρ)) fun x => mean (Common.unif (Fin R)) fun r =>
    mean (draws C R) fun X => mean (total (#Cᶜ - Γ.ρ.m) (ownNoise Γ.ρ)) fun w => (Env.random laws₇).law (guessAt test C U n Qr r w X x A) True).toReal := by
  refine congrArg ENNReal.toReal ((law_draw ..).trans (mean_congr _ fun x _ => (law_draw ..).trans (mean_congr _ fun r _ =>
    (law_draw ..).trans (mean_congr _ fun X _ => (law_draw ..).trans ?_))))
  rw [total, mean_map]
  refine mean_congr _ fun ψ _ => congrArg (Env.law _ · True) ?_
  rw [guessAt, early_moved]
  exact (congrArg (· >>= _) (serve_map ..)).trans (bind_map_left ..)
end Pick
open Pick

theorem picks : Picks := by
  intro Γ D test C U n Qr R _ A row sized h sub cnt
  refine ⟨?_, picking_calls test C n Qr U row sized cnt⟩
  have few : #C ≤ Γ.ρ.T - 1 := U.2 ▸ card_le_card sub
  have hk : Γ.ρ.m ≤ #Cᶜ := by have := rows_sizes _ row; rw [card_compl, Fintype.card_fin, Row.m]; omega
  rw [shifted_eq, ← ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 + 2⁻¹ ^ 53 by norm_num), ← ENNReal.toReal_natCast, ← ENNReal.toReal_mul,
    ← ENNReal.toReal_mul]
  refine (offered_le test C U n Qr A).trans (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))
    (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => PMF.coe_le_one ..)) ?_)
  rw [mean_comm, mean_unif, Fintype.card_fin, mul_assoc, ENNReal.mul_div_cancel (by simpa using NeZero.ne R) (by simp), mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [draws, mean_each_update _ r]
  refine ((drawing_ratio row hk).mean_le _).trans (mul_le_mul_right ?_ _)
  rw [mean_bind]
  refine mean_mono _ fun x _ => ?_
  rw [mean_map, mean_comm]
  exact mean_mono _ fun X _ => mean_mono _ fun w _ => law_below _ (readAt_below test C U n Qr r w X x h A)

end Glaze.Game.Generated
