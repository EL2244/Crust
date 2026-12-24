import Glaze.Game.Proof.RimeKeys.SingleSessions
import Glaze.Game.Proof.RimeKeys.SingleRealizes
import Glaze.Game.Proof.RimeKeys.SingleArgues
import Glaze.Game.Proof.Generated.ShiftTop
import Glaze.Game.Proof.Generated.ShiftEnds
import Glaze.Game.Proof.Generated.ShiftCore
import Glaze.Game.Argument.Main
/-! # Forgery under one shifted key reduces to forgery beside the simulator -/
noncomputable section
namespace Glaze.Game.Generated.Join.On
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Real Generated.On
variable {Γ : Setting} {n : Numbers} (δ : PMF (Deal Γ.ρ)) {test : Pair → Prop} {ok : Deal Γ.ρ → Prop} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ}

theorem movesOn (h : Unweighted Γ.Δ ∧ Checks Γ.Δ test) (clear : ∀ d, ok d → ∀ i ∉ U.1, Clear Γ.Δ test d i) (Z : ℝ) :
    Moves (Γ.test U Z) shift shift (Fine U) (keyedOn δ) (ok ·.1) (2⁻¹ ^ 219) := by
  refine ⟨fun _ _ => rfl, fun a => Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 a.2, ?_, fun a d hd w even pass => ⟨even, fun A i hi => ?_, ?_⟩⟩
  · have m := goodMatrices
    rw [GoodMatrices, Smoothing.Mostly] at m
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ (m.trans (le_of_eq ?_)))
    · rw [mean_unif_prod]
      refine mean_le _ fun r _ => mean_mono _ fun A _ => ind_mono fun bad even => bad ?_
      rwa [one_div, ← inv_pow] at even
    · rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num), one_div, ENNReal.inv_pow]; simp
  · rw [rest_shift h.1]
    exact h.2 _ (clear _ pass i (mem_sdiff.1 hi).2 _ A.1.2.1 A.1.2.2 (mem_sdiff.1 hi).1)
  · obtain ⟨d', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hd
    exact (secret_shift ..).symm
/-- The deals as the forger sees them, beside the keys. -/
def seenOn (U : PieceSet Γ.ρ) : PMF (Deal Γ.ρ × Pair) := (keyedOn δ).map fun d => (⟨update d.1.piece U 0, d.1.estimate⟩, d.2)
theorem toKeyOnly {pass : Deal Γ.ρ → Prop} (j) {A} (fit : Fitting Γ n) (rests : Unweighted Γ.Δ ∧ Checks Γ.Δ test) (R : n.R = 1)
    (clear : ∀ d, pass d → ∀ i ∉ U.1, Clear Γ.Δ test d i) (sub : C ⊆ U.1) (cnt : Stepping n A) :
    on₁ δ pass C n A ≤ n.bound Γ.ρ.m (keyOnlyLate (seenOn δ U) (forger' C n U j A)) := by
  obtain ⟨heavy, cover, near⟩ := Near.near_all fit.chances fit.covers.1 Γ.heavy fun C h e c a b s f =>
    (fit.covers.2 C h e c a b s f).imp fun _ => And.symm
  let t : (Γ.test U n.Z).Team → (Γ.test U n.Z).Entries → Chal → PMF ((Γ.test U n.Z).Toss × ℤ) :=
    (Setting.test { Γ with heavy } U n.Z).tilted
  obtain ⟨meets, rare⟩ := premises (Γ := { Γ with heavy }) (n := n) (U := U) ⟨fit.row, fit.chances, ⟨fit.covers.1, fun C h e c a b s f =>
    ⟨0, fun x => (cover C h e c a b s f x).trans le_self_add, by simp⟩⟩, fit.order⟩ cover
  replace meets : Test.Meets { Γ.test U n.Z with tilted := t } (Fine U) (n.figures Γ.ρ.m) := meets
  have card := card_compl_set U (rows_sizes _ fit.row).1 (rows_sizes _ fit.row).2.1
  have f := Waiting.On.filled δ U n pass A sub
  have s := Waiting.On.sessions δ U n pass A j C fit cnt
  have c (l) := callingLate Γ pass n C U l A fit sub cnt
  have mv := movesOn δ rests clear n.Z
  have w := forgesLate (Γ.test U n.Z) shift shift t n.spill _ (Fine U) (n.figures Γ.ρ.m) n.counts (keyedOn δ) (pass ·.1) _ n.calls n.moves meets
    fit.covers.1 (fun _ _ _ _ => near ..) fit.order.2.2 mv (c j).1
  have e (l) := failsLate (Γ.test U n.Z) shift shift t _ (Fine U) (n.figures Γ.ρ.m) n.counts (keyedOn δ) (pass ·.1) _ _ n.calls n.moves n.fail
    meets mv (c l).1 fit.chances.ranges.2.2.1 rare
  have sum := (sum_le_sum fun l (_ : l ∈ U.1ᶜ) => e l)
  rw [sum_const, card, nsmul_eq_mul] at sum
  rw [← keyOnlyLate_congr _ fun o a key => ((c j).2 o a key).1] at w
  have a0 : n.α ≠ 0 := by have := fit.order.1; positivity
  have pw : exp (n.α * n.price Γ.ρ.m) ^ ((n.Qs : ℝ) / n.α) = exp (n.Qs * n.price Γ.ρ.m) := by
    rw [← exp_mul]; congr 1; field_simp
  simp only [Numbers.figures, Numbers.counts, pw] at w sum
  simp only [Numbers.bound, Numbers.small, Numbers.figures, Numbers.counts, seenOn, R, mul_one] at *
  nlinarith [w, sum, s, f]
/-- All layers, with the calls of the forger and its form. -/
theorem layers (Qr j) {A} (fit : Fitting Γ n.extracted.realized) (rot : Γ.R.NearHaar) (rests : Unweighted Γ.Δ ∧ Checks Γ.Δ test) (R : n.R = 1)
    (clear : ∀ d, ok d → ∀ i ∉ U.1, Clear Γ.Δ test d i) (sub : C ⊆ U.1) (cnt : Moving n.q n.qM A) :
    on₃ δ ok C n Qr A ≤ proofLoss n Γ.ρ.N + poolLoss n.extracted Qr Γ.ρ.N +
      n.extracted.realized.bound Γ.ρ.m (keyOnlyLate (seenOn δ U) (solver' C n Qr U j A)) ∧
    ∃ A', ∀ o a key, (solver' C n Qr U j A o a key).Same (forgerLate (Γ.test U n.extracted.realized.Z) shift n.extracted.realized.counts A' o a key) ∧
      Law.Calls (fun _ => true) (solver' C n Qr U j A o a key) (n.extracted.realized.calls + (64 * (n.L + 1) + 2) * n.Qa) := by
  obtain ⟨hN, hK⟩ := Hybrid.Count.rows_le fit.row
  have a₃ := Arguing.On.argues δ C Qr ok A lemmaP n fit.row (nearHaarTame _ rot) cnt
  have c₃ := Arguing.extracting'_counts C Qr hN hK cnt
  have a₂ := Pooled.On.realizes δ ok C Qr n.extracted _ fit.row (Hybrid.few_of fit.row sub) c₃
  have c₂ := Pooled.counts_late C Qr fit.row c₃
  have a₁ := toKeyOnly δ j fit rests R clear sub c₂
  replace a₁ : on₁ δ ok C n.extracted (realize' C n.extracted Qr (extracting' C n Qr A)) ≤
    n.extracted.realized.bound Γ.ρ.m (keyOnlyLate (seenOn δ U) (solver' C n Qr U j A)) := a₁
  have e : on₂ δ ok C n Qr (extracting' C n Qr A) = on₂ δ ok C n.extracted Qr (extracting' C n Qr A) := rfl
  exact ⟨by linarith, _, (callingLate Γ ok _ C U j _ fit sub c₂).2⟩

end Glaze.Game.Generated.Join.On
