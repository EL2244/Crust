import CorrelatedParts.Proof.Rows
/-! # Key-only forgery under a dealt key -/
noncomputable section
namespace CorrelatedParts.Proof
open Classical Common JointTest Real
open Finset hiding image
open Pingo.Ramp (frac int)
open Pingo.Game.Ramp
open scoped ENNReal

theorem mean_first {β : Type} {p : PMF β} {P : PMF (Option β)} {k k' : ℝ≥0∞} {ok : β → Prop} (h : ∀ x, k * P (some x) ≤ k' * if ok x then p x else 0)
    (g : β → ℝ≥0∞) : k * mean P (·.elim 0 g) ≤ k' * mean p g := by
  rw [mean, mean, ← (Option.some_injective β).tsum_eq (f := fun o => P o * o.elim 0 g) fun o ho => by
    cases o
    · simp at ho
    · exact ⟨_, rfl⟩, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_left ((h x).trans (mul_le_mul_right (by split_ifs <;> simp) _)) _
theorem keyOnly : KeyOnly := by
  intro r hr H F hH bound
  obtain ⟨-, n, -, -, -, -, -, K, -, emb, -⟩ := rowsFit.2 r hr
  have hc : #Hᶜ = r.f := by have := count H; omega
  rw [← hH, ← hc] at K
  rw [← hH] at emb
  have pr (p : Common.P Prop) : World.rom.env.Pr p = (chance p).toReal := World.rom_pr p
  let G (a : Rho × Mat) (x : Fin r.N → Pair) := chance (accepting F (outside H x, frac (∑ i, x i)) a (image a.2 (int (∑ i, x i))))
  have swap (f : Rho × Mat → ℝ≥0∞) : mean (Common.unif (Rho × Mat)) f = mean (Common.unif Mat) fun A => mean (Common.unif Rho) fun s => f (s, A) := by
    rw [mean_unif_prod, mean_comm]
  have all (x : Fin r.N → Pair) : ∑ i ∈ H, x i + ∑ i, outside H x i = ∑ i, x i := sum_outside (subset_univ H) x
  have e1 : chance ((forger r F).play H r.common r.own) = mean (Common.unif (Rho × Mat)) fun a => mean (deal r.N r.common r.own) (G a) := by
    rw [swap]
    refine (chance_sample ..).trans (congrArg _ (funext fun A => (chance_sample ..).trans ((congrArg _ (funext fun x => ?_)).trans (mean_comm ..))))
    refine (chance_sample ..).trans (congrArg _ (funext fun s => ?_))
    simp only [← all x]; rfl
  have e2 : forges r H F = (mean (Common.unif (Rho × Mat)) fun a => mean (first (deal r.N r.common r.own) r.Kept 32) (·.elim 0 (G a))).toReal := by
    refine congrArg ENNReal.toReal ((chance_sample ..).trans (congrArg _ (funext fun a => (chance_sample ..).trans (congrArg _ (funext fun d => ?_)))))
    cases d
    · exact PMF.pure_apply_of_ne _ _ (by simp)
    · rfl
  set known := (deal r.N r.common r.own).map fun x => (outside H x, frac (∑ i, x i))
  have e3 : World.rom.env.Pr (do (forger r F).ideal H r.common r.own (← sample (Common.unif _)) (← sample (Common.unif _))) ≤
      World.rom.stmsis65 (solving known F) := by
    have e := (JointTest.Proof.ends _ F).1 ((deal r.N r.common r.own).map fun x => ((outside H x, frac (∑ i, x i)), (0 : Pair)))
    rw [PMF.map_comp, decides] at e
    have cancel {x y z : ℝ} (h : x ≤ x - y + z) : y ≤ z := by linarith
    refine le_of_eq_of_le ((pr _).trans (congrArg ENNReal.toReal ?_)) (cancel e)
    let c (A : Mat) (s : Rho) (x : Fin r.N → Pair) (t : Vec 6 Fq) := chance (accepting F (outside H x, frac (∑ i, x i)) (s, A) t)
    have l (A t) : chance ((forger r F).ideal H r.common r.own A t) = mean (deal r.N r.common r.own) fun x => mean (Common.unif Rho) fun s => c A s x t :=
      (chance_sample ..).trans (congrArg _ (funext fun x => (chance_sample ..).trans (congrArg _ (funext fun s => by simp only [c, ← all x]; rfl))))
    refine Eq.trans ?_ (chance_sample ..).symm
    rw [swap]
    refine (chance_sample ..).trans (congrArg _ (funext fun A => (chance_sample ..).trans ?_))
    simp only [l]
    refine Eq.trans ?_ (congrArg _ (funext fun s => ((chance_sample ..).trans ((mean_map ..).trans (congrArg _ (funext fun x => chance_sample ..)))).symm))
    exact (mean_comm ..).trans ((congrArg _ (funext fun x => mean_comm ..)).trans (mean_comm ..))
  have main : (mean (Common.unif (Rho × Mat)) fun a => mean (deal r.N r.common r.own) (G a)).toReal ≤ bound := by
    have h := (embeds r.N H r.common r.own widths _ _ World.rom.env (forger r F) K).1
    refine ((congrArg ENNReal.toReal e1).symm.trans (pr _).symm).trans_le (h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.2 emb.le) (by norm_num)) (add_le_add le_rfl e3)
      (add_nonneg (abs_nonneg _) (Env.pr_nonneg ..)) (by positivity)))
  have top : (mean (Common.unif (Rho × Mat)) fun a => mean (deal r.N r.common r.own) (G a)) ≠ ⊤ :=
    mean_ne_top _ fun a => mean_le_one _ fun x => chance_le _
  have both {k k' : ℝ≥0∞} (t : k' ≠ ⊤) (h : ∀ x, k * first (deal r.N r.common r.own) r.Kept 32 (some x) ≤ k' * if r.Kept x then deal r.N r.common r.own x else 0) :
      k.toReal * forges r H F ≤ k'.toReal * bound := by
    rw [e2, ← ENNReal.toReal_mul]
    refine le_trans (ENNReal.toReal_mono (ENNReal.mul_ne_top t top) ?_) ((ENNReal.toReal_mul ..).trans_le (mul_le_mul_of_nonneg_left main ENNReal.toReal_nonneg))
    rw [← mean_mul, ← mean_mul]
    exact mean_mono _ fun a _ => mean_first h _
  exact ⟨by simpa [Row.π] using both (k' := 1) ENNReal.one_ne_top fun x => (redraw _ _ _ 32 x).1.trans_eq (one_mul _).symm,
    by simpa using both (k := 1) (k' := 32) (by simp) fun x => (one_mul _).trans_le (by simpa using (redraw _ _ _ 32 x).2)⟩
end CorrelatedParts.Proof
