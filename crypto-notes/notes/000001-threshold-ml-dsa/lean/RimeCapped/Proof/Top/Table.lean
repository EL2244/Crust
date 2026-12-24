import RimeCapped.Statement.Lemmas
import Common.Tools.OracleTable
import Common.Tools.ChallengeLaw
import Rime.Proof.Figures.Even
/-! # The values of H at inputs of 48 bytes, drawn first -/
noncomputable section
namespace RimeCapped.Outer
open Classical Finset Function Common
open scoped ENNReal
set_option linter.constructorNameAsVariable false
variable {α β : Type}

theorem law_draw (l : PMF β) (f : β → P α) (T : Bytes → Option Out) : law (sample l >>= f) T = l.bind fun a => law (f a) T := rfl
theorem bind_true (l : PMF β) (f : β → PMF Prop) : l.bind f True = mean l fun a => f a True := PMF.bind_apply ..
theorem law_draw_true (l : PMF β) (f : β → P Prop) (T : Bytes → Option Out) :
    law (sample l >>= f) T True = mean l fun a => law (f a) T True := bind_true ..
theorem law_true (p : P Prop) (T : Bytes → Option Out) :
    law p T True = mean (lawWith (ro fun _ => unif Out) p T) fun r => ind r.1 := by
  rw [law_eq_lazy, lazy_eq_lawWith, ← mean_ind_true, mean_map]; rfl
theorem law_and (E : Prop) (p : P Prop) (T : Bytes → Option Out) :
    law (p >>= fun r => pure (E ∧ r)) T True = ind E * law p T True := by
  rw [law_true, law_true, mean_lawWith_seq, ← mean_mul]
  exact mean_congr _ fun r _ => by rw [mean_lawWith_pure, ind_and]
theorem law_le_one (p : P Prop) (T : Bytes → Option Out) : law p T True ≤ 1 := PMF.coe_le_one _ _
theorem ofReal_odds (p : P Prop) (T : Bytes → Option Out) : ENNReal.ofReal (odds p T) = law p T True :=
  ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)

theorem mean_redraw {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K] [Nonempty K] (i : ι) (G : (ι → K) → ℝ≥0∞) :
    mean (unif (ι → K)) G = mean (unif K) fun o => mean (unif (ι → K)) fun g => G (update g i o) := by
  let e : K × (ι → K) ≃ K × (ι → K) := Involutive.toPerm (fun u => (u.2 i, update u.2 i u.1)) fun u => by simp
  have := mean_unif_equiv e fun u => G u.2
  rw [mean_unif_prod, mean_unif_prod] at this
  exact (mean_const ..).symm.trans this.symm

/-- The seed that an input of 48 bytes names. -/
def seedOf (y : Bytes) : Seed := fun i => y.getD i 0
theorem seedOf_inj {y y' : Bytes} (h : y.length = 48) (h' : y'.length = 48) (e : seedOf y = seedOf y') : y = y' := by
  refine List.ext_getElem (h.trans h'.symm) fun i hi hi' => ?_
  have := congrFun e ⟨i, h ▸ hi⟩
  simpa [seedOf, List.getD_eq_getElem?_getD, hi, hi'] using this
/-- The table T, filled from g at the inputs of 48 bytes that it lacks. -/
def fill (T : Bytes → Option Out) (g : Seed → Out) (y : Bytes) : Option Out := (T y).elim (preload g y) some
theorem fill_update (T : Bytes → Option Out) (g : Seed → Out) (x : Bytes) (o : Out) :
    fill (update T x (some o)) g = update (fill T g) x (some o) := by
  funext y
  by_cases h : y = x
  · subst h; simp [fill]
  · simp [fill, update_of_ne h]
theorem fill_redraw {T : Bytes → Option Out} {x : Bytes} (hx : T x = none) (h : x.length = 48) (g : Seed → Out) (o : Out) :
    fill T (update g (seedOf x) o) = fill (update T x (some o)) g := by
  funext y
  by_cases e : y = x
  · subst e
    simp only [fill, hx, update_self, Option.elim, preload, h, if_true]
    exact congrArg some (update_self (seedOf y) o g)
  · simp only [fill, update_of_ne e, preload]
    split_ifs with hy
    · rw [show (fun i : Fin 48 => y.getD i 0) = seedOf y from rfl, update_of_ne fun e' => e (seedOf_inj hy h e')]
    · rfl

theorem mean_law_fill (p : P α) (φ : α → ℝ≥0∞) : ∀ T, mean (law p T) φ = mean (unif (Seed → Out)) fun g => mean (law p (fill T g)) φ := by
  induction p with
  | ret a => intro T; simp only [law, mean_pure, mean_const]
  | draw l k ih => intro T; simp only [law, mean_bind]; rw [mean_comm]; exact congrArg _ (funext fun b => ih b T)
  | ask x k ih =>
    intro T
    cases hx : T x with
    | some o =>
      have e (g) : fill T g x = some o := by simp only [fill, hx, Option.elim]
      simp only [law, hx, e]; exact ih o T
    | none =>
      by_cases h : x.length = 48
      · have e (g) : fill T g x = some (g (seedOf x)) := by simp only [fill, hx, Option.elim, preload, h, if_true]; rfl
        simp only [law, hx, e, mean_bind]
        rw [mean_redraw (seedOf x)]
        refine congrArg _ (funext fun o => (ih o _).trans (congrArg _ (funext fun g => ?_)))
        rw [update_self, fill_redraw hx h]
      · have e (g) : fill T g x = none := by simp only [fill, hx, Option.elim, preload, h, if_false]
        simp only [law, hx, e, mean_bind]
        rw [mean_comm]
        exact congrArg _ (funext fun o => (ih o _).trans (by simp only [fill_update]))
/-- The chance from the empty table is the mean over g of the chance from the table that holds g. -/
theorem law_preload (p : P Prop) : law p (fun _ => none) True = mean (unif (Seed → Out)) fun g => law p (preload g) True := by
  simp only [← mean_ind_true]
  exact mean_law_fill p ind _

theorem weight_of_mem {c : Challenge} (hc : c ∈ Ball) : #{k | c k ≠ 0} = 49 := by
  rw [Challenge.ball_eq, Challenge.mem_ball, Challenge.weight] at hc; exact hc.2
attribute [local irreducible] Ball sampleInBall in
theorem few_unbalanced : mean (unif (Seed → Out)) (fun g => ind ¬ Balanced g) ≤ .ofReal (1 / 2 ^ 250) := by
  have h := Rime.Constants.fewUneven
  unfold Rime.Constants.FewUneven Rime.Constants.chance at h
  rw [← mean_ind] at h
  refine le_trans (le_trans ?_ h) (le_of_eq ?_)
  · refine mean_ind_mono _ fun g _ hg e => hg fun c hc => ?_
    refine (e.1 c (weight_of_mem hc)).trans (le_of_eq ?_)
    rw [card_Ball, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, zpow_neg, one_div]; rfl
  · unfold Rime.Constants.deltaE; norm_num
end RimeCapped.Outer
