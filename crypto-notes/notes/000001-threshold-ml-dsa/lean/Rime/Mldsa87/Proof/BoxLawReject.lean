import Rime.Mldsa87.Proof.BoxGiven
import Rime.Mldsa87.Proof.BoxLawCompare
import Rime.Mldsa87.Proof.BoxLawRank
import Rime.Proof.Box.ManyLawPlan
open Common.Hop Common.Hop.Moment Rime.Mldsa87.Constants
noncomputable section
namespace Rime
namespace Mldsa87
namespace Box
namespace Law
open Classical Finset Function Shared.Games Common
open Rime.Core (xp xp_mono xp_zero xp_pow fig_moment ofReal_le_xp moment_bind_le each_bind each_pmf_map)
open Rime.Core.Many (moment_point set_le prod_one_add)
open Rime.Mldsa87.Constants (wide onCoset centre gaussAt flagLaw ec)
open Rime.Constants (coin after)
open scoped ENNReal
variable {β : Type} {ρ : Row} {A : Mat} {a : ℝ} {h : ℕ} {c : Challenge}
def steps (F : Fin h → PMF Bool) (S : PMF β) : PMF ((Fin h → Bool) × Option β) :=
  (each h F).bind fun f => if ∀ r, f r then S.map fun y => (f, some y) else pure (f, none)
theorem steps_le (ha : 1 < a) {F F' : Fin h → PMF Bool} {S S' : PMF β} {D : ℝ≥0∞} (hs : Hop.moment a S S' 1 ≤ 1 + D) :
    Hop.moment a (steps F S) (steps F' S') 1 ≤ ∏ r, Hop.moment a (F r) (F' r) 1 + (∏ r, F r true ^ a * F' r true ^ (1 - a)) * D := by
  refine (moment_bind ha _ _ _ _ _).trans ((moment_point _ _ (fun _ => true) D fun f => ?_).trans ?_)
  · by_cases hf : ∀ i, f i
    · have : f = fun _ => true := funext fun i => hf i
      rw [if_pos hf, if_pos hf, if_pos this]
      exact (moment_map ha _ _ _ 1).trans hs
    · rw [if_neg hf, if_neg hf]; exact (Core.moment_one ha _).trans le_self_add
  · rw [each_apply, each_apply, prod_mul_distrib, ENNReal.prod_rpow_of_nonneg (by linarith),
      ENNReal.prod_rpow_of_ne_top fun i _ => PMF.apply_ne_top _ _]
    exact add_le_add (moment_each ha h _ _) le_rfl
variable (N : Fin h → Pair) (Y : Fin h → Vec 8 Fq → Prop)
abbrev coset (ρ : Row) (A : Mat) (m : RealPair) (z : Vec 8 Fq × Pair) : PMF Pair := onCoset A (wide 1 ρ.V m) (z.1 - image A z.2)
theorem members {l : Box.Law} (hl : l ≠ .real) (m : Fin h → RealPair) : (each h fun r => member ρ l A (Y r) (m r)) =
    (each h fun r => ahead ρ (Y r)).bind fun z => (each h fun r => coset ρ A (m r) (z r)).map fun x r => (x r, (z r).2) := by
  simp only [member_ahead hl, each_bind, each_pmf_map]
theorem plan_near : planR ρ .near A c N Y = (each h fun r => ahead ρ (Y r)).bind fun z =>
    steps (fun r => (coset ρ A 0 (z r)).bind (flagLaw ρ.Z ρ.L ρ.lnMZ c (N r)))
      ((each h fun r => after (coset ρ A 0 (z r)) (flagLaw ρ.Z ρ.L ρ.lnMZ c (N r)) (· = true)).map fun x => ∑ r, (x r + (z r).2)) := by
  rw [planR, if_pos (.inr rfl), members (l := .near) Y nofun, PMF.bind_bind]
  refine congrArg _ (funext fun z => pmf_ext fun G => ?_)
  have := Core.Late.mean_flags (fun r => coset ρ A 0 (z r)) (fun r => flagLaw ρ.Z ρ.L ρ.lnMZ c (N r))
    fun f o => G (f, o.map fun x => ∑ r, (x r + (z r).2))
  simp only [steps, mean_bind, mean_map]
  refine Eq.trans (mean_congr _ fun x _ => mean_congr _ fun f _ => ?_) (this.trans (mean_congr _ fun f _ => ?_))
  · split_ifs <;> rfl
  · split_ifs
    · simp only [mean_map]; rfl
    · exact (mean_pure ..).symm
theorem plan_ideal : planR ρ .ideal A c N Y = (each h fun r => ahead ρ (Y r)).bind fun z => steps (fun _ => coin (1 / ρ.M))
    ((each h fun r => coset ρ A (centre ρ.L c (N r)) (z r)).map fun x => ∑ r, (x r + (z r).2)) := pmf_ext fun G => by
  rw [planR, if_neg nofun, sumR, if_pos rfl, members (l := .ideal) Y nofun]
  simp only [steps, flag, mean_bind]
  rw [mean_comm]
  refine mean_congr _ fun f _ => ?_
  split_ifs
  · simp only [mean_map, mean_bind]
  · exact (mean_const ..).symm
theorem one_le_ec : 1 ≤ ec := by
  have h₀ : (0 : ℝ) < 2 ^ (-110 : ℤ) := by positivity
  have h₁ : (2 : ℝ) ^ (-110 : ℤ) < 1 := zpow_lt_one_of_neg₀ one_lt_two (by norm_num)
  exact (one_le_div (by unfold eps; linarith)).2 (by unfold eps; linarith)
def release (ρ : Row) (z : ℕ) (a : ℝ) : ℝ := ρ.gamma z * ec ^ (a * ρ.honest z) * Real.exp (ρ.honest z * ρ.fR a) * ρ.fR a
variable {z : ℕ}
theorem release_ge (H : Holds ρ a) (ha : 0 ≤ a) : 0 ≤ release ρ z a ∧ (ρ.t - z ≤ h → h ≤ ρ.honest z →
    (ec ^ a / ρ.M) ^ h * (Real.exp (h * ρ.fR a) * (h * ρ.fR a)) ≤ release ρ z a) := by
  obtain ⟨hM, -, -, hR⟩ := H.signs
  have e := one_le_ec
  have g0 : 0 ≤ ρ.gamma z := Real.iSup_nonneg fun _ => by positivity
  refine ⟨by unfold release; positivity, fun h1 h2 => ?_⟩
  have h3 : (h : ℝ) ≤ ρ.honest z := by exact_mod_cast h2
  have g : (h : ℝ) / ρ.M ^ h ≤ ρ.gamma z := le_ciSup (f := fun h : Finset.Icc (ρ.t - z) (ρ.honest z) =>
    ((h : ℕ) : ℝ) / ρ.M ^ (h : ℕ)) (Set.finite_range _).bddAbove ⟨h, mem_Icc.2 ⟨h1, h2⟩⟩
  have e1 : (ec ^ a) ^ h ≤ ec ^ (a * ρ.honest z) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le e (mul_le_mul_of_nonneg_left h3 ha)
  have e2 : Real.exp (h * ρ.fR a) ≤ Real.exp (ρ.honest z * ρ.fR a) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h3 hR)
  calc _ = h / ρ.M ^ h * (ec ^ a) ^ h * Real.exp (h * ρ.fR a) * ρ.fR a := by rw [div_pow]; ring
    _ ≤ _ := by unfold release; gcongr
theorem add_le_mul_exp {x y r X : ℝ} (u : x ≤ y) (v : 1 ≤ y) (p : 0 ≤ r) (q : X ≤ r) : x + X ≤ y * Real.exp r := by
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp r) (zero_le_one.trans v), mul_le_mul_of_nonneg_right v p]
theorem charges_ideal (H : Holds ρ a) (ha : 1 < a) : Charges ρ z .near .ideal a 0 (ρ.fF a) (ρ.honest z * ρ.fF a + release ρ z a) := by
  obtain ⟨hM, -, hF, hR⟩ := H.signs
  have r0 := (release_ge (h := 0) (z := z) H (by linarith)).1
  have e := one_le_ec
  refine ⟨ha, ⟨le_rfl, hF, by linarith⟩, fun A _ => (Core.moment_one ha _).trans xp_zero.ge, fun A c N Y hA hc hN _ => ?_,
    fun A c S N Y i hA hc h1 h2 hN _ _ _ => plan_of_rank ha ?_⟩
  · show Hop.moment a ((member ρ .near A Y 0).bind fun z => flagLaw ρ.Z ρ.L ρ.lnMZ c N z.1) (coin (1 / ρ.M)) 1 ≤ _
    rw [member_ahead (l := .near) nofun, PMF.bind_bind, ← PMF.bind_const (ahead ρ Y) (coin _)]
    refine (moment_bind_le ha (d := xp (ρ.fF a)) (Core.moment_one ha _) fun w => ?_).trans (one_mul _).le
    rw [PMF.bind_map]
    exact ((fig_moment ..).symm.trans_le (H.step N hN c hc A hA.2 _).1).trans (ofReal_le_xp _)
  rw [plan_near, plan_ideal]
  refine (moment_bind_le ha (d := xp _) (Core.moment_one ha _) fun w => ?_).trans (one_mul _).le
  have s := fun r => H.step _ (hN _ (seat_mem S r)) c hc A hA.2 ((w r).1 - image A (w r).2)
  have p := Core.Many.prod_one_add (fun _ : Fin #S => ρ.fR a) fun _ => ⟨hR, le_rfl⟩
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at p
  refine (steps_le ha (D := .ofReal (Real.exp (#S * ρ.fR a) * (#S * ρ.fR a))) ?_).trans ?_
  · refine (moment_map ha _ _ _ 1).trans ((moment_each ha _ _ _).trans
      ((prod_le_prod' fun r _ => (fig_moment ..).symm.trans_le (s r).2.2.2).trans ?_))
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => add_nonneg zero_le_one hR]
    exact (ENNReal.ofReal_le_ofReal p).trans (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_one.le le_rfl))
  have f₁ := prod_le_prod' (s := univ) (g := fun _ => xp (ρ.fF a)) fun r _ => ((fig_moment ..).symm.trans_le (s r).1).trans (ofReal_le_xp _)
  have f₂ := prod_le_prod' (s := univ) fun r _ => set_le ha hM (y := ec - 1) (by linarith) (by simpa using (s r).2.2.1)
  rw [prod_const, card_univ, Fintype.card_fin] at f₁ f₂
  refine (add_le_add f₁ (mul_le_mul_left f₂ _)).trans ?_
  have M0 : 0 < ρ.M := by linarith
  have q₀ : 0 ≤ ec ^ a / ρ.M := div_nonneg (Real.rpow_nonneg (by linarith) _) M0.le
  have q₁ : 0 ≤ Real.exp (#S * ρ.fR a) * (#S * ρ.fR a) := mul_nonneg (Real.exp_pos _).le (mul_nonneg (Nat.cast_nonneg _) hR)
  rw [xp_pow, add_sub_cancel, ← ENNReal.ofReal_pow q₀, ← ENNReal.ofReal_mul (pow_nonneg q₀ _),
    ← ENNReal.ofReal_add (Real.exp_pos _).le (mul_nonneg (pow_nonneg q₀ _) q₁)]
  have h3 : (#S : ℝ) ≤ ρ.honest z := by exact_mod_cast h2
  exact ENNReal.ofReal_le_ofReal ((add_le_mul_exp (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h3 hF))
    (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hF)) r0 ((release_ge H (by linarith)).2 h1 h2)).trans (Real.exp_add ..).ge)
end Law
theorem rejects (G : Given) : Rejects := fun ρ W C' _ _ _ O B h _ _ _ a ha => by
  refine (Law.compare C' O G.tools (Law.charges_ideal (G.fig.1 ρ h a ha) (by linarith)) B).trans (le_of_eq ?_)
  congr 3; unfold Row.loss Law.release; ring
end Box
end Mldsa87
end Rime
