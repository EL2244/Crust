import ExactSeeds.Proof.KeptCells
import Common.Tools.StatDistBind
/-! # The distance for fixed kept polynomials

The kept and the fresh polynomials are independent. So the distance is at most the mean, over the kept polynomials, of the
distance between the views alone. On a finite set of views this distance is a sum of truncated differences of masses. -/
noncomputable section
namespace ExactSeeds.Proof.Kept
open Classical Finset Common Common.Regularity
open scoped BigOperators ENNReal

section General
variable {U V W X Z T : Type} [Fintype U] [Nonempty U] [Fintype W] [Nonempty W] [Fintype X] [Nonempty X] [Fintype Z]
  [Nonempty Z]

/-- The chance of an event under a uniform draw. -/
theorem toReal_mean_ind (E : U → Prop) [DecidablePred E] :
    (mean (unif U) fun u => ind (E u)).toReal = 𝔼 u, if E u then 1 else 0 := by
  rw [mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun _ _ => ind_ne_top _, expect_eq_sum_div_card, card_univ,
    ENNReal.toReal_natCast]
  refine congrArg (· / _) (sum_congr rfl fun u _ => ?_)
  by_cases h : E u <;> simp [ind, h]

theorem toReal_map_unif [DecidableEq V] (f : U → V) (v : V) :
    ((unif U).map f v).toReal = 𝔼 u, if f u = v then 1 else 0 := by
  rw [← mean_ind_eq, mean_map, toReal_mean_ind]

theorem statDist_maps [Fintype V] [DecidableEq V] (f : U → V) (g : W → V) :
    statDist ((unif U).map f) ((unif W).map g) =
      ∑ v, max ((𝔼 w, if g w = v then 1 else 0) - 𝔼 u, if f u = v then 1 else 0) 0 := by
  rw [statDist_comm, statDist_eq_excess, excess, tsum_fintype,
    ENNReal.toReal_sum fun v _ => ENNReal.sub_ne_top (PMF.apply_ne_top _ v)]
  refine sum_congr rfl fun v _ => ?_
  rw [← toReal_map_unif, ← toReal_map_unif]
  generalize (unif U).map f = p
  generalize (unif W).map g = p'
  rcases le_total (p v) (p' v) with l | l
  · rw [ENNReal.toReal_sub_of_le l (p'.apply_ne_top v),
      max_eq_left (sub_nonneg.2 (ENNReal.toReal_mono (p'.apply_ne_top v) l))]
  · rw [tsub_eq_zero_of_le l, max_eq_right (sub_nonpos.2 (ENNReal.toReal_mono (p.apply_ne_top v) l)), ENNReal.toReal_zero]

theorem statDist_bind_unif (f f' : X → PMF T) :
    statDist ((unif X).bind f) ((unif X).bind f') ≤ 𝔼 x, statDist (f x) (f' x) := by
  refine (statDist_bind_le_mean _ f f').trans_eq ?_
  rw [mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top, expect_eq_sum_div_card, card_univ,
    ENNReal.toReal_natCast]
  exact congrArg (· / _) (sum_congr rfl fun x _ => ENNReal.toReal_ofReal (statDist_nonneg _ _))

/-- A draw has two independent parts, and the view holds a function of the first part. -/
theorem statDist_parts (e : X × U ≃ Z) (k : Z → T) (k' : X → T) (hk : ∀ x u, k (e (x, u)) = k' x) (r : Z → V) (g : W → V) :
    statDist ((unif Z).map fun z => (k z, r z)) ((unif Z).bind fun z => (unif W).map fun w => (k z, g w)) ≤
      𝔼 x, statDist ((unif U).map fun u => r (e (x, u))) ((unif W).map g) := by
  have a : ((unif Z).map fun z => (k z, r z)) =
      (unif X).bind fun x => ((unif U).map fun u => r (e (x, u))).map (k' x, ·) := ext_mean fun φ => by
    simp only [mean_map, mean_bind]
    rw [← mean_unif_congr e, mean_unif_prod]
    simp only [hk]
  have b : ((unif Z).bind fun z => (unif W).map fun w => (k z, g w)) =
      (unif X).bind fun x => ((unif W).map g).map (k' x, ·) := ext_mean fun φ => by
    simp only [mean_map, mean_bind]
    rw [← mean_unif_congr e, mean_unif_prod]
    simp only [hk, mean_const]
  rw [a, b]
  exact (statDist_bind_unif _ _).trans (expect_le_expect fun x _ => statDist_map _ _ _)

/-- The chance that a uniform vector shows a given mark at each place. -/
theorem expect_marks {K F C : Type} [Fintype K] [DecidableEq K] [Fintype F] [DecidableEq C] [DecidableEq (K → C)]
    (m : F → C) (v : K → C) :
    (𝔼 w : K → F, if (fun k => m (w k)) = v then 1 else 0 : ℝ) = ∏ k, (#{x | m x = v k} / Fintype.card F : ℝ) := by
  rw [expect_eq_sum_div_card, sum_boole, prod_div_distrib, prod_const, card_univ, card_univ, Fintype.card_fun, Nat.cast_pow,
    ← Nat.cast_prod, ← Fintype.card_piFinset]
  congr 3
  ext w
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
end General

/-- Five ring elements are three and two. -/
def glueE {α : Type} : Vec 3 α × Vec 2 α ≃ Vec 5 α where
  toFun p := glue p.1 p.2
  invFun y := (keptOf y, freshOf y)
  left_inv p := by
    refine Prod.ext (funext fun i => dif_pos i.2) (funext fun i => ?_)
    simp only [freshOf, glue, Nat.add_sub_cancel_left]
    exact dif_neg (by omega)
  right_inv y := by
    funext i
    simp only [glue, keptOf, freshOf]
    split_ifs with h
    · rfl
    · exact congrArg y (Fin.ext (by simp only; omega))

/-- The nonce from its digits. -/
def lift {n : ℕ} (v : Vec n Digit) : Vec n ℤ := fun i => -524287 + (v i).val

theorem nonce_eq (n : ℕ) : nonce n = (unif (Vec n Digit)).map lift := rfl

theorem real_eq {T : Type} (A : Mat) (k : Vec 5 ℤ → T) : ((fun x => (k x.1, lowView x.2)) <$> realDraw A) =
    (unif (Vec 5 Digit)).map fun z => (k (lift z), lowView (A.app (coeff z))) := ext_mean fun φ => by
  simp only [realDraw, nonce_eq, mean_map', mean_map]
  rfl

theorem middle_eq {T : Type} (k : Vec 5 ℤ → T) : ((fun x => (k x.1, lowView x.2)) <$> middleDraw) =
    (unif (Vec 5 Digit)).bind fun z => (unif (Vec 6 Fq)).map fun w => (k (lift z), lowView w) := ext_mean fun φ => by
  simp only [middleDraw, nonce_eq, mean_map', mean_map, mean_bind', mean_bind, mean_pure']

theorem coeff_glue (y : Vec 3 Digit) (u : Vec 2 Digit) : coeff (glue y u) = glue (coeff y) 0 + glue 0 (coeff u) := by
  funext i
  simp only [coeff, glue, Pi.add_apply, Pi.zero_apply]
  split_ifs <;> simp only [add_zero, zero_add]

theorem flat_eq (v : Vec 6 Look) : flat v = 𝔼 w : Vec 6 Fq, if lowView w = v then 1 else 0 := by
  have h := expect_marks look v
  rw [ZMod.card] at h
  exact h.symm

theorem given : Given := fun A => by
  rw [kept, real_eq A keptOf, middle_eq keptOf]
  refine (statDist_parts glueE _ (fun y => lift y) (fun y u => funext fun i => ?_) _ lowView).trans_eq
    (expect_congr rfl fun y _ => ?_)
  · exact congrArg (fun d : Digit => (-524287 + d.val : ℤ)) (dif_pos i.2)
  · rw [statDist_maps, gap]
    refine sum_congr rfl fun v _ => ?_
    rw [flat_eq, mass]
    simp only [glueE, Equiv.coe_fn_mk, coeff_glue, app_add]

end ExactSeeds.Proof.Kept
