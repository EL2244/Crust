import Rime.Mldsa87.Proof.ForgeRename
open Common.Hop Common.Reprogram
noncomputable section
namespace Rime.Mldsa87.End
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {β γ : Type}
def verdictAt (D : KeyOnly) (i : In) : PMF Bool :=
  lazy (fun _ => unif Out) ((decide ·) <$> (D i >>= acceptedMsg i)) fun _ => none
theorem judge_law (f D) (x : Mat × Vec 8 Fq) :
    fixed (fun _ => ()) (judge f D x) = (unif Key).bind fun rho => verdictAt D ((rho, x.1), f x.2) := by
  rw [judge, fixed_aside, raise_lower]; rfl
theorem forge_at (key : Mat → PMF (Vec 8 Fq)) (f D) : forge (fun A => (key A).map f) D =
    (((unif Mat).bind fun A => (key A).bind fun t => fixed (fun _ => ()) (judge f D (A, t))) true).toReal := by
  rw [forge_eq, unif_prod, PMF.bind_comm]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (congrArg _ (funext fun A => ?_))
  simp only [judge_law, PMF.bind_map]
  exact PMF.bind_comm ..
theorem hop (χ : PMF Pair) (f D) : forge (fun _ => (unif _).map f) D ≤
    forge (fun A => (χ.map (image A)).map f) D + mlweAt χ (judge f D) := by
  have a : odds (do let A ← sample (unif Mat); judge f D (A, image A (← sample χ))) = forge (fun A => (χ.map (image A)).map f) D := by
    rw [forge_at]; simp only [PMF.bind_map]; rfl
  have b : odds (do judge f D (← sample (unif _))) = forge (fun _ => (unif _).map f) D := by
    rw [forge_at (fun _ => unif _), ← unif_prod fun x : Mat × Vec 8 Fq => fixed (fun _ => ()) (judge f D x)]; rfl
  rw [mlweAt, a, b]
  linarith [neg_abs_le (forge (fun A => (χ.map (image A)).map f) D - forge (fun _ => (unif _).map f) D)]
theorem keys : Keys := fun χ D => by simpa only [PMF.map_id] using hop χ id D

theorem unif_again [Fintype β] [Nonempty β] (h : β → γ) (F : γ → β → PMF Bool) :
    ((unif β).bind fun x => (given (unif β) (h · = h x)).bind (F (h x))) = (unif β).bind fun y => F (h y) y := by
  have ne (x : β) : ∃ y ∈ {y | h y = h x}, y ∈ (unif β).support := ⟨x, rfl, PMF.mem_support_uniformOfFintype _⟩
  have N0 : (Fintype.card β : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have N1 : (Fintype.card β : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  let m (c : γ) : ℝ≥0∞ := ∑' z, {y | h y = c}.indicator (unif β) z
  have m0 (y : β) : m (h y) ≠ 0 := fun e => N0 (by
    have := ENNReal.tsum_eq_zero.1 e y
    rwa [Set.indicator_of_mem (show y ∈ {z | h z = h y} from rfl), PMF.uniformOfFintype_apply] at this)
  have m1 (c : γ) : m c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((ENNReal.tsum_le_tsum fun z => Set.indicator_le_self _ _ z).trans (unif β).tsum_coe.le)
  ext b
  simp only [PMF.bind_apply, given, dif_pos (ne _), PMF.filter_apply, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  have e (x : β) : unif β x * ({z | h z = h x}.indicator (unif β) y * (m (h x))⁻¹ * F (h x) y b) =
      {z | h z = h y}.indicator (unif β) x * ((m (h y))⁻¹ * (unif β y * F (h y) y b)) := by
    by_cases c : h x = h y
    · rw [Set.indicator_of_mem (show y ∈ {z | h z = h x} from c.symm), Set.indicator_of_mem (show x ∈ {z | h z = h y} from c), c]
      ring
    · rw [Set.indicator_of_notMem (show y ∉ {z | h z = h x} from fun d => c d.symm),
        Set.indicator_of_notMem (show x ∉ {z | h z = h y} from c)]
      simp
  rw [tsum_congr e, ENNReal.tsum_mul_right, ← mul_assoc, ENNReal.mul_inv_cancel (m0 y) (m1 _), one_mul]
theorem high_shown (t : Vec 8 Fq) : high (shownHigh t) = high t := funext fun k => by
  have v : (shownHigh t k).val = (high t k).val * 8192 := by
    have := (high t k).2
    rw [shownHigh, show ((high t k).val * 2 ^ 13 : Fq) = ((high t k).val * 8192 : ℕ) by push_cast; norm_num, ZMod.val_natCast_of_lt (by unfold q; omega)]
  generalize high t k = a at v ⊢
  have := a.2
  rw [high_form, v, modpm, Fin.ext_iff, Fin.val_ofNat]
  push_cast
  rw [if_pos (by omega)]; omega
def acceptedAt (a : Key × Mat) (t1 : Vec 8 (Fin 1024)) (r : Bytes × Sig) : P Prop := do
  pure ((← verify call ⟨a.1, a.2, t1⟩ r.1 r.2) ∧ Finset.card {k | r.2.h k} ≤ 75)
theorem accepted_eq (i : In) : acceptedMsg i = acceptedAt i.1 (high i.2) := rfl
theorem filled (D : KeyOnly) : forge (fun _ => unif _) D = forge (fun _ => (unif _).map shownHigh) (fillLow D) := by
  rw [forge_eq, forge_eq]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (congrArg _ (funext fun a => ?_))
  rw [PMF.bind_map]
  refine (unif_again high fun t1 t => lazy (fun _ => unif Out) ((decide ·) <$> (D (a, t) >>= acceptedAt a t1))
    fun _ => none).symm.trans ?_
  refine congrArg _ (funext fun t => ?_)
  simp only [Function.comp, fillLow, accepted_eq, high_shown]
  rfl
theorem hides : Hides := fun χ D => by
  rw [filled]; simpa only [PMF.map_comp, Function.comp_def] using hop χ shownHigh (fillLow D)
end Rime.Mldsa87.End
