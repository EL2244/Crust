import Rime.Estimates.Statement.Grid
noncomputable section
namespace Rime.Estimates.Grid
open Classical Common
open Finset (univ)
open scoped ENNReal
variable {vp1 vp2 : ℕ} {l : List (ℕ × ℕ)} {F F' : ℝ}

theorem mul_inv_64 : (64 : Fq) * (64 : Fq)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one 64 (by norm_num)
theorem inv_mul_64 : (64 : Fq)⁻¹ * 64 = 1 := by rw [mul_comm]; exact mul_inv_64
def shiftBy (c t : Vec 6 Fq) : Vec 6 Fq ≃ Vec 6 Fq where
  toFun b := (64 : Fq)⁻¹ • (b - c) + t
  invFun v := (64 : Fq) • (v - t) + c
  left_inv b := by
    funext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_sub_cancel_right, ← mul_assoc,
      mul_inv_64, one_mul, sub_add_cancel]
  right_inv v := by
    funext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_sub_cancel_right, ← mul_assoc,
      inv_mul_64, one_mul, sub_add_cancel]
theorem unif_equiv {α : Type} [Fintype α] [Nonempty α] (e : α ≃ α) : (unif α).map e = unif α := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun a ha => if_neg fun h => ha (by rw [h, e.symm_apply_apply])]
  simp [PMF.uniformOfFintype_apply]

theorem blinds (vp1 vp2 : ℕ) (l : List (ℕ × ℕ)) : Blinds vp1 vp2 l := by
  intro A
  rw [blind, PMF.bind_bind]
  refine congrArg _ (funext fun s => ?_)
  rw [PMF.bind_map]
  simp only [toHints]
  have e1 : ∀ b : Vec 6 Fq, PMF.map (fun d => (d.1, (64 : Fq)⁻¹ • (b - image A (fun c => ((residue s).1 c).val,
      fun c => ((residue s).2 c).val)) + image A d.2)) (draw vp1 vp2 l (residue s)) = (draw vp1 vp2 l (residue s)).bind
      fun d => PMF.pure (d.1, shiftBy (image A (fun c => ((residue s).1 c).val, fun c => ((residue s).2 c).val))
        (image A d.2) b) := fun b => rfl
  simp only [e1]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun d => ?_)
  set sh := shiftBy (image A (fun c => ((residue s).1 c).val, fun c => ((residue s).2 c).val)) (image A d.2)
  rw [Function.comp_apply]
  calc _ = (unif (Vec 6 Fq)).map ((fun x => (d.1, x)) ∘ sh) := rfl
    _ = ((unif (Vec 6 Fq)).map sh).map (fun x => (d.1, x)) := (PMF.map_comp _ _ _).symm
    _ = _ := by rw [unif_equiv sh]

theorem Covers.mono (h : Covers vp1 vp2 l F) (hF : F ≤ F') : Covers vp1 vp2 l F' := fun A x =>
  (h A x).trans (by gcongr)

theorem bind_le {α β : Type} {p q : PMF α} {c : ℝ≥0∞} (h : ∀ x, p x ≤ c * q x) (f : α → PMF β) (b : β) :
    (p.bind f) b ≤ c * (q.bind f) b := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => by rw [← mul_assoc]; exact mul_le_mul_left (h x) _

theorem both_sides {α X : Type} (a : PMF α) {p q : α → PMF X} (f : α → X → PMF Bool) (hF : 0 ≤ F)
    (h : ∀ A x, p A x ≤ .ofReal F * q A x) (u : ℝ) : ((a.bind fun A => (p A).bind (f A)) true).toReal ≤
      F * (|((a.bind fun A => (q A).bind (f A)) true).toReal - u| + u) := by
  have real : (a.bind fun A => (p A).bind (f A)) true ≤ .ofReal F * (a.bind fun A => (q A).bind (f A)) true := by
    rw [PMF.bind_apply, PMF.bind_apply a, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun A => (mul_le_mul_right (bind_le (h A) (f A) true) (a A)).trans_eq (mul_left_comm ..)
  have r := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)) real
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hF] at r
  exact r.trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.1 (le_abs_self _)) hF)
theorem fixed_draw {α β : Type} (p : PMF α) (k : α → Closed β) :
    fixed (fun _ => ()) (sample p >>= k) = p.bind fun a => fixed (fun _ => ()) (k a) := rfl

theorem Covers.reduces (h : Covers vp1 vp2 l F) (hF : 0 ≤ F) : Reduces vp1 vp2 l F := by
  intro D
  have off (A : Mat) := congrArg (PMF.bind · fun o => fixed (fun _ => ()) (D (A, o))) (blinds vp1 vp2 l A)
  have main := both_sides (unif Mat) (fun A o => fixed (fun _ => ()) (D (A, o))) hF h
    (odds (do let A ← sample (unif Mat); let y ← sample (blind vp1 vp2 l); D (A, y, ← sample (unif _))))
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def] at off main
  simp only [gm, odds, fixed_draw, off] at main ⊢
  exact main
end Rime.Estimates.Grid
