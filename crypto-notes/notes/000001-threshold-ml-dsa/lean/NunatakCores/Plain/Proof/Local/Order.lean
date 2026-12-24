import NunatakCores.Plain.Statement.Attempt
import NunatakCores.Proof.Local.Order
/-! # The same draws in another order -/
noncomputable section
namespace NunatakCores.Plain
open Classical Finset Function Common Common.KeyOnly NunatakCores.Local
open scoped ENNReal
variable {p : Profile} {w : Widths}

theorem rounding : Rounding := fun p first late U => ext_mean fun φ => by
  simp only [newNonce, Born.again, mean_map, mean_bind, mean_bind', mean_pure']
  rw [mean_comm (unif (Vec 5 (ZMod 8)))]
  refine congrArg _ (funext fun ξ => ?_)
  rw [mean_comm (unif (Vec 5 (ZMod 8)))]
  refine congrArg _ (funext fun ω => ?_)
  refine (mean_unif_equiv (Equiv.addRight fun i => (p.lift late ξ ω i : ZMod 8) - U i) _).symm.trans ?_
  refine congrArg _ (funext fun g => congrArg φ (Prod.ext (funext fun i => ?_) (congrArg (Nonce.mk ξ ω) (funext fun i => ?_))))
  · simp only [arcOf, Nonce.arc, Equiv.coe_addRight, Pi.add_apply]; ring
  · simp only [Equiv.coe_addRight, Pi.add_apply]; ring

namespace Near
/-- The residues that `solved` plants. -/
def planting (A : Mat) (x : Nonce p) (u' : High) (b own : Vec 6 Fq) : Vec 6 Fq :=
  (16 : Fq) • (A.app ((8⁻¹ : Fq) • (x.xi - up x.u)) - b - own) + up u'
theorem mean_solve (σ : Start p) (A : Mat) (m : Pair) (b own : Vec 6 Fq) (φ : Draw p → ℝ≥0∞) :
    mean (σ.solved A m b own) φ = mean σ.born.again fun x => mean (unif High) fun u' =>
      mean (planted σ.named (planting A x u' b own)) fun cores => φ ⟨(x, cores), m, u'⟩ := by
  simp only [Start.solved, mean_bind', mean_pure', planting]
theorem mean_anew (σ : Start p) (φ : Draw p → ℝ≥0∞) :
    mean (σ.fresh >>= onItems w) φ = mean w.masks fun m => mean σ.born.again fun x => mean (unif High) fun u' =>
      mean (unif (Vec 6 Fq)) fun ξ' => mean (planted σ.named ξ') fun cores => φ ⟨(x, cores), m, u'⟩ := by
  simp only [Start.fresh, onItems, mean_bind', mean_pure', ← mean_cores]
  rw [mean_comm w.masks]
  refine congrArg _ (funext fun x => ?_)
  rw [mean_comm]
  exact congrArg _ (funext fun m => mean_comm ..)
/-- The difference of a draw whose residues solve for `d` is `d`. -/
theorem term_iff (A : Mat) (x : Draw p) (d : Vec 6 Fq) :
    x.term A 0 = d ↔ x.xi' = planting A x.items.1 x.dither (image A (x.masks.1, -x.masks.2)) d := by
  have e : x.term A 0 = A.app ((8⁻¹ : Fq) • (x.items.1.xi - up x.items.1.u)) - image A (x.masks.1, -x.masks.2) -
      (16⁻¹ : Fq) • (x.xi' - up x.dither) := by
    simp only [Draw.term, image_neg_mask, smul_sub, app_add, app_sub]; abel
  rw [e, planting]
  constructor
  · rintro rfl
    simp only [sub_sub_cancel, smul_inv16', sub_add_cancel]
  · intro h
    rw [h, add_sub_cancel_right, smul_inv16, sub_sub_cancel]
/-- A value on `[0, 9 (n + 1))` is a value on `[0, 9)` plus nine times a value on `[0, n]`. -/
theorem mean_nine {k : ℕ} (n : ℕ) (φ : Vec k ℤ → ℝ≥0∞) : mean (boxInt k 0 (9 * (n + 1) - 1)) φ =
    mean (boxInt k (-4) 8) fun a => mean (boxInt k 0 n) fun v => φ fun i => a i + (9 * v i + 4) := by
  have h : 9 * (n + 1) - 1 + 1 = (n + 1) * 9 := by omega
  let e : Vec k (Fin (8 + 1)) × Vec k (Fin (n + 1)) ≃ Vec k (Fin (9 * (n + 1) - 1 + 1)) :=
    (Equiv.prodComm _ _).trans (((Equiv.arrowProdEquivProdArrow _ _ _).symm).trans
      (Equiv.piCongrRight fun _ => finProdFinEquiv.trans (finCongr h.symm)))
  simp only [boxInt, mean_map']
  rw [← mean_unif_prod fun x : Vec k (Fin (8 + 1)) × Vec k (Fin (n + 1)) =>
    φ fun i => -4 + ((x.1 i).val : ℤ) + (9 * (0 + ((x.2 i).val : ℤ)) + 4), ← mean_unif_congr e]
  refine congrArg _ (funext fun x => congrArg φ (funext fun i => ?_))
  simp [e, finProdFinEquiv]
  ring
end Near
open Near

theorem behind : Behind := fun p w σ A => ext_mean fun φ => by
  rw [mean_map, mean_anew]
  simp only [mean_map, mean_bind, Start.behind, mean_bind', mean_solve]
  rw [mean_comm (unif (Vec 6 Fq))]
  refine congrArg _ (funext fun m => ?_)
  rw [mean_comm (unif (Vec 6 Fq))]
  refine congrArg _ (funext fun x => ?_)
  rw [mean_comm (unif (Vec 6 Fq))]
  refine congrArg _ (funext fun u' => ?_)
  refine (mean_unif_equiv (turn16 (A.app ((8⁻¹ : Fq) • (x.xi - up x.u)) - image A (m.1, -m.2)) 0 (up u')) _).symm.trans ?_
  refine congrArg _ (funext fun d => ?_)
  have e : turn16 (A.app ((8⁻¹ : Fq) • (x.xi - up x.u)) - image A (m.1, -m.2)) 0 (up u') d =
      planting A x u' (image A (m.1, -m.2)) d := by simp only [turn16, planting, Equiv.coe_fn_mk, add_zero]
  rw [e]
  refine mean_congr _ fun cores hc => ?_
  rw [(term_iff A ⟨(x, cores), m, u'⟩ d).2 (funext fun i => planted_xi hc i)]

theorem probes : Probes := fun p w σ A own => by
  refine ⟨ext_mean fun φ => ?_, ext_mean fun φ => ?_⟩
  · simp only [Widths.mask, Start.behind, Start.probe, mean_map, mean_map', mean_bind, mean_bind', mean_solve]
  · rw [mean_map, mean_anew]
    simp only [mean_bind, Start.probe, mean_solve, mean_const]
    rw [mean_comm (unif (Vec 6 Fq))]
    refine congrArg _ (funext fun x => ?_)
    rw [mean_comm (unif (Vec 6 Fq))]
    refine congrArg _ (funext fun u' => ?_)
    refine Eq.trans ?_ (mean_unif_equiv (turn16 (A.app ((8⁻¹ : Fq) • (x.xi - up x.u))) (-own) (up u')) _)
    refine congrArg _ (funext fun b => ?_)
    have e : turn16 (A.app ((8⁻¹ : Fq) • (x.xi - up x.u))) (-own) (up u') b = planting A x u' b own := by
      simp only [turn16, planting, Equiv.coe_fn_mk, sub_eq_add_neg]
    rw [e]

theorem widens : Widens := fun w n n' h h' => ext_mean fun φ => by
  have neg (ψ : Vec 6 ℤ → ℝ≥0∞) : mean (boxInt 6 (-4) 8) (fun v => ψ (-v)) = mean (boxInt 6 (-4) 8) ψ := by
    simp only [boxInt, mean_map']
    refine (mean_unif_equiv (Equiv.piCongrRight fun _ => Fin.revPerm) _).symm.trans ?_
    refine congrArg _ (funext fun v => congrArg ψ (funext fun i => ?_))
    have := (v i).2
    simp only [Pi.neg_apply, Equiv.piCongrRight_apply, Pi.map_apply, Fin.revPerm_apply, Fin.val_rev]
    omega
  simp only [Widths.mask, Widths.masks, beyond, conv, Stock.key, mean_bind', mean_pure', mean_map', h, h', mean_nine]
  refine congrArg _ (funext fun a => ?_)
  rw [mean_comm (boxInt 5 0 n), ← neg fun b => mean (boxInt 5 0 n) fun v => mean (boxInt 6 0 n') fun v' =>
    φ ((a, b) + (fun i => 9 * v i + 4, fun i => -9 * v' i - 4))]
  refine congrArg _ (funext fun b => congrArg _ (funext fun v => congrArg _ (funext fun v' => congrArg φ (Prod.ext rfl ?_))))
  funext i
  simp only [Prod.snd_add, Pi.add_apply, Pi.neg_apply]; ring
end NunatakCores.Plain
