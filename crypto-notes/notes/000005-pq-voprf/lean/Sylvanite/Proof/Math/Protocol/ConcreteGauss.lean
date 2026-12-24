import Sylvanite.Spec.Math.Protocol.ConcreteGauss
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Sample.Total
import Sylvanite.Proof.Math.Privacy.Ideal
import Sylvanite.Proof.Math.Renyi.Loss
/-! The Gaussian samplers of the concrete suite against the ideal laws. -/
namespace Sylvanite.Consts

open scoped ENNReal
open Privacy Spec.Sample Sample

variable {P : Params} (C : Consts P)

variable {C} {lad : Ladder}

theorem GaussFits.size {n : ℕ} (h : C.GaussFits lad n) : n * (lad.length + 1) ≤ 2 ^ 17 := by
  have := h.ok; simp only [gaussOk, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.2

theorem gaussL_law {n : ℕ} (h : C.GaussFits lad n) :
    (Strm.law C.B fun s => toFn n (C.gaussL lad n s)) =
      (words (gaussWords lad n)).map fun c => toFn n (gauss lad n c) :=
  Strm.law_take h.fits fun c => toFn n (gauss lad n c)

theorem gaussL_close {n : ℕ} (h : C.GaussFits lad n) :
    Close (gaussUnits lad n / 2 ^ 116) (Strm.law C.B fun s => toFn n (C.gaussL lad n s))
      (dGaussVec (fun _ => width lad) 0) :=
  gaussL_law h ▸ gauss_units h.ok le_rfl

theorem gaussL_dom {n : ℕ} (h : C.GaussFits lad n) :
    Dom (1 + (n * (lad.length + 1) : ℕ) / 2 ^ 116) (overflow (gaussUnits lad n))
      (Strm.law C.B fun s => toFn n (C.gaussL lad n s)) (dGaussVec (fun _ => width lad) 0) :=
  gaussL_law h ▸ gauss_dom h.lad_ok h.size le_rfl

/-- Renumbering the coordinates of a spherical Gaussian. -/
theorem dGaussVec_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) {s : ℝ} (hs : 0 < s) :
    (dGaussVec (fun _ : κ => s) 0).map (fun x i => x (e i)) = dGaussVec (fun _ : ι => s) 0 := by
  ext y
  have := map_equiv_apply (dGaussVec (fun _ : κ => s) 0) (e.symm.arrowCongr (Equiv.refl ℤ)) y
  refine Eq.trans this ?_
  rw [dGaussVec_apply_prod fun _ => hs, dGaussVec_apply_prod fun _ => hs, ← e.prod_comp]
  simp

theorem gaussV_close {r : ℕ} (h : C.GaussFits lad (r * P.N)) :
    Close (gaussUnits lad (r * P.N) / 2 ^ 116) (Strm.law C.B (C.gaussV lad r))
      (gaussOn (coordV (Fin r) P.N) fun _ => width lad) := by
  have := ((gaussL_close h).map fun x p => x (finProdFinEquiv p)).map (coordV (Fin r) P.N).symm
  rw [dGaussVec_reindex _ (width_pos h.lad_ok), PMF.map_comp, PMF.map_comp] at this
  refine (Close.of_eq (ε := 0) (congrArg (PMF.map · _) ?_)).trans this |>.mono (zero_add _).le
  funext s i
  simp only [gaussV, elt, Function.comp, coordV, toFn, gaussL, AddEquiv.symm_mk, AddEquiv.coe_mk,
    Equiv.coe_fn_symm_mk, finProdFinEquiv_apply_val]
  congr 1; funext j; congr 1; ring

/-- One Gaussian vector per ciphertext. -/
theorem gaussVs_close {r : ℕ} (h : C.GaussFits lad (r * P.N)) :
    Close (P.G * gaussUnits lad (r * P.N) / 2 ^ 116)
      (piPMF fun _ : Fin P.G => Strm.law C.B (C.gaussV lad r))
      (gaussOn (coeffs P (Fin r)) fun _ => width lad) := by
  have e := gaussOn_pi (κ := Fin P.G) (coordV (Fin r) P.N) (s := fun _ _ => width lad)
    fun _ _ => width_pos h.lad_ok
  have := Close.piPMF fun _ : Fin P.G => gaussV_close h
  rw [← e] at this
  simpa [mul_div_assoc, coeffs] using this

variable (N : Proofs P C.hashes)

theorem Dw_close (h : C.GaussFits C.ladW (P.m * P.N)) :
    Close (P.G * gaussUnits C.ladW (P.m * P.N) / 2 ^ 116) (C.suite N).Dw
      (gaussOn (coeffs P _) fun _ => width C.ladW) := gaussVs_close h

theorem Dr_close (h : C.GaussFits C.ladR (P.n * P.N)) :
    Close (P.G * gaussUnits C.ladR (P.n * P.N) / 2 ^ 116) (C.suite N).Dr
      (gaussOn (coeffs P _) fun _ => width C.ladR) := gaussVs_close h

theorem De_close (h : C.GaussFits C.ladR (P.n * P.N)) :
    Close (P.G * gaussUnits C.ladR (P.n * P.N) / 2 ^ 116) (C.suite N).De
      (gaussOn (coeffs P _) fun _ => width C.ladR) := gaussVs_close h

theorem length_gaussL (lad : Ladder) (n : ℕ) (s : Strm C.B) : (C.gaussL lad n s).length = n := by
  simp [gaussL, gauss]

/-- The client's masks, read by any `y` that returns the two lists the mask was built from. -/
theorem Dmask_close (h0 : C.GaussFits C.ladY0 C.J0) (h1 : C.GaussFits C.ladY1 C.J1)
    (y : N.cl.Mask → (Fin C.J0 → ℤ) × (Fin C.J1 → ℤ))
    (hy : ∀ a b, a.length = C.J0 → b.length = C.J1 → y (N.clMask a b) = (toFn _ a, toFn _ b)) :
    Close ((gaussUnits C.ladY0 C.J0 + gaussUnits C.ladY1 C.J1 : ℕ) / 2 ^ 116)
      ((C.suite N).Dmask.map y)
      (idealMask (Fin C.J0) (Fin C.J1) (width C.ladY0) (width C.ladY1)) := by
  have := (gaussL_close h0).bind fun a => (gaussL_close h1).map (a, ·)
  rw [Nat.cast_add, ENNReal.add_div]
  refine (Close.of_eq (ε := 0) ?_).trans this |>.mono (zero_add _).le
  show PMF.map y (PMF.bind _ _) = _
  simp only [Strm.law, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  congr 1; funext s; congr 1; funext s'
  exact hy _ _ (length_gaussL ..) (length_gaussL ..)

/-- The guard mask of the key proof, with a multiplicative loss and an additive term 2^-216. -/
theorem DpkMask_dom (h : C.GaussFits C.ladG C.Jg) (hs : gaussUnits C.ladG C.Jg ≤ 4096)
    (y : N.pk.Mask → Fin C.Jg → ℤ) (hy : ∀ a, a.length = C.Jg → y (N.pkMask a) = toFn _ a) :
    Dom (1 + 1 / 2 ^ 104) (1 / 2 ^ 216) ((C.suite N).DpkMask.map y)
      (dGaussVec (fun _ => width C.ladG) 0) := by
  have e : (C.suite N).DpkMask.map y = Strm.law C.B fun s => toFn _ (C.gaussL C.ladG C.Jg s) := by
    show PMF.map y (PMF.map _ _) = _
    rw [PMF.map_comp]; congr 1; funext s; exact hy _ (length_gaussL ..)
  rw [e]
  refine (gaussL_dom h).mono (add_le_add le_rfl ?_) (overflow_le_small hs)
  have : ((C.Jg * (C.ladG.length + 1) : ℕ) : ℝ≥0∞) ≤ 2 ^ 12 := by
    unfold gaussUnits at hs; exact_mod_cast (by omega : _ ≤ 2 ^ 12)
  calc _ ≤ (2 ^ 12 / 2 ^ 116 : ℝ≥0∞) := by gcongr
    _ = _ := by
      rw [show (2 : ℝ≥0∞) ^ 116 = 2 ^ 12 * 2 ^ 104 by rw [← pow_add], ← mul_one (2 ^ 12 : ℝ≥0∞),
        mul_assoc, one_mul, ENNReal.mul_div_mul_left] <;> simp

theorem DpkMask_approx (h : C.GaussFits C.ladG C.Jg) (hs : gaussUnits C.ladG C.Jg ≤ 4096)
    (y : N.pk.Mask → Fin C.Jg → ℤ) (hy : ∀ a, a.length = C.Jg → y (N.pkMask a) = toFn _ a) :
    Math.Renyi.Approx (1 + 1 / 2 ^ 104) (1 / 2 ^ 216) ((C.suite N).DpkMask.map y)
      (Math.Renyi.mask (Fin C.Jg) (width C.ladG)) := .of_dom (DpkMask_dom N h hs y hy)

end Sylvanite.Consts
