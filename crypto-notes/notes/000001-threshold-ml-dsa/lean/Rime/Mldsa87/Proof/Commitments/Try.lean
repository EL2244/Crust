import Rime.Mldsa87.Proof.Commitments.TrySpec
import Rime.Mldsa87.Proof.Lemmas.Try
open Common Common.Negacyclic Rime.Lemmas.OneRound.Lat Rime.Mldsa87
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Rime.Mldsa87 Rime.Lemmas.OneRound.Lat
open scoped ENNReal
open Common (Vec Fq modq gauss scale ringMul)
open Rime.Lemmas.GadgetBinding (piPMF prodPMF cellLaw piPMF_apply)
open Rime.Lemmas.Hybrids (cond)
open Rime.Lemmas.GaussianHints (Flat)
open Rime.Constants (map_equiv_apply map_inj_apply)

theorem share_equiv {Ω Ω' : Type} (e : Ω' ≃ Ω) (P : PMF Ω') (F : Ω → Prop) :
    share (P.map e) F = share P fun r => F (e r) := by
  rw [← Ex_ind, Binding.Ex_map, Ex_ind]
theorem late_map {Ω Ω' U U' D : Type} [Inhabited Ω] [Inhabited Ω'] [Fintype U] [Nonempty U] [Fintype U'] [Nonempty U']
    (eU : U' ≃ U) (e : Ω' ≃ Ω) (P : PMF Ω') (cell : Ω → U → D) {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) (d : D)
    (hm : ∀ u, share (P.map e) (fun r => cell r u = d) ≠ 0) :
    (late P (fun r u => cell (e r) (eU u)) φ d).map (Prod.map eU (Option.map e)) = late (P.map e) cell φ d := by
  ext ⟨u, o⟩
  have inj : Function.Injective (Prod.map eU (Option.map e)) := eU.injective.prodMap (Option.map_injective e.injective)
  have hu : unif U' (eU.symm u) = unif U u := by simp [Fintype.card_congr eU]
  have hx : (u, o) = Prod.map eU (Option.map e) (eU.symm u, o.map e.symm) := by cases o <;> simp
  rw [late_apply, hx, map_inj_apply inj, late_apply, hu]
  congr 1
  cases o with
  | none => simp only [Option.map_none, fails_none h0 h1]
  | some r =>
    have hs := hm u
    have hs' := hs
    rw [share_equiv] at hs'
    simp only [Option.map_some, fails_some h0 h1, Equiv.apply_symm_apply]
    rw [cond_apply hs', cond_apply hs, share_equiv, map_equiv_apply, Equiv.apply_symm_apply]

variable {ρ : Mldsa87.Row}
def flatten (E : Type) : (Fin 256 → Fin 8 → E) ≃ Vec 8 E where
  toFun x c := x c.modNat c.divNat
  invFun v j i := v (finProdFinEquiv (i, j))
  left_inv x := by funext j i; simp only [divNat_pair, modNat_pair]
  right_inv v := by funext c; exact congrArg v (finProdFinEquiv.apply_symm_apply c)
def byColumn (ρ : Mldsa87.Row) : (Fin 256 → Place ρ) ≃ Digits ρ := ⟨fun v a j => v j a, fun u j a => u a j, fun _ => rfl, fun _ => rfl⟩
theorem mix_constant (g : Fin ρ.m → Fin 8 → Fq) (u : Digits ρ) (c : Fin (8 * 256)) : Mldsa87.mix u (constant g) c =
    ∑ a, g a c.divNat * (((u a c.modNat).val : Fq) - (ρ.bases[a] / 2 : ℕ)) := by
  rw [Mldsa87.mix, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [scale, ringMul, constant, divNat_pair, modNat_pair]
  rw [Finset.sum_eq_single 0]
  · rw [if_pos rfl, if_pos (Fin.zero_le _), sub_zero, mul_comm, Digits.poly, Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast]
  · intro e _ he; rw [if_neg he, mul_zero]
  · simp

theorem servedText_of (served : Served) : ServedText := by
  intro ρ Ω E _ _ g P₁ img P₂ val d top thin φ ep k T P whole s₀ hT hf h15 hk hφ hep h32
  let e : Ω × (Fin 256 → Fin 8 → E) ≃ Ω × Vec 8 E := (Equiv.refl Ω).prodCongr (flatten E)
  have hP : T.whole.map e = P := by
    ext ⟨r, x⟩
    rw [map_equiv_apply]
    show prodPMF P₁ _ (r, (flatten E).symm x) = prodPMF P₁ (piPMF P₂) (r, x)
    rw [Lat.prod_apply, Lat.prod_apply, piPMF_apply, piPMF_apply, ← finProdFinEquiv.prod_comp fun c => P₂ c (x c),
      Fintype.prod_prod_type_right]
    exact congrArg _ (Finset.prod_congr rfl fun j _ => piPMF_apply _ _)
  have himg : ∀ r, flatten Fq (T.image r) = whole (e r) := fun r => funext fun c =>
    congrArg (· + val (r.2 c.modNat c.divNat)) (congrArg (img r.1) (finProdFinEquiv.apply_symm_apply c))
  have hflat : Flat T.whole T.image (expo ep) := fun x x' => by
    have m : ∀ x, T.whole.map T.image x = P.map whole (flatten Fq x) := fun x => by
      rw [← map_inj_apply (flatten Fq).injective, ← hP, PMF.map_comp, PMF.map_comp]
      exact congrArg (fun f => T.whole.map f (flatten Fq x)) (funext himg)
    rw [m, m]; exact hf _ _
  have hcl : cellLaw (fun x => encode 13 (flatten Fq x)) d = cellLaw (encode 13) d := by
    have : (PMF.uniformOfFintype (Fin 256 → Fin 8 → Fq)).map (flatten Fq) = PMF.uniformOfFintype (Vec 8 Fq) := by
      ext v
      rw [map_equiv_apply, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, Fintype.card_congr (flatten Fq)]
    rw [cellLaw, cellLaw, ← this, PMF.map_comp]; rfl
  have h0 : 0 ≤ φ := (pow_nonneg (by linarith) k).trans hk
  have key := served Ω (Fin 8 → E) (Fin 8 → Fq) (Fin 256) (Place ρ) (Bound 13) T (fun x => encode 13 (flatten Fq x)) d φ ep k hT
    (fun x => ⟨fun h j i => by
        have := congrFun h (finProdFinEquiv (i, j))
        simpa only [encode, flatten, Equiv.coe_fn_mk, divNat_pair, modNat_pair] using this,
      fun h => funext fun c => (h c.modNat c.divNat).trans (congrArg d (finProdFinEquiv.apply_symm_apply c))⟩) hflat
  simp only [hcl] at key
  have hcell : (fun (r : Ω × (Fin 256 → Fin 8 → E)) (v : Fin 256 → Place ρ) =>
      encode 13 (flatten Fq fun n => T.image r n - T.gad n (v n))) =
      fun r v => encode 13 (whole (e r) - Mldsa87.mix (byColumn ρ v) (constant g)) := by
    funext r v; congr 1; funext c
    rw [Pi.sub_apply, mix_constant, ← himg]; rfl
  have hcl0 : cellLaw (encode 13) d ≠ 0 := fun h => by
    simp only [s₀, tryRate, h] at hk; simp at hk; linarith
  have hm : ∀ u : Digits ρ, share (T.whole.map e) (fun r => encode 13 (whole r - Mldsa87.mix u (constant g)) = d) ≠ 0 :=
    fun u h => hcl0 (by
      have w := (within_cell hf (encode 13) (-Mldsa87.mix u (constant g)) d).2
      have s : (P.map fun r => encode 13 (whole r + -Mldsa87.mix u (constant g))) d = 0 := by
        rw [← h, hP, PMF.map_apply]; refine tsum_congr fun r => ?_
        simp only [← sub_eq_add_neg, eq_comm (a := d)]; congr
      simpa [s] using w)
  rw [← hP, ← late_map (byColumn ρ) e T.whole _ h0 (by linarith) d hm, ← hcell]
  exact (Rime.tv_map _ _ _).trans (key h15 hk hφ hep h32)

def apartEquiv : (Vec 7 ℤ × Vec 7 ℤ) × Vec 8 (ℤ × ℤ) ≃ Mldsa87.Pair × Mldsa87.Pair where
  toFun := apart
  invFun w := ((w.1.1, w.2.1), fun c => (w.1.2 c, w.2.2 c))
  left_inv _ := rfl
  right_inv _ := rfl
theorem gauss_two (s t : ℝ) (x : Mldsa87.Pair) : Mldsa87.gauss₂ s t x = (∏ i, gauss s 0 (x.1 i)) * ∏ i, gauss t 0 (x.2 i) := by
  rw [Mldsa87.gauss₂, Constants.pair_apply, each_apply, each_apply]
theorem ratio_le : ENNReal.ofReal (Renyi.Resp.e1 (2 ^ (-400 : ℤ))) ≤ expo (1 / 2 ^ 398) := by
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Real.add_one_le_exp _))
  have h : (2 : ℝ) ^ (-400 : ℤ) = 1 / 2 ^ 398 / 4 := by
    rw [zpow_neg, zpow_ofNat, show (400 : ℕ) = 398 + 2 from rfl, pow_add, div_div, one_div]
    generalize (2 : ℝ) ^ 398 = t; norm_num
  have h1 : (0 : ℝ) < 1 / 2 ^ 398 := by positivity
  have h2 : (1 : ℝ) / 2 ^ 398 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  rw [Renyi.Resp.e1, h]
  generalize (1 : ℝ) / 2 ^ 398 = t at h1 h2 ⊢
  rw [div_le_iff₀ (by linarith)]; nlinarith

theorem servedRow_of (servedText : ServedText) : ServedRow := by
  intro ρ g n Y Cn M _ _ _ p kk δ hV hkk hφ h
  refine iSup_le fun A => iSup_le fun d => iSup_le fun hAd => ?_
  obtain ⟨top, thin, k, hk, hB, h15, hfail, hδ⟩ := h A d hAd.1 hAd.2
  have hV' : (0 : ℝ) < ρ.V := by exact_mod_cast hV
  set P₁ := prodPMF (piPMF fun _ : Fin (7 * 256) => gauss √(32 * ρ.V)) (piPMF fun _ : Fin (7 * 256) => gauss √ρ.vx1)
  set P := prodPMF P₁ (piPMF fun _ : Fin (8 * 256) => prodPMF (gauss √ρ.V) (gauss √ρ.vx2))
  have hP : P.map apartEquiv = prodPMF (Mldsa87.gauss₂ √(32 * ρ.V) √ρ.V) (Mldsa87.gauss₂ √ρ.vx1 √ρ.vx2) := by
    ext ⟨x, y⟩
    rw [map_equiv_apply, Lat.prod_apply (Mldsa87.gauss₂ _ _), gauss_two, gauss_two]
    show P ((x.1, y.1), fun c => (x.2 c, y.2 c)) = _
    simp only [P, P₁, Lat.prod_apply, piPMF_apply, Finset.prod_mul_distrib]
    ring
  let whole := fun r : (Vec 7 ℤ × Vec 7 ℤ) × Vec 8 (ℤ × ℤ) =>
    A.app (modq (r.1.1 + r.1.2)) + fun c => ((((r.2 c).1 + (r.2 c).2 : ℤ)) : Fq)
  have himg : ∀ r, whole r = Mldsa87.image A ((apartEquiv r).1 + (apartEquiv r).2) := fun _ => rfl
  have hf0 : Flat (prodPMF (Mldsa87.gauss₂ √(32 * ρ.V) √ρ.V) (Mldsa87.gauss₂ √ρ.vx1 √ρ.vx2)) (fun w => Mldsa87.image A (w.1 + w.2))
      (expo (1 / 2 ^ 398)) := fun x x' => by
    have f := flat_image (t₁ := √(32 * ρ.V)) (t₂ := √ρ.V) (by positivity) (by positivity)
      (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith)) (by positivity)
      (zpow_lt_one_of_neg₀ (by norm_num) (by norm_num)) hAd.1.1
    have f2 := GaussianHints.flatFacts_holds.2.1 Mldsa87.Pair (Vec 8 Fq) (AddMonoidHom.mk' (Mldsa87.image A) (Mldsa87.Constants.image_add A)) _
      (Mldsa87.gauss₂ √ρ.vx1 √ρ.vx2) 0 _ f x x'
    simp only [add_zero, AddMonoidHom.mk'_apply] at f2
    exact f2.trans (by gcongr; exact ratio_le)
  have hf : Flat P whole (expo (1 / 2 ^ 398)) := fun x x' => by
    have := hf0 x x'
    rwa [← hP, PMF.map_comp] at this
  have hk' : (k : ℝ) ≤ kk := by exact_mod_cast hk
  have hkk' : (kk : ℝ) ≤ 2 ^ 10 := by exact_mod_cast hkk
  have key := servedText ρ _ _ (g A) P₁ (fun r => A.app (modq (r.1 + r.2))) _ (fun e : ℤ × ℤ => ((e.1 + e.2 : ℤ) : Fq)) d top
    thin p.φ (1 / 2 ^ 398) k hB hf h15 hfail hφ (by positivity) (by
      rw [mul_one_div, div_le_one (by positivity)]
      calc (32 : ℝ) * k ≤ 2 ^ 15 := by linarith
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h0 : 0 ≤ p.φ := (pow_nonneg (by linarith) k).trans hfail
  have hcl0 : cellLaw (encode 13) d ≠ 0 := fun h => by
    simp only [tryRate, h] at hfail; simp at hfail; linarith
  have hm : ∀ u : Digits ρ, share (P.map apartEquiv)
      (fun r => encode 13 (Mldsa87.image A (r.1 + r.2) - Mldsa87.mix u (constant (g A))) = d) ≠ 0 := fun u h => hcl0 (by
    have w := (within_cell hf0 (encode 13) (-Mldsa87.mix u (constant (g A))) d).2
    have s : ((prodPMF (Mldsa87.gauss₂ √(32 * ρ.V) √ρ.V) (Mldsa87.gauss₂ √ρ.vx1 √ρ.vx2)).map fun r =>
        encode 13 (Mldsa87.image A (r.1 + r.2) + -Mldsa87.mix u (constant (g A)))) d = 0 := by
      rw [← h, hP, PMF.map_apply]; refine tsum_congr fun r => ?_
      simp only [← sub_eq_add_neg, eq_comm (a := d)]; congr
    rwa [s, mul_zero, le_zero_iff] at w)
  rw [← hP, ← late_map (Equiv.refl _) apartEquiv P _ h0 (by linarith) d hm]
  refine (Rime.tv_triangle _ _ _).trans (add_le_add ((Rime.tv_map _ _ _).trans (key.trans ?_)) hδ)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [one_div_mul_eq_div]
  gcongr
end Rime.Lemmas.OneRound.Tok
