import Ml87.Glaze.JointTest.Proof.NonceLaw
import Ml87.Glaze.Steps.Proof.KeyCheck
import Ml87.Glaze.Common.Tools.LatticeImage
import Common.Laws
import Ml87.Glaze.Common.Tools.GaussTheta
import Ml87.Glaze.Rime.Mldsa87.Proof.Figures.Smooth
import Common.Hops.Game
import Ml87.Common.MLDSA
import Ml87.Glaze.Rime.Proof.Figures.Defs
import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Lemmas.Hybrids.Defs
import Rime.Proof.Lemmas.Renyi.Resp
import Rime.Proof.Lemmas.CommitReveal.GESib
import Rime.Proof.Lemmas.CommitReveal.EPt
import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintDefs2
import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintGoodCert
import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintGoodNum
import Rime.Proof.Lemmas.Hybrids.GPCond
import Rime.Proof.Lemmas.Gadget.Open
import Rime.Proof.Lemmas.Hybrids.GPFold
-- A copy of `JointTest.Proof.NonceMatrix` at the constants of ML-DSA-87.
/-! # The nonce at the matrix and the key check of ML-DSA-87 -/
noncomputable section
namespace JointTest.Proof
open MeasureTheory Real Matrix Finset Classical Glaze
open Common hiding Vec
open Common.Lattice (form gaussMat diagP form_diagP)
open scoped ENNReal MatrixOrder

theorem prod_split {M : Type} [CommMonoid M] {a b n : ℕ} (h : a + b = n) (f : Fin n → M) :
    ∏ i, f i = (∏ i : Fin a, f ⟨i, by omega⟩) * ∏ i : Fin b, f ⟨a + i, by omega⟩ := by
  subst h; exact Fin.prod_univ_add f

/-- `parts` as a bijection. -/
def partsEquiv (S : Type) : (Fin (15 * 256) → S) ≃ Common.Vec 7 S × Common.Vec 8 S where
  toFun := parts
  invFun x i := if h : i.val < 7 * 256 then x.1 ⟨i, h⟩ else x.2 ⟨i - 7 * 256, by omega⟩
  left_inv y := funext fun i => by
    by_cases h : i.val < 7 * 256
    · exact dif_pos h
    · exact (dif_neg h).trans (congrArg y (Fin.ext (by simp only []; omega)))
  right_inv x := Prod.ext (funext fun i => dif_pos i.2) (funext fun i =>
    (dif_neg (by simp only []; omega)).trans (congrArg x.2 (Fin.ext (by simp only []; omega))))

/-- The deviation at each place. -/
def width (σ₁ σ₂ : ℝ) (i : Fin (15 * 256)) : ℝ := if i.val < 7 * 256 then σ₁ else σ₂

theorem twoWidths_eq (σ₁ σ₂ : ℝ) : twoWidths σ₁ σ₂ = diagonal fun i => width σ₁ σ₂ i ^ 2 :=
  congrArg diagonal (funext fun i => by rw [width, ite_pow])
theorem parts_width (σ₁ σ₂ : ℝ) : parts (width σ₁ σ₂) = (fun _ => σ₁, fun _ => σ₂) :=
  Prod.ext (funext fun i => if_pos i.2) (funext fun i => if_neg (by simp only []; omega))

theorem inv_diag {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i, 0 < s i) : (diagonal fun i => s i ^ 2)⁻¹ = diagP s := by
  refine inv_eq_left_inv ?_
  rw [diagP, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg _ (funext fun i => one_div_mul_cancel (pow_pos (hs i) 2).ne')

theorem normal_diag {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i, 0 < s i) (x : Fin d → ℝ) :
    normal (diagonal fun i => s i ^ 2) x = ∏ i, Smoothing.density (s i) (x i) := by
  have e : √((2 * π) ^ d * ∏ i, s i ^ 2) = ∏ i, s i * √(2 * π) := by
    rw [sqrt_eq_iff_mul_self_eq (mul_nonneg (by positivity) (prod_nonneg fun i _ => sq_nonneg _))
      (prod_nonneg fun i _ => mul_nonneg (hs i).le (sqrt_nonneg _)), ← prod_mul_distrib, ← Fin.prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [mul_mul_mul_comm, mul_self_sqrt (by positivity)]; ring
  rw [normal, inv_diag hs, form_diagP, det_diagonal, e]
  simp only [Smoothing.density, prod_div_distrib, ← exp_sum, neg_div, sum_div, sum_neg_distrib]
  exact congrArg (fun t => exp (-t) / _) (sum_congr rfl fun i _ => by ring)

theorem mem_good (A : Mat) (w : Common.Vec 8 Fq) : w ∈ (images A).good ↔ ∀ i, w i ≠ -1 := by
  simp only [images, mem_filter, mem_univ, true_and]

theorem good_nonempty (A : Mat) : (images A).good.Nonempty := by
  haveI : Fact (1 < q) := ⟨by norm_num [q]⟩
  have h : (0 : Fq) ≠ -1 := (neg_ne_zero.2 one_ne_zero).symm
  have k : ∀ w : Common.Vec 8 Fq, (∀ i, w i = 0) → (images A).good.Nonempty := fun w hw =>
    Exists.intro w (by rw [mem_good]; exact fun i => hw i ▸ h)
  exact k _ fun _ => rfl

attribute [local instance 2000] Classical.propDecidable in
theorem smooth_twoWidths {η σ₁ σ₂ : ℝ} {A : Mat} (h1 : 0 < σ₁) (h2 : 0 < σ₂) (hη : η < 1) (h : Smoothing.Even η σ₁ σ₂ A) :
    (images A).Smooth (twoWidths σ₁ σ₂) η := by
  have K : (0 : ℝ) < (q : ℝ) ^ 2048 := pow_pos (by norm_num [q]) _
  have sh : (images A).share = ((q : ℝ) ^ 2048)⁻¹ := inv_pow _ _
  have wp : ∀ i, 0 < width σ₁ σ₂ i := fun i => by unfold width; split_ifs <;> assumption
  refine ⟨sh ▸ inv_pos.2 K, good_nonempty A, fun u w => ?_⟩
  have b := abs_le.1 (h (fun _ => σ₁, fun _ => σ₂) (parts u) (fun _ => le_rfl) (fun _ => le_rfl) w)
  set f : Pair → ℝ := fun y => if image A y = w then
    (∏ i, Smoothing.density σ₁ (y.1 i - (parts u).1 i)) * ∏ i, Smoothing.density σ₂ (y.2 i - (parts u).2 i) else 0 with hf
  have e0 : Smoothing.cosetMass A (fun _ => σ₁, fun _ => σ₂) (parts u) w = ∑' y, f y := by
    rw [Smoothing.cosetMass]
    refine tsum_congr fun y => ?_
    by_cases c : image A y = w
    · rw [hf]; simp only [if_pos c]
    · rw [hf]; simp only [if_neg c]
  have e1 : ∀ y : Fin (15 * 256) → ℤ, f (partsEquiv ℤ y) =
      if (images A).image y = w then normal (twoWidths σ₁ σ₂) fun i => y i - u i else 0 := fun y => by
    rw [twoWidths_eq, normal_diag wp, prod_split (show 7 * 256 + 8 * 256 = 15 * 256 by norm_num)]
    refine if_congr Iff.rfl (congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_) (prod_congr rfl fun i _ => ?_)) rfl
    · exact congrArg (Smoothing.density · _) (congrFun (congrArg Prod.fst (parts_width σ₁ σ₂)) i).symm
    · exact congrArg (Smoothing.density · _) (congrFun (congrArg Prod.snd (parts_width σ₁ σ₂)) i).symm
  have f0 : ∀ y, 0 ≤ f y := fun y => by
    obtain ⟨y, rfl⟩ := (partsEquiv ℤ).surjective y
    rw [e1]; split_ifs; exacts [normal_nonneg _ _, le_rfl]
  rw [e0] at b
  have s : Summable f := by
    by_contra c
    rw [tsum_eq_zero_of_not_summable c] at b
    linarith [b.1]
  have e2 : (∑' y : Fin (15 * 256) → ℤ, if (images A).image y = w then
      ENNReal.ofReal (normal (twoWidths σ₁ σ₂) fun i => y i - u i) else 0) = .ofReal (∑' y, f y) := by
    rw [ENNReal.ofReal_tsum_of_nonneg f0 s, ← (partsEquiv ℤ).tsum_eq]
    exact tsum_congr fun y => by rw [e1, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]
  simp only [e2, sh]
  generalize (q : ℝ) ^ 2048 = k at *
  constructor <;> refine ENNReal.ofReal_le_ofReal ?_
  · rw [← div_eq_mul_inv, div_le_iff₀ K]; linarith [b.1]
  · rw [← div_eq_mul_inv, le_div_iff₀ K]; linarith [b.2]

theorem smoothing : JointTest.Smoothing := by
  intro η σ₁ σ₂ A S h1 h2 hη h hS
  have p : (twoWidths σ₁ σ₂).PosDef := PosDef.diagonal fun i => by split_ifs <;> positivity
  set L := CFC.sqrt (S - twoWidths σ₁ σ₂)
  have e : twoWidths σ₁ σ₂ + L * Lᵀ = S := by
    have t : Lᵀ = L := by simpa using (CFC.sqrt_nonneg (S - twoWidths σ₁ σ₂)).posSemidef.isHermitian.eq
    rw [t, CFC.sqrt_mul_sqrt_self _ hS.nonneg, add_sub_cancel]
  exact e ▸ ⟨posDef_add p L, smooth_add p (smooth_twoWidths h1 h2 hη h) L⟩

open Rime.Mldsa87.Constants Rime.Lemmas in
theorem even_of_good {A : Mat} (h : Rime.Mldsa87.Constants.Good A) : Smoothing.Even (1 / 2 ^ 110) (√32 * 941) 941 A := by
  intro w u a1 a2 t
  have lo : ∀ i, 0 < Ring.blk 8 7 (√32 * 941) 941 i := by rintro (i | i) <;> simp only [Ring.blk_inl, Ring.blk_inr] <;> positivity
  have le : ∀ i, Ring.blk 8 7 (√32 * 941) 941 i ≤ ix w i := by rintro (i | i); exacts [a1 _, a2 _]
  have b := Hints.cosetSum_diag (Ring.Abar_surjective (k := 8) (l := 7) A) (fun i => (lo i).trans_le (le i))
    (zpow_pos two_pos _).le ((CommitReveal.Ent.eps_anti _ lo le).trans h) (ix u) (vq t)
  have c : ∀ [Fintype (Ring.Vq 8)], ((Fintype.card (Ring.Vq 8) : ℕ) : ℝ) = (q : ℝ) ^ 2048 := by
    intro _
    have n : Nat.card (Fin 8 × Fin 256) = 2048 := by simp
    rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_zmod, n, Nat.cast_pow]
  have e : Smoothing.cosetMass A w u t = Hints.cosetSum (abar A) (ix w) (ix u) (vq t) := by
    rw [Smoothing.cosetMass, Hints.cosetSum, ← ix.tsum_eq]
    refine tsum_congr fun x => ?_
    by_cases c : image A x = t
    · rw [if_pos c, if_pos ((image_eq_iff A x t).1 c), Hints.phi, Fintype.prod_sum_type, ← finProdFinEquiv.prod_comp,
        ← finProdFinEquiv.prod_comp]
      rfl
    · rw [if_neg c, if_neg (mt (image_eq_iff A x t).2 c)]
  rw [c] at b
  rw [e, show (1 / 2 ^ 110 : ℝ) = 2 ^ (-110 : ℤ) by norm_num]
  exact b

theorem goodMatrices : GoodMatrices := by
  have h : Rime.Constants.chance _ _ ≤ _ := Rime.Mldsa87.Constants.few_bad
  rw [Rime.Constants.chance, ← mean_ind, show (2 : ℝ) ^ (-290 : ℤ) = 1 / 2 ^ 290 by norm_num,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat] at h
  exact (mean_ind_mono _ fun A _ n g => n (even_of_good g)).trans h

theorem card_cell (c : ZMod (2 ^ 11)) : #{a : Fq | a ≠ -1 ∧ ((a.val / 4092 : ℕ) : ZMod (2 ^ 11)) = c} = 4092 := by
  have m : (-1 : Fq).val = 8380416 := ZMod.val_neg_one 8380416
  have hc : c.val < 2048 := ZMod.val_lt c
  refine (card_nbij' (t := range 4092) (fun a => a.val % 4092) (fun t => ((c.val * 4092 + t : ℕ) : Fq)) ?_ ?_ ?_ ?_).trans
    (card_range _)
  · exact fun a _ => mem_coe.2 (mem_range.2 (Nat.mod_lt _ (by norm_num)))
  · intro t ht
    have ht : t < 4092 := mem_range.1 (mem_coe.1 ht)
    have v : ((c.val * 4092 + t : ℕ) : Fq).val = c.val * 4092 + t := ZMod.val_cast_of_lt (by unfold q; omega)
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun e => ?_, ?_⟩)
    · rw [show ((c.val * 4092 + t : ℕ) : Fq) = -1 from e, m] at v; omega
    · rw [v, show (c.val * 4092 + t) / 4092 = c.val by omega, ZMod.natCast_zmod_val]
  · intro a ha
    obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 ha)
    have l : a.val < 8380417 := ZMod.val_lt a
    have n : a.val ≠ 8380416 := fun e => h1 (ZMod.val_injective _ (e.trans m.symm))
    have v : c.val = a.val / 4092 := by rw [← h2]; exact ZMod.val_cast_of_lt (by omega)
    show ((c.val * 4092 + a.val % 4092 : ℕ) : Fq) = a
    rw [v, Nat.div_add_mod', ZMod.natCast_zmod_val]
  · intro t ht
    have ht : t < 4092 := mem_range.1 (mem_coe.1 ht)
    show ((c.val * 4092 + t : ℕ) : Fq).val % 4092 = t
    rw [ZMod.val_cast_of_lt (by unfold q; omega)]; omega

theorem cells_uniform (n : ℕ) (G : Finset (Fin n → Fq)) (hG : ∀ w, w ∈ G ↔ ∀ i, w i ≠ -1) (some : G.Nonempty) :
    (PMF.uniformOfFinset G some).map (fun w i => (((w i).val / 4092 : ℕ) : ZMod (2 ^ 11))) =
      Common.unif (Fin n → ZMod (2 ^ 11)) := by
  have k : ∀ x, (PMF.uniformOfFinset G some).map (fun w i => (((w i).val / 4092 : ℕ) : ZMod (2 ^ 11))) x =
      ((4092 ^ n : ℕ) : ℝ≥0∞) * (#G : ℝ≥0∞)⁻¹ := fun x => by
    have c : #{w ∈ G | x = fun i => (((w i).val / 4092 : ℕ) : ZMod (2 ^ 11))} = 4092 ^ n := by
      refine Eq.trans (congrArg card (Finset.ext fun w => ?_)) ((Fintype.card_piFinset fun i =>
        ({a : Fq | a ≠ -1 ∧ ((a.val / 4092 : ℕ) : ZMod (2 ^ 11)) = x i} : Finset Fq)).trans
        ((prod_congr rfl fun i _ => card_cell (x i)).trans (Fin.prod_const _ _)))
      simp only [mem_filter, hG, Fintype.mem_piFinset, mem_univ, true_and, funext_iff, forall_and, eq_comm (a := x _)]
    rw [PMF.map_apply, tsum_eq_sum (s := G) fun w hw => by simp [PMF.uniformOfFinset_apply, hw], ← c, ← nsmul_eq_mul,
      ← sum_const, sum_filter]
    exact sum_congr rfl fun w hw => by rw [PMF.uniformOfFinset_apply, if_pos hw]; split_ifs <;> rfl
  ext x
  have one := ((PMF.uniformOfFinset G some).map fun w i => (((w i).val / 4092 : ℕ) : ZMod (2 ^ 11))).tsum_coe
  rw [tsum_fintype, sum_congr rfl fun x _ => k x, sum_const, card_univ, nsmul_eq_mul] at one
  rw [k, unif_apply, ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans one)]

theorem cellsUniform : CellsUniform := fun A some =>
  cells_uniform (8 * 256) (images A).good (mem_good A) some

theorem map_equiv_apply {α β : Type} (e : α ≃ β) (r : PMF α) (b : β) : r.map e b = r (e.symm b) := by
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun a h => if_neg fun c => h (by simp [c]), if_pos (by simp)]

theorem given_map_equiv {α β : Type} (e : α ≃ β) (p : PMF β) (test : β → Prop) :
    (given (p.map e.symm) fun a => test (e a)).map e = given p test := by
  have ap := map_equiv_apply e
  have back : (p.map e.symm).map e = p := by rw [PMF.map_comp, e.self_comp_symm, PMF.map_id]
  have ev : (p.map e.symm).toOuterMeasure {a | test (e a)} = p.toOuterMeasure {b | test b} := by
    rw [PMF.toOuterMeasure_map_apply]; congr 1; ext b; simp
  by_cases z : p.toOuterMeasure {b | test b} = 0
  · rw [given_of_null (ev.trans z), given_of_null z, back]
  · ext b
    rw [ap, given_apply (ev ▸ z), given_apply z, ev, e.apply_symm_apply, ← ap, back]

theorem cosetPairs : CosetPairs := by
  intro m A s₁ s₂ P w h1 h2 hP
  have wp : ∀ i, 1 ≤ width s₁ s₂ i := fun i => by unfold width; split_ifs <;> assumption
  rw [← given_map_equiv (partsEquiv ℤ), onCoset, hP, twoWidths_eq, inv_diag fun i => one_pos.trans_le (wp i),
    Lattice.gaussMat_diagP wp]
  · rfl
  · intro z
    rw [map_equiv_apply, Equiv.symm_symm, Gauss.indep₂_apply, prod_split (show 7 * 256 + 8 * 256 = 15 * 256 by norm_num)]
    refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_) (prod_congr rfl fun i _ => ?_)
    · exact congrArg (fun s => gauss s _ _) (congrFun (congrArg Prod.fst (parts_width s₁ s₂)) i).symm
    · exact congrArg (fun s => gauss s _ _) (congrFun (congrArg Prod.snd (parts_width s₁ s₂)) i).symm

open Glaze.Proof in
theorem checks : Checks := by
  intro η σ₁ σ₂ τ a A R c h1 h2 hη hA hr hw hp hc
  have p0 : R.Passes 0 0 0 := ⟨hp.1, hp.2.1, hp.2.2.1, by simpa using sq_nonneg R.len, by simpa using sq_nonneg R.len⟩
  have kc : ‖(R.party c).kc‖ ^ 2 ≤ R.len ^ 2 := by
    rw [norm_kc_sq, sq_kappa p0]; exact (avg_admissible hc _).trans hp.2.2.2
  have a1 := psd_cov hr p0 (R.round ^ 2) 0 (sq_nonneg _) hr.2.1
  rw [zero_smul, sub_zero] at a1
  have a2 : (noise (R.party c) - twoWidths σ₁ σ₂).PosSemidef := by
    have b : (R.reserve • R.cov₀ - twoWidths σ₁ σ₂).PosSemidef := by
      rw [Checked.cov₀, ← diagonal_smul, twoWidths, diagonal_sub]
      refine PosSemidef.diagonal fun i => sub_nonneg.2 (le_of_eq_of_le ?_ (hw i.divNat))
      rw [ite_pow]
      exact if_congr (by rw [Fin.coe_divNat]; omega) rfl rfl
    have := (psd_cov hr p0 (R.round ^ 2) R.reserve (sq_nonneg _) le_rfl).add b
    rwa [sub_add_sub_cancel] at this
  obtain ⟨pd, sm⟩ := smoothing η σ₁ σ₂ A _ h1 h2 hη hA a2
  refine ⟨⟨⟨PosDef.diagonal (cov_pos hr), isUnit_kappa p0,
    (pow_le_pow_iff_left₀ (norm_nonneg _) hr.2.2.2 two_ne_zero).1 kc, a1⟩, pd, sm⟩, ?_⟩
  have b1 : (R.party c).shiftSq ≤ (1 - R.reserve) * ‖(R.party c).kc‖ ^ 2 := by
    rw [shiftSq_eq hr, norm_kc_sq]
    refine le_trans (sum_le_sum fun i _ => ?_) (weighted_le hr p0 c)
    have := hr.1 i.divNat
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
  have b2 := mul_le_mul_of_nonneg_left kc (sub_pos.2 hr.2.2.1).le
  show _ ≤ R.len ^ 2 - _
  linarith

end JointTest.Proof
