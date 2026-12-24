import Graupel.Keygen.Whole.Witness.SizesRateTools
import Graupel.Keygen.Whole.Proof.Laws.Errors
import Graupel.Keygen.Whole.Proof.Laws.Widths
import Graupel.Keygen.Whole.Proof.Laws.Moves
/-! # Key generation: the proxies of exact draws, and the length of the tie's vector -/
noncomputable section
namespace Graupel.Keygen.Whole.Rate
open Classical Finset Real Common Common.Subgaussian
open Checks (Bits)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group indep

instance : Countable Draw := Function.Injective.countable
  (f := fun f : Draw => (f.mask, f.noise, f.m, f.second, f.third, f.n, f.e)) fun f g h => by
    cases f; cases g; simpa only [Prod.mk.injEq, Draw.mk.injEq] using h
/-- Exact draws for all parties. -/
def draws : PMF (Party → Draw) := indep fun _ => Draw.exact

/-- A draw with or without its masks on the secrets. -/
def cover (b : Bool) (f : Draw) : Draw := { f with mask := if b then f.mask else 0 }

/-! ## The masks may be drawn again -/
theorem mean_exact (G : Draw → ℝ≥0∞) : mean Draw.exact G = mean (gaussVec fun _ => wide) fun a =>
    mean (gaussVec fun _ => 2 ^ 54 * gammaWidth) fun ν => mean (gaussVec maskWidth) fun m =>
    mean (gaussVec fun _ => secondWidth) fun m₂ => mean (gaussVec fun _ => thirdWidth) fun m₃ =>
    mean (gaussVec fun _ => wide) fun n => mean errorsExact fun e => G ⟨a, ν, m, m₂, m₃, n, e⟩ := by
  simp only [Draw.exact, errorsExact, mean_bind', mean_pure']
theorem again_m : Again Draw.exact fun f g => { f with m := g.m } := fun G => by
  simp only [mean_exact, mean_const]
  iterate 2 refine congrArg _ (funext fun _ => ?_)
  iterate 4 refine (mean_comm ..).trans (congrArg _ (funext fun _ => ?_))
  rfl
theorem again_second : Again Draw.exact fun f g => { f with second := g.second } := fun G => by
  simp only [mean_exact, mean_const]
  iterate 3 refine congrArg _ (funext fun _ => ?_)
  iterate 3 refine (mean_comm ..).trans (congrArg _ (funext fun _ => ?_))
  rfl
theorem again_third : Again Draw.exact fun f g => { f with third := g.third } := fun G => by
  simp only [mean_exact, mean_const]
  iterate 4 refine congrArg _ (funext fun _ => ?_)
  iterate 2 refine (mean_comm ..).trans (congrArg _ (funext fun _ => ?_))
  rfl
theorem again_n : Again Draw.exact fun f g => { f with n := g.n } := fun G => by
  simp only [mean_exact, mean_const]
  iterate 5 refine congrArg _ (funext fun _ => ?_)
  exact mean_comm ..

/-! ## The proxies of one draw -/
theorem wide_pos : 0 < wide := by linarith [Widths.wide_mem.1]
theorem proxy_mask : Proxy Draw.exact (fun f p => (f.mask p : ℝ)) (wide ^ 2) := fun a => by
  simp only [mean_exact, mean_const]; exact proxy_gaussVec (fun _ => wide_pos) (fun _ => le_rfl) a
theorem proxy_noise : Proxy Draw.exact (fun f k => (f.noise k : ℝ)) ((2 ^ 54 * gammaWidth) ^ 2) := fun a => by
  simp only [mean_exact, mean_const]
  exact proxy_gaussVec (fun _ => by linarith [Widths.gammaWidth_mem.1]) (fun _ => le_rfl) a
theorem proxy_second : Proxy Draw.exact (fun f r => (f.second r : ℝ)) (secondWidth ^ 2) := fun a => by
  simp only [mean_exact, mean_const]
  exact proxy_gaussVec (fun _ => by linarith [Widths.secondWidth_mem.1]) (fun _ => le_rfl) a
theorem proxy_third : Proxy Draw.exact (fun f r => (f.third r : ℝ)) (thirdWidth ^ 2) := fun a => by
  simp only [mean_exact, mean_const]
  exact proxy_gaussVec (fun _ => by linarith [Widths.thirdWidth_mem.1]) (fun _ => le_rfl) a
theorem proxy_n : Proxy Draw.exact (fun f d => (f.n d : ℝ)) (wide ^ 2) := fun a => by
  simp only [mean_exact, mean_const]; exact proxy_gaussVec (fun _ => wide_pos) (fun _ => le_rfl) a
theorem maskWidth_pos (i : Fin 28672) : 0 < maskWidth i := by linarith [(Widths.maskWidth_mem i).1]
theorem proxy_m : Proxy Draw.exact (fun f i => (f.m i : ℝ)) (4 * 10 ^ 10) := fun a => by
  simp only [mean_exact, mean_const]
  exact proxy_gaussVec maskWidth_pos (fun i => by nlinarith [Widths.maskWidth_mem i]) a
theorem proxy_m_scaled : Proxy Draw.exact (fun f i => (maskWidth i)⁻¹ * f.m i) 1 := fun a => by
  simp only [mean_exact, mean_const]; exact proxy_scaled maskWidth_pos a
theorem proxy_e (g : Group) : Proxy Draw.exact (fun f j => (flat (f.e g) j : ℝ)) (errorWidth g ^ 2) := fun a => by
  simp only [mean_exact, mean_const]
  refine (mean_at _ g fun v => .ofReal (exp (∑ j, a j * (flat v j : ℝ)))).trans_le ?_
  rewrite [PerGroup.partsOf_eq, mean_map]
  exact MatrixTail.proxy_comp (proxy_gaussVec (s := fun _ : Fin 4 × Fin 15360 => errorWidth g)
    (fun _ => by linarith [(Widths.errorWidth_mem g).1]) fun _ => le_rfl) PerGroup.place.symm.injective a
/-- The mask of projection b, and its proxy. -/
def masked (f : Draw) (b : Fin 55) (r : Fin 512) : ℤ := ∑ i, layout.pick b r i * f.m i
def maskSq (b : Fin 55) : ℝ := if b.val < 51 then 932882 else if b.val < 54 then 3760392600 else 36904 * 10 ^ 15
theorem proxy_two (b : Fin 55) (k : ℝ) :
    Proxy Draw.exact (fun f (r : Fin 512) => (f.m ⟨512 * b + r, by omega⟩ : ℝ) + k * f.m ⟨512 * 55 + r, by omega⟩)
      (maskWidth ⟨512 * b, by omega⟩ ^ 2 + k ^ 2 * width 5 [6747] ^ 2) := by
  let e (x : Fin 2 × Fin 512) : Fin 28672 := ⟨512 * (if x.1 = 0 then b.val else 55) + x.2, by split_ifs <;> omega⟩
  have w₀ (r : Fin 512) : maskWidth (e (0, r)) = maskWidth ⟨512 * b, by omega⟩ := by
    simp only [e, maskWidth, if_true, show (512 * b.val + r) / 512 = b by omega, show 512 * b.val / 512 = b by omega]
  have w₁ (r : Fin 512) : maskWidth (e (1, r)) = width 5 [6747] := by
    simp only [e, maskWidth, one_ne_zero, if_false, show (512 * 55 + r.val) / 512 = 55 by omega]; norm_num
  have := MatrixTail.proxy_rows (U := fun (f : Draw) c r => (maskWidth (e (c, r)))⁻¹ * f.m (e (c, r)))
    (MatrixTail.proxy_comp proxy_m_scaled (e := e) fun ⟨c, r⟩ ⟨c', r'⟩ h => by
      have := congrArg Fin.val h
      simp only [e] at this
      exact Prod.ext (show c = c' by split_ifs at this <;> omega) (show r = r' by split_ifs at this <;> omega))
    ![maskWidth ⟨512 * b, by omega⟩, k * width 5 [6747]]
  have ne : width 5 [6747] ≠ 0 := by linarith [Widths.highMask_mem.1]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, w₀, w₁, mul_assoc, one_mul, mul_pow,
    mul_inv_cancel_left₀ (maskWidth_pos _).ne', mul_inv_cancel_left₀ ne] at this
  simpa only [e, if_true, one_ne_zero, if_false] using this
theorem proxy_masked (b : Fin 55) : Proxy Draw.exact (fun f r => (masked f b r : ℝ)) (maskSq b) := by
  have e (f : Draw) (r : Fin 512) : (masked f b r : ℝ) =
      f.m ⟨512 * b + r, by omega⟩ + (if b.val = 54 then 2 ^ 16 else 0) * f.m ⟨512 * 55 + r, by omega⟩ := by
    rw [masked, PerGroup.sum_two (i₀ := ⟨512 * b + r, by omega⟩) (i₁ := ⟨512 * 55 + r, by omega⟩)
      (fun h => by have := congrArg Fin.val h; simp only at this; omega) (b.val = 54) (2 ^ 16) f.m (layout.pick b r) (if_pos rfl)
      ((if_neg (by simp only; omega)).trans (by simp only [and_true]))
      fun i h₀ h₁ => (if_neg fun e => h₀ (Fin.ext e)).trans (if_neg fun e => h₁ (Fin.ext e.2))]
    split_ifs <;> push_cast <;> ring
  simp only [e]
  refine proxy_mono (proxy_two b _) ?_
  have := b.isLt
  simp only [maskWidth, maskSq, show 512 * b.val / 512 = b by omega]
  split_ifs
  any_goals omega
  all_goals simp only [Widths.rowMask_sq, Widths.seedMask_sq, Widths.lowMask_sq, Widths.highMask_sq]; norm_num

/-! ## The sums over the uploaders -/
variable (x : Place → ℤ) (U : Finset Party) (f : Party → Draw)
/-- The opened values, Γ, and the tie's vector on the sums. -/
def opened (p : Place) : ℤ := x p - ∑ i ∈ U, (f i).mask p
def gammaOf (k : Fin 128) : ℤ := ∑ i ∈ U, (f i).gamma k + nearGamma (autoOf (opened x U f)) k
def tied (k : Fin 128) : ℤ := 2 ^ 24 * gammaOf x U f k - weight k * x (.auto k)
/-- The rounding of one uploader. -/
theorem round_own (f : Draw) (k : Fin 128) :
    |2 ^ 30 * (2 ^ 24 * f.gamma k - weight k * f.mask (.auto k)) - f.noise k| ≤ 2 ^ 53 := by
  simp only [Draw.gamma, mul_assoc, abs_le]
  generalize weight k * f.mask (.auto k) = a
  omega
theorem round_near (a : Fin 128 → ℤ) (k : Fin 128) : |2 ^ 24 * nearGamma a k - weight k * a k| ≤ 2 ^ 23 := by
  simp only [nearGamma, abs_le]
  generalize weight k * a k = a
  omega
theorem tied_eq (k : Fin 128) : tied x U f k = ∑ i ∈ U, (2 ^ 24 * (f i).gamma k - weight k * (f i).mask (.auto k)) +
    (2 ^ 24 * nearGamma (autoOf (opened x U f)) k - weight k * autoOf (opened x U f) k) := by
  simp only [tied, gammaOf, autoOf, opened, sum_sub_distrib, ← mul_sum]; ring
theorem tied_near (k : Fin 128) : |2 ^ 30 * tied x U f k - ∑ i ∈ U, (f i).noise k| ≤ (#U + 1 : ℤ) * 2 ^ 53 := by
  have a := (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul U _ _ fun i _ => round_own (f i) k)
  have b := abs_le.1 (round_near (autoOf (opened x U f)) k)
  rw [sum_sub_distrib, ← mul_sum, nsmul_eq_mul, abs_le] at a
  rw [tied_eq, abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]
variable {U} {T : ℕ} (h1 : 1 ≤ T) (hT : T ≤ 128) (hU : #U ≤ T)
include hU in
theorem proxy_draws {ι : Type} [Fintype ι] {φ : Draw → ι → ℝ} {v : ℝ} (h : Proxy Draw.exact φ v) (hv : 0 ≤ v) :
    Proxy draws (fun f k => ∑ i ∈ U, φ (f i) k) (T * v) := proxy_mono (proxy_sum h U) (by gcongr)
include hU in
theorem proxy1_draws {g : Draw → ℝ} {v : ℝ} (h : Proxy1 Draw.exact g v) (hv : 0 ≤ v) :
    Proxy1 draws (fun f => ∑ i ∈ U, g (f i)) (T * v) := proxy1_mono (proxy1_sum h U) (by gcongr)
include h1 hT hU in
/-- The tie's vector on the sums is short. -/
theorem tied_rare (o : Bool) : mean draws (fun f => ind ((5 * 10 ^ 18 * T : ℝ) < ∑ k, (tied x U (cover o ∘ f) k : ℝ) ^ 2)) ≤ .ofReal (1 / 2 ^ 23) := by
  have t1 : (1 : ℝ) ≤ T := by exact_mod_cast h1
  have t2 : (T : ℝ) ≤ 128 := by exact_mod_cast hT
  have u : (#U : ℝ) ≤ T := by exact_mod_cast hU
  have g := Widths.gammaWidth_mem
  have g2 : gammaWidth ^ 2 ≤ 18.071 := by nlinarith
  have tail := len_tail (proxy_draws hU proxy_noise (sq_nonneg _)) (by have := g.1; positivity) (Fintype.card_fin 128) (y := 1)
    (L := 256 * T * (2 ^ 108 * 18.071)) (by norm_num) (by push_cast; nlinarith)
  refine le_trans (mean_ind_mono _ fun f _ hf => ?_) (tail.trans (ENNReal.ofReal_le_ofReal (Products.exp_le_two 23 (by norm_num))))
  by_contra c
  have one (k : Fin 128) : (2 ^ 30 * tied x U (cover o ∘ f) k : ℝ) ^ 2 ≤ 2 * (∑ i ∈ U, ((f i).noise k : ℝ)) ^ 2 + 2 * (131 * T * 2 ^ 106) := by
    have a : |(2 ^ 30 * tied x U (cover o ∘ f) k : ℝ) - ∑ i ∈ U, ((f i).noise k : ℝ)| ≤ (#U + 1) * 2 ^ 53 := by exact_mod_cast tied_near x U (cover o ∘ f) k
    have b : ((2 ^ 30 * tied x U (cover o ∘ f) k : ℝ) - ∑ i ∈ U, ((f i).noise k : ℝ)) ^ 2 ≤ ((T + 1) * 2 ^ 53) ^ 2 :=
      sq_le_sq' (by linarith [(abs_le.1 a).1]) (by linarith [(abs_le.1 a).2])
    generalize (2 ^ 30 * tied x U (cover o ∘ f) k : ℝ) = s, ∑ i ∈ U, ((f i).noise k : ℝ) = ν at b ⊢
    nlinarith [sq_nonneg (s - 2 * ν), mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 t2)]
  have all := sum_le_sum (s := univ) fun k _ => one k
  simp only [mul_pow, ← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at all
  push_cast at all
  linarith [not_lt.1 c]
end Graupel.Keygen.Whole.Rate
