import Nunatak.Band.Witness.StockKey
/-! # Controls for the calm share, the size and the linear bound

One value of `t` and the all-zero answer give a challenge that is not calm. So the calm share can be zero, its mean is under 1, and
the size has no bound at each point. At the zero key the linear bound gives a number, and it fails with a larger constant. -/
noncomputable section
namespace Nunatak.Band.Witness.Calm
open Classical Function Common Common.Regularity Nunatak.Band Nunatak.Band.Protocol Nunatak.Band.Witness
open Finset hiding image
open Nunatak (cOf ctOf Key)
open LowerBounds.Exact (fixedHash law)
open scoped BigOperators


/-- The challenge of the all-zero answer. -/
def c0 : Fin 256 → ℤ := fun k => if k.val = 0 ∨ 208 ≤ k.val then 1 else 0
set_option maxRecDepth 100000 in
theorem ball0 : sampleInBall (fun _ => 0) = c0 := by
  funext k
  revert k
  decide +kernel
/-- A value `t` whose low bits are all 4096. -/
def t0 : Vec 6 Fq := fun _ => 4096
theorem low_t0 : low t0 = fun _ => 4096 := by
  funext k
  show modpm ((4096 : Fq).val : ℤ) 8192 = 4096
  decide +kernel
/-- One coefficient of the product of that challenge and these low bits. -/
def row (k : Fin 256) : ℤ := ∑ e : Fin 256, (if e ≤ k then c0 (k - e) else -c0 (k - e)) * 4096
set_option maxRecDepth 100000 in
theorem row_big : ∀ k : Fin 256, k.val < 208 → row k = -47 * 4096 := by
  decide +kernel
theorem sum_big : (40042496 : ℤ) ≤ ∑ k, |scale c0 (low t0) k| := by
  have e : (∑ k : Fin (6 * 256), (if k.val < 208 then (47 * 4096 : ℤ) else 0)) = 40042496 := by decide +kernel
  rw [← e, low_t0]
  refine sum_le_sum fun k _ => ?_
  split_ifs with h
  · have r : scale c0 (fun _ : Fin (6 * 256) => (4096 : ℤ)) k = row k.modNat := by simp [scale, ringMul, row]
    have : k.modNat.val < 208 := by
      show k.val % 256 < 208
      omega
    rw [r, row_big _ this]; norm_num
  · exact abs_nonneg _
/-- The premise of `shareZero` can be met: this challenge is not calm for this `t`. -/
theorem notCalm : ¬ Calm t0 (sampleInBall (fun _ => 0)) := by
  rw [ball0]; unfold Calm; have := sum_big; omega
/-- So the calm share is zero there. -/
theorem shareZeroMet (pk : PK) : calmShare (naming fun _ _ => 0) t0 (fixedMu (naming fun _ _ => 0) pk (List.replicate 64 0)) = 0 :=
  shareZero (fun _ _ => 0) pk _ (by simp) t0 notCalm
/-- Control: `SizeMean` is no bound at each `t`, and `LinearPass` is void at some `t`. -/
theorem sizeBig (mu : Bytes) : 40042496 ≤ meanSize (fun _ _ => 0) mu t0 := by
  unfold meanSize
  refine le_expect univ_nonempty fun w1 _ => ?_
  have : cOf (fun _ _ => 0) mu w1 = c0 := ball0
  rw [this]
  exact_mod_cast sum_big
open scoped ENNReal
/-- The hash whose every byte is zero. -/
def H0 : Bytes → Out := fun _ _ => 0
theorem share_le (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) : calmShare H t mu ≤ 1 := by
  unfold calmShare
  rw [Gyre.Online.pr_eq_law]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)
theorem share0 (mu : Bytes) : calmShare H0 t0 mu = 0 := by
  unfold calmShare
  have : (fun w1 => Calm t0 (cOf H0 mu w1)) = fun _ => False := by
    funext w1; exact eq_false notCalm
  rw [this, Gyre.Online.pr_eq_law, Gyre.Online.law_map, ← mean_ind_true, mean_map]
  have z : ind False = 0 := by simp [ind]
  rw [z, mean_const, ENNReal.toReal_zero]
theorem mean_lt {β : Type} (p : PMF β) (g : β → ℝ≥0∞) (hg : ∀ x, g x ≤ 1) (x0 : β) (h0 : x0 ∈ p.support) (z : g x0 = 0) :
    Common.mean p g < 1 := by
  unfold Common.mean
  have le (x : β) : p x * g x ≤ p x := by simpa using mul_le_mul_right (hg x) (p x)
  have : ∑' x, p x * g x < ∑' x, p x :=
    ENNReal.tsum_lt_tsum (i := x0) (ne_top_of_le_ne_top (by rw [p.tsum_coe]; exact ENNReal.one_ne_top) (ENNReal.tsum_le_tsum le)) le
      (by rw [z, mul_zero]; exact pos_iff_ne_zero.2 h0)
  rwa [p.tsum_coe] at this
/-- A stock key with one nonzero coefficient. -/
def s0 : Pair := (fun i => if i.val = 0 then 1 else 0, 0)
theorem s0_mem : s0 ∈ Stock.key.support := by
  have b1 : s0.1 ∈ (boxInt 5 (-4) 8).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨fun i => if i.val = 0 then 5 else 4, by simp, by
      funext i; unfold s0; by_cases h : i.val = 0 <;> simp [h]⟩
  have b2 : (0 : Vec 6 ℤ) ∈ (boxInt 6 (-4) 8).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨fun _ => 4, by simp, by funext i; rfl⟩
  exact (PMF.mem_support_bind_iff _ _ _).2 ⟨s0.1, b1, (PMF.mem_support_bind_iff _ _ _).2 ⟨0, b2,
    (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
/-- A matrix under which that key gives `t0`. -/
def A0 : Mat := fun _ _ _ => 4096
theorem image0 : image A0 s0 = t0 := by
  funext c
  show (∑ j : Fin 5, ∑ e : Fin 256, (if e ≤ c.modNat then (4096 : Fq) else -4096) *
    (((if (finProdFinEquiv (j, e)).val = 0 then 1 else 0 : ℤ)) : Fq)) + ((0 : ℤ) : Fq) = 4096
  rw [sum_eq_single (0 : Fin 5), sum_eq_single (0 : Fin 256)]
  · rw [if_pos (Fin.zero_le _), if_pos (by decide)]; simp
  · intro e _ he
    have : (finProdFinEquiv ((0 : Fin 5), e)).val ≠ 0 := by
      have : e.val ≠ 0 := fun h => he (Fin.ext h)
      simp [finProdFinEquiv]; omega
    simp [this]
  · simp
  · intro j _ hj
    refine sum_eq_zero fun e _ => ?_
    have : (finProdFinEquiv (j, e)).val ≠ 0 := by
      have : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [finProdFinEquiv]; omega
    simp [this]
  · simp
/-- The table with that matrix at every seed. -/
def E0 : Rho → Mat := fun _ => A0
theorem E0_at (r : Rho) : E0 r = A0 := rfl
theorem lt_one {ι : Type} [Fintype ι] (f : ι → ℝ) (h : ∀ i, f i ≤ 1) (i0 : ι) (h0 : f i0 < 1) : 𝔼 i, f i < 1 := by
  have one : 𝔼 _i : ι, (1 : ℝ) = 1 := expect_const ⟨i0, mem_univ _⟩ _
  rw [← one]
  exact expect_lt_expect (fun i _ => h i) ⟨i0, mem_univ _, h0⟩
/-- Control: the quantity of `CalmMean` is under 1 for one hash, so the claim at 1 is false. -/
theorem calmNotOne (msg : Rho → Vec 6 (Fin 1024) → Bytes) : 𝔼 E, meanCalm H0 E msg < 1 := by
  have le (E : Rho → Mat) (rho : Rho) : (Common.mean Stock.key fun s =>
      let t := image (E rho) s
      .ofReal (calmShare H0 t (Nunatak.Band.Protocol.fixedMu H0 (.of (rho, E rho) t) (msg rho (high t))))).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by
      rw [ENNReal.ofReal_one]; exact mean_le_one _ fun s => ENNReal.ofReal_le_one.2 (share_le _ _ _))
  refine lt_one (ι := Rho → Mat) (fun E => meanCalm H0 E msg) (fun E => ?_) E0 ?_
  · show meanCalm H0 E msg ≤ 1
    rw [calmTie']; exact expect_le univ_nonempty fun rho _ => le E rho
  · show meanCalm H0 E0 msg < 1
    rw [calmTie']
    refine lt_one _ (fun rho => le E0 rho) (Classical.arbitrary _) ?_
    refine ENNReal.toReal_lt_of_lt_ofReal ?_
    rw [ENNReal.ofReal_one]
    refine mean_lt _ _ (fun s => ENNReal.ofReal_le_one.2 (share_le _ _ _)) s0 s0_mem ?_
    simp only [E0_at, image0, share0, ENNReal.ofReal_zero]


theorem meanSize_zero (H : Bytes → Out) (mu : Bytes) : meanSize H mu 0 = 0 := by
  unfold meanSize
  have z : low (0 : Vec 6 Fq) = 0 := by funext k; rfl
  have z' (c : Fin 256 → ℤ) : scale c (0 : Vec 6 ℤ) = 0 := by funext k; simp [scale, ringMul]
  simp [z, z']

/-- `LinearPass` has content: some matrix and the zero key pass at 0.168 or more, and at 0.191 or less. -/
theorem linearHas : ∃ A : Mat, ∀ (H : Bytes → Out) (n : Named) (mu : Bytes),
    0.168 ≤ Env.closed.Pr ((·.2 ≠ none) <$> attempt (fixedHash H) A 0 n mu) ∧
    Env.closed.Pr ((·.2 ≠ none) <$> attempt (fixedHash H) A 0 n mu) ≤ 0.191 := by
  have hs : 𝔼 A, min 1 (lossOf A) ≤ 1 / 2 ^ 199 := small'
  obtain ⟨A, -, hA⟩ := Finset.exists_le_of_expect_le univ_nonempty hs
  have h1 : (1 : ℝ) / 2 ^ 199 ≤ 1 / 10000 := by norm_num
  have hl : lossOf A ≤ 1 / 10000 := by
    rcases le_total 1 (lossOf A) with l | l
    · rw [min_eq_left l] at hA; linarith
    · rw [min_eq_right l] at hA; linarith
  refine ⟨A, fun H n mu => ?_⟩
  have h := linearPass' H A 0 n mu (by simp [size]) (by simp [size])
  have u := attempt_le H A 0 n mu (by simp [size]) (by simp [size])
  have z : image A (0 : Pair) = 0 := by funext k; simp [image, Mat.app, modq, ringMul]
  rw [z, meanSize_zero] at h
  constructor <;> linarith

/-- Control: `LinearPass` with 0.2 in place of 0.1683 is false. -/
theorem linearNotFifth : ¬ ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (n : Named) (mu : Bytes), size s.1 ≤ 4 → size s.2 ≤ 4 →
    0.2 * (1 - meanSize H mu (image A s) / 24176640) - lossOf A ≤
      Env.closed.Pr ((·.2 ≠ none) <$> attempt (fixedHash H) A s n mu) := by
  intro hL
  have hs : 𝔼 A, min 1 (lossOf A) ≤ 1 / 2 ^ 199 := small'
  obtain ⟨A, -, hA⟩ := Finset.exists_le_of_expect_le univ_nonempty hs
  have h1 : (1 : ℝ) / 2 ^ 199 ≤ 1 / 10000 := by norm_num
  have hl : lossOf A ≤ 1 / 10000 := by
    rcases le_total 1 (lossOf A) with l | l
    · rw [min_eq_left l] at hA; linarith
    · rw [min_eq_right l] at hA; linarith
  let n : Named := ⟨0, 0, Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _⟩
  have h := hL (fun _ _ => 0) A 0 n [] (by simp [size]) (by simp [size])
  have u := attempt_le (fun _ _ => 0) A 0 n [] (by simp [size]) (by simp [size])
  have z : image A (0 : Pair) = 0 := by funext k; simp [image, Mat.app, modq, ringMul]
  rw [z, meanSize_zero] at h
  linarith
end Nunatak.Band.Witness.Calm
