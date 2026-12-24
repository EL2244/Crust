import Nunatak.Proof.StrongMask.End
/-! # The mask phase, strong form

Hybrid `τ` simulates the first `τ` attempts and keeps each attempt clear of the forgery as `cHyb` says: a simulated attempt
by not being its own triple, a true one by the forgery not being near it. Hybrid 0 is `detachedFar`, a hop pays one term
of decision MLWE at the masks' distribution with `strongMaskTest` and Gyre's statistical term (`hopS`), and the last
hybrid is the reduction's run in the strong stock game but for discarded answers of the signer (`endS`). -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

section TopS
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : ℕ) (B : Forger (.plain H expandA))

/-- Hybrid `τ` of the strong form. -/
def hybS (τ : ℕ) : ℝ≥0∞ := Gyre.Online.overKeys expandA fun a s =>
  runWinS H expandA B (hybBody H L τ a s) (cHyb H (pkOf a s) a.2 τ) a s
/-- `strongMaskTest` on a sample of the masks. -/
def onTrueS (τ : ℕ) : ℝ≥0∞ := Gyre.Online.overKeys expandA fun a s =>
  mean maskKey fun e => runWinS H expandA B (testBody H L τ a s (image a.2 e)) (cTest H (pkOf a s) a.2 τ) a s
/-- `strongMaskTest` on a uniform sample. -/
def onFlatS (τ : ℕ) : ℝ≥0∞ := Gyre.Online.overKeys expandA fun a s =>
  mean (unif (Vec 6 Fq)) fun b => runWinS H expandA B (testBody H L τ a s b) (cTest H (pkOf a s) a.2 τ) a s

theorem farS_eq {N : ℕ} (hN : Starts _ B N) :
    (World.plain H expandA).Pr (detachedFar (.plain H expandA) N B) = (hybS H expandA L B 0).toReal := by
  rw [far_eq_last H expandA B hN]
  refine congrArg ENNReal.toReal (congrArg _ (funext fun a => funext fun s => ?_))
  have e : hybBody H L 0 a s = realBody H a.2 s := funext fun j => by
    simp only [hybBody, Nat.not_lt_zero, if_false]
  rw [e]

theorem mlweS_eq {N : ℕ} (hN : Starts _ B N) (τ : ℕ) :
    (World.plain H expandA).mlwe maskKey (strongMaskTest _ L N B τ) =
      (onTrueS H expandA L B τ).toReal - (onFlatS H expandA L B τ).toReal := by
  refine congrArg₂ (fun x y : ℝ≥0∞ => x.toReal - y.toReal) ?_ ?_
  · refine (mean_ind_true _).symm.trans ((Gyre.Online.law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
    refine (Gyre.Online.law_sample_mean _ _ _).trans ?_
    refine (congrArg (mean maskKey) (funext fun e => (mean_ind_true _).trans
      (strongTest_eq H expandA L B hN τ _ _))).trans ?_
    exact mean_comm _ _ _
  · refine (mean_ind_true _).symm.trans ((Gyre.Online.law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
    refine (Gyre.Online.law_sample_mean _ _ _).trans ?_
    refine (congrArg (mean (unif (Vec 6 Fq))) (funext fun b => (mean_ind_true _).trans
      (strongTest_eq H expandA L B hN τ _ _))).trans ?_
    exact mean_comm _ _ _

theorem test_mixS (τ : ℕ) (a : Rho × Mat) (s : Pair) (ν : PMF (Vec 6 Fq)) :
    mean ν (fun b => runWinS H expandA B (testBody H L τ a s b) (cTest H (pkOf a s) a.2 τ) a s) =
      runWinS H expandA B (midBody H L τ a s ν) (cTest H (pkOf a s) a.2 τ) a s := by
  unfold runWinS
  refine mix H _ ν (fun b => testBody H L τ a s b) (midBody H L τ a s ν) τ (fun b j hj => ?_) (fun J X P msg mu => ?_) _ _ _
  · simp only [testBody, midBody, hybBody, hj, if_false]
  · simp only [midBody, testBody, if_true, lt_irrefl, if_false]
    rw [Gyre.Online.law_bind, Gyre.Online.law_sample]

theorem one_hopS (ho : OneLaw) (hu : UniformView) (hL : 6 ≤ L) (τ : ℕ) :
    hybS H expandA L B τ + onFlatS H expandA L B τ ≤
      hybS H expandA L B (τ + 1) + onTrueS H expandA L B τ + Gyre.Online.meanLoss expandA false L := by
  unfold hybS onFlatS onTrueS Gyre.Online.meanLoss Gyre.Online.overKeys
  simp only [← mean_add]
  refine mean_mono _ fun rho _ => ?_
  simp only [Bool.false_eq_true, if_false, zero_mul, add_zero]
  rw [← mean_add_const]
  refine mean_mono _ fun s hk => ?_
  have e : (mean maskKey fun e => runWinS H expandA B (testBody H L τ (rho, expandA rho) s (Common.image (expandA rho) e))
      (cTest H (pkOf (rho, expandA rho) s) (expandA rho) τ) (rho, expandA rho) s) =
      mean (maskKey.map (Common.image (expandA rho))) fun b =>
        runWinS H expandA B (testBody H L τ (rho, expandA rho) s b) (cTest H (pkOf (rho, expandA rho) s) (expandA rho) τ)
          (rho, expandA rho) s :=
    (mean_map maskKey (Common.image (expandA rho)) fun b =>
      runWinS H expandA B (testBody H L τ (rho, expandA rho) s b) (cTest H (pkOf (rho, expandA rho) s) (expandA rho) τ)
        (rho, expandA rho) s).symm
  rw [e, test_mixS, test_mixS]
  exact hopS H L (rho, expandA rho) s ho hu hL (Stock.key_short hk) τ _ State.empty (by simp [State.empty])

theorem stockS_eq : (World.plain H expandA).suf65 true L (toStock _ L B) =
    (Gyre.Online.overKeys expandA (stockRunS H expandA L B)).toReal := by
  refine congrArg ENNReal.toReal ?_
  refine (mean_ind_true _).symm.trans ((congrArg (fun z => mean (law z) ind) (Law.bind_assoc ..)).trans ?_)
  refine (Gyre.Online.law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_))
  refine (Gyre.Online.law_sample_mean _ _ _).trans (congrArg _ (funext fun s => ?_))
  refine (congrArg (mean · ind) (Gyre.Online.law_bind' ((toStock (.plain H expandA) L B
    ((rho, expandA rho), image (expandA rho) s)).serve
    (((World.plain H expandA).mldsa true Stock.key L 55).oracle ((rho, expandA rho), s)) []) _)).trans
    ((mean_bind _ _ _).trans (congrArg _ (funext fun r => ?_)))
  refine (congrArg (mean · ind) (Gyre.Online.law_bind' (accepts (fixedHash H) 55 _ r.1.1 r.1.2) _)).trans ?_
  dsimp only [valid]
  rw [mean_bind, ← mean_ind_true, ← mean_mul_const]
  exact congrArg _ (funext fun b => by
    rw [← ind_and]; exact (congrArg (mean · ind) (Gyre.Online.law_ret _)).trans (mean_pure _ _))

theorem lastS {N : ℕ} (hN : Starts _ B N) :
    hybS H expandA L B N ≤ Gyre.Online.overKeys expandA (stockRunS H expandA L B) + N * (L * 2⁻¹ ^ 25600) := by
  unfold hybS Gyre.Online.overKeys
  rw [← mean_add_const]
  refine mean_mono _ fun rho _ => ?_
  rw [← mean_add_const]
  exact mean_mono _ fun s _ => endS H expandA L (rho, expandA rho) s B hN

theorem chainS (ho : OneLaw) (hu : UniformView) {N : ℕ} (hN : Starts _ B N) (hL : 6 ≤ L) (n : ℕ) :
    (hybS H expandA L B 0).toReal ≤ (hybS H expandA L B n).toReal +
      ∑ τ ∈ range n, (World.plain H expandA).mlwe maskKey (strongMaskTest _ L N B τ) +
        n * (Gyre.Online.meanLoss expandA false L).toReal := by
  induction n with
  | zero => simp
  | succ n ih =>
    have fin {x : ℝ≥0∞} (h : x ≤ 1) : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h
    have a1 (τ) : hybS H expandA L B τ ≠ ⊤ :=
      fin (Gyre.Online.overKeys_le_one _ fun _ _ => runWinS_le_one H expandA B _ _ _ _)
    have a2 : onTrueS H expandA L B n ≠ ⊤ :=
      fin (Gyre.Online.overKeys_le_one _ fun _ _ => mean_le_one _ fun _ => runWinS_le_one H expandA B _ _ _ _)
    have a3 : onFlatS H expandA L B n ≠ ⊤ :=
      fin (Gyre.Online.overKeys_le_one _ fun _ _ => mean_le_one _ fun _ => runWinS_le_one H expandA B _ _ _ _)
    have a4 := (Gyre.Online.meanLoss_eq expandA false L Common.Regularity.Main.meanFine.1).1
    have h := ENNReal.toReal_mono (by simp [a1, a2, a4]) (one_hopS H expandA L B ho hu hL n)
    rw [ENNReal.toReal_add (a1 _) a3, ENNReal.toReal_add (by simp [a1, a2]) a4, ENNReal.toReal_add (a1 _) a2] at h
    rw [sum_range_succ, mlweS_eq H expandA L B hN n]
    push_cast
    linarith
end TopS

/-- **The mask phase, strong form.** -/
theorem strongMaskPhase (ho : OneLaw) (hu : UniformView) : StrongMaskPhase := by
  intro H expandA N L B hN hL
  have main := chainS H expandA L B ho hu hN hL N
  have hc : ((N : ℝ≥0∞) * (L * 2⁻¹ ^ 25600)) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top L) ?_)
    exact ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 two_ne_zero)
  have hs : Gyre.Online.overKeys expandA (stockRunS H expandA L B) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (Gyre.Online.overKeys_le_one _ fun _ _ =>
      mean_le_one _ fun _ => mul_le_one' (valid_le_one H _ _) (ind_le_one _))
  have last := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hs, hc⟩) (lastS H expandA L B hN)
  rw [ENNReal.toReal_add hs hc, ← stockS_eq] at last
  have hcr : ((N : ℝ≥0∞) * (L * 2⁻¹ ^ 25600)).toReal = (N : ℝ) * L / 2 ^ 25600 := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    field_simp
  rw [hcr] at last
  rw [← farS_eq H expandA L B hN, (Gyre.Online.meanLoss_eq expandA false L Common.Regularity.Main.meanFine.1).2] at main
  simp only [Bool.false_eq_true, if_false, add_zero] at main
  dsimp only
  rw [div_eq_mul_one_div (N : ℝ) (2 ^ 299)]
  generalize (1 : ℝ) / 2 ^ 299 = w at *
  rw [mul_add] at main
  linarith

end Nunatak
