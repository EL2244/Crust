import Wrapped.Proof.Inside
import Gyre.Online.Proof.Top
/-! # The chain of hybrids, for any preprocessing with the properties

Hybrid `τ` simulates the first `τ` attempts. One hop pays one term of decision MLWE at the masks' distribution and Gyre's
statistical term (`step`), and with every attempt simulated the run is the reduction's run inside the stock game
(`inside`). -/
noncomputable section
namespace Wrapped
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

namespace Prep
variable (P : Prep)

section Top
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : ℕ) (B : P.Forger H expandA)

/-- The ordinary win of the run whose attempts have the answers `F`. -/
def runWin (F : P.Ans) (a : Rho × Mat) (s : Pair) : ℝ≥0∞ :=
  P.val H (PK.of a (image a.2 s)) F (P.wins H (PK.of a (image a.2 s))) (B (a, image a.2 s)) State.empty
/-- The answers of the distinguisher for attempt `τ` on the value `b`. -/
def testAns (τ : ℕ) (a : Rho × Mat) (s : Pair) (b : Vec 6 Fq) : P.Ans := fun j =>
  if j < τ then P.simAns H L a s j else if j = τ then P.probeAns H a.2 s b j else P.trueAnswer H a.2 s j
/-- Hybrid `τ`. -/
def hybrid (τ : ℕ) : ℝ≥0∞ := Gyre.Online.overKeys expandA fun a s => P.runWin H expandA B (P.hybAns H L τ a s) a s
/-- The distinguisher for attempt `τ` on a sample of the masks. -/
def onTrue (τ : ℕ) : ℝ≥0∞ := Gyre.Online.overKeys expandA fun a s =>
  mean P.masks fun e => P.runWin H expandA B (P.testAns H L τ a s (image a.2 e)) a s
/-- The distinguisher for attempt `τ` on a uniform sample. -/
def onFlat (τ : ℕ) : ℝ≥0∞ := Gyre.Online.overKeys expandA fun a s =>
  mean (unif (Vec 6 Fq)) fun b => P.runWin H expandA B (P.testAns H L τ a s b) a s

theorem runWin_le_one (F : P.Ans) (a : Rho × Mat) (s : Pair) : P.runWin H expandA B F a s ≤ 1 :=
  P.val_le_one H _ _ (fun o t => P.wins_le_one H _ o t) _ _

theorem test_answer (τ : ℕ) (a : Rho × Mat) (s : Pair) (b : Vec 6 Fq) :
    (fun j k g x msg mu =>
      if j < τ then do
        let r ← P.simulated H L a.2 (image a.2 s) k g x (Stock.sign (World.plain H expandA).hash 55 L a s msg) mu
        pure (r.1, r.2, false)
      else if j = τ then P.probe H a.2 s k g x mu b
      else P.trueAnswer H a.2 s j k g x msg mu : P.Ans) = P.testAns H L τ a s b := by
  funext j k g x msg mu
  simp only [testAns]
  split_ifs <;> rfl

theorem game_eq : (World.plain H expandA).Pr (P.game H expandA B) = (P.hybrid H expandA L B 0).toReal := by
  refine congrArg ENNReal.toReal ?_
  refine (mean_ind_true _).symm.trans ((Gyre.Online.law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
  refine (Gyre.Online.law_sample_mean _ _ _).trans (congrArg _ (funext fun s => ?_))
  refine (mean_ind_true _).trans ?_
  refine (P.play_eq H expandA B (rho, expandA rho) s _).trans ?_
  have e : P.hybAns H L 0 (rho, expandA rho) s = P.trueAnswer H (expandA rho) s := funext fun j => by
    simp only [hybAns, Nat.not_lt_zero, if_false]
  show _ = P.runWin H expandA B (P.hybAns H L 0 (rho, expandA rho) s) (rho, expandA rho) s
  rw [e]
  rfl

theorem mlwe_eq (τ : ℕ) : (World.plain H expandA).mlwe P.masks (P.test H expandA L B τ) =
    (P.onTrue H expandA L B τ).toReal - (P.onFlat H expandA L B τ).toReal := by
  have inner (a : Rho × Mat) (b : Vec 6 Fq) : law (P.test H expandA L B τ a b) True =
      mean Stock.key fun s => P.runWin H expandA B (P.testAns H L τ a s b) a s := by
    refine (mean_ind_true _).symm.trans ((Gyre.Online.law_sample_mean _ _ _).trans (congrArg _ (funext fun s => ?_)))
    rw [mean_ind_true, ← P.test_answer H expandA L τ a s b]
    exact P.play_eq H expandA B a s _
  refine congrArg₂ (fun x y : ℝ≥0∞ => x.toReal - y.toReal) ?_ ?_
  · refine (mean_ind_true _).symm.trans ((Gyre.Online.law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
    refine (Gyre.Online.law_sample_mean _ _ _).trans ?_
    refine (congrArg (mean P.masks) (funext fun e => (mean_ind_true _).trans (inner _ _))).trans ?_
    exact mean_comm _ _ _
  · refine (mean_ind_true _).symm.trans ((Gyre.Online.law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
    refine (Gyre.Online.law_sample_mean _ _ _).trans ?_
    refine (congrArg (mean (unif (Vec 6 Fq))) (funext fun b => (mean_ind_true _).trans (inner _ _))).trans ?_
    exact mean_comm _ _ _

/-- The answers that draw the sample from `ν` at attempt `τ` and probe it there, and are hybrid `τ` elsewhere. -/
def midAns (τ : ℕ) (a : Rho × Mat) (s : Pair) (ν : PMF (Vec 6 Fq)) : P.Ans := fun j =>
  if j = τ then fun k g x msg mu => sample ν >>= fun b => P.probeAns H a.2 s b j k g x msg mu
  else P.hybAns H L τ a s j

theorem test_mix (τ : ℕ) (a : Rho × Mat) (s : Pair) (ν : PMF (Vec 6 Fq)) :
    mean ν (fun b => P.runWin H expandA B (P.testAns H L τ a s b) a s) =
      P.runWin H expandA B (P.midAns H L τ a s ν) a s := by
  unfold runWin
  refine P.mix H _ ν (fun b => P.testAns H L τ a s b) (P.midAns H L τ a s ν) τ (fun b j hj => ?_)
    (fun k g x msg mu => ?_) _ _ _
  · simp only [testAns, midAns, hybAns, hj, if_false]
  · simp only [midAns, testAns, if_true, lt_irrefl, if_false]
    rw [Gyre.Online.law_bind, Gyre.Online.law_sample]

theorem mid_mean (τ : ℕ) (a : Rho × Mat) (s : Pair) (ν : PMF (Vec 6 Fq)) (k : P.Kn) (g : P.Pub) (x : P.Arg)
    (msg mu : Bytes) (φ : _ → ℝ≥0∞) :
    mean (law (P.midAns H L τ a s ν τ k g x msg mu)) φ =
      mean ν fun b => mean (law (P.probeAns H a.2 s b τ k g x msg mu)) φ := by
  simp only [midAns, if_true]
  rw [Gyre.Online.law_bind, Gyre.Online.law_sample, mean_bind]

theorem one_hop (hm : P.Masks) (hu : P.Uniform) (hf : P.Fit) (hr : P.Rare) (hL : 6 ≤ L) (τ : ℕ) :
    P.hybrid H expandA L B τ + P.onFlat H expandA L B τ ≤
      P.hybrid H expandA L B (τ + 1) + P.onTrue H expandA L B τ + Gyre.Online.meanLoss expandA false L := by
  unfold hybrid onFlat onTrue Gyre.Online.meanLoss Gyre.Online.overKeys
  simp only [← mean_add]
  refine mean_mono _ fun rho _ => ?_
  simp only [Bool.false_eq_true, if_false, zero_mul, add_zero]
  rw [← mean_add_const]
  refine mean_mono _ fun s hk => ?_
  have e : (mean P.masks fun e => P.runWin H expandA B (P.testAns H L τ (rho, expandA rho) s
      (Common.image (expandA rho) e)) (rho, expandA rho) s) = mean (P.masks.map (Common.image (expandA rho))) fun b =>
        P.runWin H expandA B (P.testAns H L τ (rho, expandA rho) s b) (rho, expandA rho) s :=
    (mean_map P.masks (Common.image (expandA rho)) fun b =>
      P.runWin H expandA B (P.testAns H L τ (rho, expandA rho) s b) (rho, expandA rho) s).symm
  rw [e, test_mix, test_mix]
  refine P.hop H _ (τ := τ) (F1 := P.hybAns H L τ (rho, expandA rho) s)
    (F2 := P.midAns H L τ (rho, expandA rho) s (unif _)) (F3 := P.hybAns H L (τ + 1) (rho, expandA rho) s)
    (F4 := P.midAns H L τ (rho, expandA rho) s (P.masks.map (Common.image (expandA rho))))
    (fun j hj => ⟨?_, ?_, ?_⟩) (fun k g x msg ψ hψ => ?_) _ _
  · simp only [midAns, hj, if_false]
  · have : j < τ + 1 ↔ j < τ := by omega
    simp only [hybAns, this]
  · simp only [midAns, hj, if_false]
  · have st := P.step hm hu hf hr H L (rho, expandA rho) s k g x msg τ ψ (Stock.key_short hk) hL hψ
    dsimp only at st ⊢
    have h1 : P.hybAns H L τ (rho, expandA rho) s τ = P.trueAnswer H (expandA rho) s τ := by
      simp only [hybAns, lt_irrefl, if_false]
    have h3 : P.hybAns H L (τ + 1) (rho, expandA rho) s τ = P.simAns H L (rho, expandA rho) s τ := by
      simp only [hybAns, Nat.lt_succ_self, if_true]
    rw [h1, h3, mid_mean, mid_mean, mean_map]
    exact st
end Top

/-! ## The chain, and the end -/
section Chain
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : ℕ) (B : P.Forger H expandA)

theorem stock_eq : (World.plain H expandA).euf65 true L (P.toStock H expandA L B) =
    (Gyre.Online.overKeys expandA (P.stockRun H expandA L B)).toReal := by
  refine congrArg ENNReal.toReal ?_
  refine (mean_ind_true _).symm.trans ((congrArg (fun z => mean (law z) ind) (Law.bind_assoc ..)).trans ?_)
  refine (Gyre.Online.law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_))
  refine (Gyre.Online.law_sample_mean _ _ _).trans (congrArg _ (funext fun s => ?_))
  refine (congrArg (mean · ind) (Gyre.Online.law_bind' ((P.toStock H expandA L B
    ((rho, expandA rho), image (expandA rho) s)).serve
    (((World.plain H expandA).mldsa true Stock.key L 55).oracle ((rho, expandA rho), s)) []) _)).trans
    ((mean_bind _ _ _).trans (congrArg _ (funext fun r => ?_)))
  refine (congrArg (mean · ind) (Gyre.Online.law_bind' (accepts (fixedHash H) 55 _ r.1.1 r.1.2) _)).trans ?_
  dsimp only [valid]
  rw [mean_bind, ← mean_ind_true, ← mean_mul_const]
  exact congrArg _ (funext fun b => by
    rw [← ind_and]; exact (congrArg (mean · ind) (Gyre.Online.law_ret _)).trans (mean_pure _ _))

theorem last_hop {N : ℕ} (hN : P.Starts H expandA B N) :
    P.hybrid H expandA L B N ≤ Gyre.Online.overKeys expandA (P.stockRun H expandA L B) :=
  mean_mono _ fun rho _ => mean_mono _ fun s _ => P.inside H expandA L N B (rho, expandA rho) s hN

theorem chain (hm : P.Masks) (hu : P.Uniform) (hf : P.Fit) (hr : P.Rare) (hL : 6 ≤ L) (n : ℕ) :
    (P.hybrid H expandA L B 0).toReal ≤ (P.hybrid H expandA L B n).toReal +
      ∑ τ ∈ range n, (World.plain H expandA).mlwe P.masks (P.test H expandA L B τ) +
        n * (Gyre.Online.meanLoss expandA false L).toReal := by
  induction n with
  | zero => simp
  | succ n ih =>
    have fin {x : ℝ≥0∞} (h : x ≤ 1) : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h
    have a1 (τ) : P.hybrid H expandA L B τ ≠ ⊤ :=
      fin (Gyre.Online.overKeys_le_one _ fun _ _ => P.runWin_le_one H expandA B _ _ _)
    have a2 : P.onTrue H expandA L B n ≠ ⊤ :=
      fin (Gyre.Online.overKeys_le_one _ fun _ _ => mean_le_one _ fun _ => P.runWin_le_one H expandA B _ _ _)
    have a3 : P.onFlat H expandA L B n ≠ ⊤ :=
      fin (Gyre.Online.overKeys_le_one _ fun _ _ => mean_le_one _ fun _ => P.runWin_le_one H expandA B _ _ _)
    have a4 := (Gyre.Online.meanLoss_eq expandA false L Common.Regularity.Main.meanFine.1).1
    have h := ENNReal.toReal_mono (by simp [a1, a2, a4]) (P.one_hop H expandA L B hm hu hf hr hL n)
    rw [ENNReal.toReal_add (a1 _) a3, ENNReal.toReal_add (by simp [a1, a2]) a4, ENNReal.toReal_add (a1 _) a2] at h
    rw [sum_range_succ, P.mlwe_eq H expandA L B n]
    push_cast
    linarith
end Chain
end Prep

/-- **The claim.** -/
theorem claim_of : Claim := by
  intro P hm hu hf hr H expandA N L B hN hL
  have main := P.chain H expandA L B hm hu hf hr hL N
  have last : (P.hybrid H expandA L B N).toReal ≤ (Gyre.Online.overKeys expandA (P.stockRun H expandA L B)).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (Gyre.Online.overKeys_le_one _ fun _ _ =>
      mean_le_one _ fun _ => mul_le_one' (Prep.valid_le_one H _ _) (ind_le_one _))) (P.last_hop H expandA L B hN)
  rw [← P.game_eq H expandA L B, (Gyre.Online.meanLoss_eq expandA false L Common.Regularity.Main.meanFine.1).2] at main
  rw [← P.stock_eq] at last
  simp only [Bool.false_eq_true, if_false, add_zero] at main
  dsimp only
  rw [div_eq_mul_one_div (N : ℝ) (2 ^ 299)]
  generalize (1 : ℝ) / 2 ^ 299 = w at *
  rw [mul_add] at main
  linarith
end Wrapped
