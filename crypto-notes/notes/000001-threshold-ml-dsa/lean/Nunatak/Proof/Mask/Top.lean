import Nunatak.Proof.Mask.Hybrid
import Nunatak.Proof.Mask.Step
import Nunatak.Proof.Mask.Inside
import Gyre.Online.Proof.Top
/-! # The second phase: Gyre's hybrid on the detached game

Every game of the phase is first written with each attempt drawing its own hidden nonce piece when its message comes
(`capAll`, `defers`). Hybrid `τ` simulates the first `τ` attempts. One hop pays one term of decision MLWE at the masks'
distribution and Gyre's statistical term (`maskStep`), and with every attempt simulated the run is the reduction's run
inside the stock game (`InsideG`). -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

section Top
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : ℕ) (B : Forger (.plain H expandA))

/-- The public key under the seed and matrix `a` and the key `s`. -/
abbrev pkOf (a : Rho × Mat) (s : Pair) : PK := PK.of a (image a.2 s)
/-- The ordinary win of the run whose attempts have the bodies `F`, each drawing its hidden nonce piece at its message. -/
def runWin (F : Body) (a : Rho × Mat) (s : Pair) : ℝ≥0∞ :=
  val H (pkOf a s) (lazy F) (wins H (pkOf a s) false) (B (a, image a.2 s)) State.empty
/-- Hybrid `τ`: the first `τ` attempts simulated. -/
def hybrid (τ : ℕ) : ℝ≥0∞ := Gyre.Online.overKeys expandA fun a s => runWin H expandA B (hybBody H L τ a s) a s
/-- The distinguisher for attempt `τ` on a sample of the masks. -/
def onTrue (τ : ℕ) : ℝ≥0∞ := Gyre.Online.overKeys expandA fun a s =>
  mean maskKey fun e => runWin H expandA B (testBody H L τ a s (image a.2 e)) a s
/-- The distinguisher for attempt `τ` on a uniform sample. -/
def onFlat (τ : ℕ) : ℝ≥0∞ := Gyre.Online.overKeys expandA fun a s =>
  mean (unif (Vec 6 Fq)) fun b => runWin H expandA B (testBody H L τ a s b) a s
/-- The stock game that the reduction plays, for one seed and key. -/
def stockRun (a : Rho × Mat) (s : Pair) : ℝ≥0∞ :=
  mean (law ((toStock (.plain H expandA) L B (a, image a.2 s)).serve
    (((World.plain H expandA).mldsa true Stock.key L 55).oracle (a, s)) [])) fun r =>
    valid H (pkOf a s) r.1 * ind (r.1.1 ∉ r.2.map Prod.fst)

theorem runWin_le_one (F : Body) (a : Rho × Mat) (s : Pair) : runWin H expandA B F a s ≤ 1 :=
  val_le_one H _ _ (fun o t => wins_le_one H _ false o t) _ _

/-- A game whose attempts refresh below `N` is the run whose attempts draw at their message. -/
theorem play_lazy {N : ℕ} (hN : Starts _ B N) (a : Rho × Mat) (s : Pair) (F : Body) :
    law (play (.plain H expandA) false B a s (eager N F)) True = runWin H expandA B F a s := by
  rw [play_eq]
  exact (capAll H _ F _ N (B (a, image a.2 s)) (hN _)).trans (defers H _ F _ (fun o st l _ => rfl) _)

theorem maskTest_answer (N τ : ℕ) (a : Rho × Mat) (s : Pair) (b : Vec 6 Fq) :
    (fun j J X prev P msg mu => do
      let X ← refresh (Q := Empty) (R := fun _ => Unit) N J X prev
      if j < τ then pure (X, P, ← simulated (fixedHash H) L a.2 (image a.2 s) J X P (Stock.sign (fixedHash H) 55 L a s msg) mu,
        false)
      else if j = τ then (X, P, ·) <$> probe (fixedHash H) true a.2 s b J X P mu
      else do
        let p ← sample (unif AttemptPiece)
        pure (X, update P J p, ← settle (fixedHash H) a.2 s J X (update P J p) mu, false) : Ans) =
      eager N (testBody H L τ a s b) := by
  funext j J X prev P msg mu
  simp only [eager, testBody]
  congr 1
  funext X'
  split_ifs <;> rfl

theorem game_eq {N : ℕ} (hN : Starts _ B N) :
    (World.plain H expandA).Pr (detachedGame (.plain H expandA) N B) = (hybrid H expandA L B 0).toReal := by
  refine congrArg ENNReal.toReal ?_
  refine (mean_ind_true _).symm.trans ((Gyre.Online.law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
  refine (Gyre.Online.law_sample_mean _ _ _).trans (congrArg _ (funext fun s => ?_))
  refine (mean_ind_true _).trans ?_
  refine (play_lazy H expandA B hN _ s (realBody H (expandA rho) s)).trans ?_
  have e : hybBody H L 0 (rho, expandA rho) s = realBody H (expandA rho) s := funext fun j => by
    simp only [hybBody, Nat.not_lt_zero, if_false]
  show _ = runWin H expandA B (hybBody H L 0 (rho, expandA rho) s) (rho, expandA rho) s
  rw [e]

theorem mlwe_eq {N : ℕ} (hN : Starts _ B N) (τ : ℕ) : (World.plain H expandA).mlwe maskKey (maskTest _ L N B τ) =
    (onTrue H expandA L B τ).toReal - (onFlat H expandA L B τ).toReal := by
  have inner (a : Rho × Mat) (b : Vec 6 Fq) : law (maskTest (.plain H expandA) L N B τ a b) True =
      mean Stock.key fun s => runWin H expandA B (testBody H L τ a s b) a s := by
    refine (mean_ind_true _).symm.trans ((Gyre.Online.law_sample_mean _ _ _).trans (congrArg _ (funext fun s => ?_)))
    rw [mean_ind_true, ← play_lazy H expandA B hN a s, ← maskTest_answer]
    rfl
  refine congrArg₂ (fun x y : ℝ≥0∞ => x.toReal - y.toReal) ?_ ?_
  · refine (mean_ind_true _).symm.trans ((Gyre.Online.law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
    refine (Gyre.Online.law_sample_mean _ _ _).trans ?_
    refine (congrArg (mean maskKey) (funext fun e => (mean_ind_true _).trans (inner _ _))).trans ?_
    exact mean_comm _ _ _
  · refine (mean_ind_true _).symm.trans ((Gyre.Online.law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
    refine (Gyre.Online.law_sample_mean _ _ _).trans ?_
    refine (congrArg (mean (unif (Vec 6 Fq))) (funext fun b => (mean_ind_true _).trans (inner _ _))).trans ?_
    exact mean_comm _ _ _
end Top

/-! ## The bodies keep the nonce's pieces -/

theorem leaves_bind_all {Q α β : Type} {R : Q → Type} {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β}
    (h : ∀ a, Leaves P (f a)) : Leaves P (p.bind f) := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact fun b => ih b
  | ask x k ih => exact fun r => ih r

theorem support_law_of_leaves {α : Type} {P : α → Prop} {p : Closed α} (h : Leaves P p) :
    ∀ r ∈ (law p).support, P r := by
  intro r hr
  simp only [LowerBounds.Exact.law, Env.law, Env.closed, Env.fixed, PMF.pure_bind, PMF.mem_support_map_iff] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  exact lawWith_leaves h () z hz

/-- A body that keeps the nonce's pieces as it found them. -/
def Keeps (F : Body) : Prop := ∀ j J X P msg mu, ∀ res ∈ (law (F j J X P msg mu)).support, res.1 = X

section Keeps
variable (H : Bytes → Out)
theorem realBody_keeps (A : Mat) (s : Pair) : Keeps (realBody H A s) := fun _ _ _ _ _ _ =>
  support_law_of_leaves (leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => rfl)
theorem simBody_keeps (L : ℕ) (a : Rho × Mat) (s : Pair) : Keeps (simBody H L a s) := fun _ _ _ _ _ _ =>
  support_law_of_leaves (leaves_bind_all _ fun _ => rfl)
theorem probeBody_keeps (fail : Bool) (A : Mat) (s : Pair) (b : Vec 6 Fq) : Keeps (probeBody H fail A s b) :=
  fun _ _ _ _ _ _ => support_law_of_leaves (leaves_bind_all _ fun _ => rfl)
theorem hybBody_keeps (L τ : ℕ) (a : Rho × Mat) (s : Pair) : Keeps (hybBody H L τ a s) := fun j => by
  unfold hybBody
  split_ifs
  · exact simBody_keeps H L a s j
  · exact realBody_keeps H a.2 s j
end Keeps

/-! ## One hop -/
section Hop
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : ℕ) (B : Forger (.plain H expandA))

/-- The body that draws its sample from `ν` at attempt `τ` and probes it there, and is hybrid `τ` elsewhere. -/
def midBody (τ : ℕ) (a : Rho × Mat) (s : Pair) (ν : PMF (Vec 6 Fq)) : Body := fun j =>
  if j = τ then fun J X P msg mu => sample ν >>= fun b => probeBody H true a.2 s b j J X P msg mu
  else hybBody H L τ a s j

theorem midBody_keeps (τ : ℕ) (a : Rho × Mat) (s : Pair) (ν : PMF (Vec 6 Fq)) : Keeps (midBody H L τ a s ν) := fun j => by
  unfold midBody
  split_ifs
  · exact fun _ _ _ _ _ => support_law_of_leaves (leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => rfl)
  · exact hybBody_keeps H L τ a s j

theorem test_mix (τ : ℕ) (a : Rho × Mat) (s : Pair) (ν : PMF (Vec 6 Fq)) :
    mean ν (fun b => runWin H expandA B (testBody H L τ a s b) a s) = runWin H expandA B (midBody H L τ a s ν) a s := by
  unfold runWin
  refine mix H _ ν (fun b => testBody H L τ a s b) (midBody H L τ a s ν) τ (fun b j hj => ?_) (fun J X P msg mu => ?_) _ _ _
  · simp only [testBody, midBody, hybBody, hj, if_false]
  · simp only [midBody, testBody, if_true, lt_irrefl, if_false]
    rw [Gyre.Online.law_bind, Gyre.Online.law_sample]

theorem mid_mean (τ : ℕ) (a : Rho × Mat) (s : Pair) (ν : PMF (Vec 6 Fq)) (J : Piece) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) (msg mu : Bytes) (g : _ → ℝ≥0∞) :
    mean (law (lazy (midBody H L τ a s ν) τ J X none P msg mu)) g =
      mean ν fun b => mean (law (lazy (probeBody H true a.2 s b) τ J X none P msg mu)) g := by
  simp only [law_lazy, mean_bind, midBody, if_true]
  rw [mean_comm]
  refine congrArg _ (funext fun x => ?_)
  rw [Gyre.Online.law_bind, Gyre.Online.law_sample, mean_bind]

theorem one_hop (ho : OneLaw) (hu : UniformView) (hL : 6 ≤ L) (τ : ℕ) :
    hybrid H expandA L B τ + onFlat H expandA L B τ ≤
      hybrid H expandA L B (τ + 1) + onTrue H expandA L B τ + Gyre.Online.meanLoss expandA false L := by
  unfold hybrid onFlat onTrue Gyre.Online.meanLoss Gyre.Online.overKeys
  simp only [← mean_add]
  refine mean_mono _ fun rho _ => ?_
  simp only [Bool.false_eq_true, if_false, zero_mul, add_zero]
  rw [← mean_add_const]
  refine mean_mono _ fun s hk => ?_
  have e : (mean maskKey fun e => runWin H expandA B (testBody H L τ (rho, expandA rho) s (Common.image (expandA rho) e))
      (rho, expandA rho) s) = mean (maskKey.map (Common.image (expandA rho))) fun b =>
        runWin H expandA B (testBody H L τ (rho, expandA rho) s b) (rho, expandA rho) s :=
    (mean_map maskKey (Common.image (expandA rho)) fun b =>
      runWin H expandA B (testBody H L τ (rho, expandA rho) s b) (rho, expandA rho) s).symm
  rw [e, test_mix, test_mix]
  refine hop H _ (τ := τ) (F1 := hybBody H L τ (rho, expandA rho) s) (F2 := midBody H L τ (rho, expandA rho) s (unif _))
    (F3 := hybBody H L (τ + 1) (rho, expandA rho) s) (F4 := midBody H L τ (rho, expandA rho) s (maskKey.map (Common.image (expandA rho))))
    (fun j hj => ⟨?_, ?_, ?_⟩) ?_ (fun J X P msg ψ hψ => ?_) _ _
  · funext J X P msg mu; simp only [midBody, hj, if_false]
  · have : j < τ + 1 ↔ j < τ := by omega
    funext J X P msg mu; simp only [hybBody, this]
  · funext J X P msg mu; simp only [midBody, hj, if_false]
  · intro F hF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl
    · exact hybBody_keeps H L τ _ s
    · exact midBody_keeps H L τ _ s _
    · exact hybBody_keeps H L (τ + 1) _ s
    · exact midBody_keeps H L τ _ s _
  · have step := maskStep ho hu H L (rho, expandA rho) s J X P msg τ ψ (Stock.key_short hk) hL hψ
    dsimp only at step ⊢
    have h1 : lazy (hybBody H L τ (rho, expandA rho) s) τ = lazy (realBody H (expandA rho) s) τ :=
      lazy_congr (by simp only [hybBody, lt_irrefl, if_false])
    have h3 : lazy (hybBody H L (τ + 1) (rho, expandA rho) s) τ = lazy (simBody H L (rho, expandA rho) s) τ :=
      lazy_congr (by simp only [hybBody, Nat.lt_succ_self, if_true])
    rw [h1, h3, mid_mean, mid_mean, mean_map]
    exact step
end Hop

/-! ## The chain, and the end -/
section Chain
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : ℕ) (B : Forger (.plain H expandA))

theorem stock_eq : (World.plain H expandA).euf65 true L (toStock _ L B) =
    (Gyre.Online.overKeys expandA (stockRun H expandA L B)).toReal := by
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

theorem last_hop (hi : InsideG) {N : ℕ} (hN : Starts _ B N) :
    hybrid H expandA L B N ≤ Gyre.Online.overKeys expandA (stockRun H expandA L B) :=
  mean_mono _ fun rho _ => mean_mono _ fun s _ => hi H expandA L N B (rho, expandA rho) s hN

theorem chain (ho : OneLaw) (hu : UniformView) {N : ℕ} (hN : Starts _ B N) (hL : 6 ≤ L) (n : ℕ) :
    (hybrid H expandA L B 0).toReal ≤ (hybrid H expandA L B n).toReal +
      ∑ τ ∈ range n, (World.plain H expandA).mlwe maskKey (maskTest _ L N B τ) +
        n * (Gyre.Online.meanLoss expandA false L).toReal := by
  induction n with
  | zero => simp
  | succ n ih =>
    have fin {x : ℝ≥0∞} (h : x ≤ 1) : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h
    have a1 (τ) : hybrid H expandA L B τ ≠ ⊤ :=
      fin (Gyre.Online.overKeys_le_one _ fun _ _ => runWin_le_one H expandA B _ _ _)
    have a2 : onTrue H expandA L B n ≠ ⊤ :=
      fin (Gyre.Online.overKeys_le_one _ fun _ _ => mean_le_one _ fun _ => runWin_le_one H expandA B _ _ _)
    have a3 : onFlat H expandA L B n ≠ ⊤ :=
      fin (Gyre.Online.overKeys_le_one _ fun _ _ => mean_le_one _ fun _ => runWin_le_one H expandA B _ _ _)
    have a4 := (Gyre.Online.meanLoss_eq expandA false L Common.Regularity.Main.meanFine.1).1
    have h := ENNReal.toReal_mono (by simp [a1, a2, a4]) (one_hop H expandA L B ho hu hL n)
    rw [ENNReal.toReal_add (a1 _) a3, ENNReal.toReal_add (by simp [a1, a2]) a4, ENNReal.toReal_add (a1 _) a2] at h
    rw [sum_range_succ, mlwe_eq H expandA L B hN n]
    push_cast
    linarith
end Chain

/-- **The second phase**, with the last hop as a premise. -/
theorem maskPhase_of (hi : InsideG) (ho : OneLaw) (hu : UniformView) : MaskPhase := by
  intro H expandA N L B hN hL
  have main := chain H expandA L B ho hu hN hL N
  have last : (hybrid H expandA L B N).toReal ≤ (Gyre.Online.overKeys expandA (stockRun H expandA L B)).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (Gyre.Online.overKeys_le_one _ fun _ _ =>
      mean_le_one _ fun _ => mul_le_one' (valid_le_one H _ _) (ind_le_one _))) (last_hop H expandA L B hi hN)
  rw [← game_eq H expandA L B hN, (Gyre.Online.meanLoss_eq expandA false L Common.Regularity.Main.meanFine.1).2] at main
  rw [← stock_eq] at last
  simp only [Bool.false_eq_true, if_false, add_zero] at main
  dsimp only
  rw [div_eq_mul_one_div (N : ℝ) (2 ^ 299)]
  generalize (1 : ℝ) / 2 ^ 299 = w at *
  rw [mul_add] at main
  linarith

/-- **The second phase.** -/
theorem maskPhase (ho : OneLaw) (hu : UniformView) : MaskPhase := maskPhase_of insideG ho hu

end Nunatak
