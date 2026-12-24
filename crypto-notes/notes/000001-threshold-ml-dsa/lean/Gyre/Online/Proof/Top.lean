import Gyre.Online.Proof.Hybrid
/-! # The chain of games -/
noncomputable section
namespace Gyre.Online
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
variable (H : Bytes → Out) (expandA : Rho → Mat) (strong : Bool) (L : ℕ) (B : Forger (.plain H expandA))

/-- The answers of the distinguisher for attempt `τ`, with `mid` at that attempt. -/
def around (a : Rho × Mat) (s : Pair) (τ : ℕ) (mid : Vec 6 Fq → Bytes → PMF (Shown × Option Sig)) : Answers := fun j d m =>
  let mu := muOf H (.of a (image a.2 s)) m
  if j < τ then own H L a.2 s mu else if j = τ then mid d mu else law (attempt (fixedHash H) a.2 s d mu)
/-- The chance of a win under these answers, for one seed and key. -/
def chanceAt (a : Rho × Mat) (s : Pair) (τ : ℕ) (mid : Vec 6 Fq → Bytes → PMF (Shown × Option Sig)) : ℝ≥0∞ :=
  val (around H L a s τ mid) (wins H (.of a (image a.2 s)) strong) (B (a, image a.2 s)) []
/-- The mean over seeds and keys. -/
def overKeys (g : Rho × Mat → Pair → ℝ≥0∞) : ℝ≥0∞ := mean (unif Rho) fun rho => mean Stock.key (g (rho, expandA rho))
/-- The game in which the first `τ` attempts are simulated. -/
def hybrid (τ : ℕ) : ℝ≥0∞ :=
  overKeys expandA fun a s => chanceAt H expandA strong L B a s τ fun d mu => law (attempt (fixedHash H) a.2 s d mu)
def onTrue (τ : ℕ) : ℝ≥0∞ := overKeys expandA fun a s =>
  chanceAt H expandA strong L B a s τ fun d mu => masks.bind fun m => probe H a.2 s (maskSample a.2 m) d mu
def onFlat (τ : ℕ) : ℝ≥0∞ := overKeys expandA fun a s => mean widening fun e =>
  chanceAt H expandA strong L B a s τ fun d mu => (unif _).bind fun b => probe H a.2 s (b + image a.2 e) d mu

attribute [local irreducible] play
theorem chanceAt_le_one (a s τ mid) : chanceAt H expandA strong L B a s τ mid ≤ 1 := val_le_one (wins_le_one _ _ _) _ _
theorem overKeys_le_one {g : Rho × Mat → Pair → ℝ≥0∞} (h : ∀ a s, g a s ≤ 1) : overKeys expandA g ≤ 1 :=
  mean_le_one _ fun _ => mean_le_one _ fun _ => h _ _

theorem law_matrix {α : Type} (k : Rho × Mat → Closed α) (φ : α → ℝ≥0∞) :
    mean (law ((World.plain H expandA).matrix.bind k)) φ = mean (unif Rho) fun rho => mean (law (k (rho, expandA rho))) φ :=
  (congrArg (mean · φ) (law_draw (unif Rho) fun rho => k (rho, expandA rho))).trans (mean_bind _ _ _)
theorem law_sample_mean {α β : Type} (p : PMF α) (k : α → Closed β) (φ : β → ℝ≥0∞) :
    mean (law (.draw p k)) φ = mean p fun b => mean (law (k b)) φ := by rw [law_draw, mean_bind]

theorem toMlwe_eq (τ : ℕ) (a : Rho × Mat) (b : Vec 6 Fq) :
    mean (law (toMlwe (.plain H expandA) strong L B τ a b)) ind = mean Stock.key fun s => mean widening fun e =>
      chanceAt H expandA strong L B a s τ fun d mu => probe H a.2 s (b + image a.2 e) d mu := by
  refine (law_sample_mean _ _ _).trans (congrArg _ (funext fun s => (law_sample_mean _ _ _).trans
    (congrArg _ (funext fun e => ?_))))
  refine (mean_ind_true _).trans ((play_eq H expandA strong B a s _).trans ?_)
  unfold chanceAt
  congr 1
  funext j d m
  unfold around
  dsimp only
  split_ifs <;> rfl

theorem chanceAt_linear {γ : Type} (ν : PMF γ) (a s τ) (mid : γ → Vec 6 Fq → Bytes → PMF (Shown × Option Sig)) :
    mean ν (fun b => chanceAt H expandA strong L B a s τ (mid b)) =
      chanceAt H expandA strong L B a s τ fun d mu => ν.bind fun b => mid b d mu :=
  val_linear ν (fun b => around H L a s τ (mid b)) τ (fun b j hj => by funext d m; simp only [around, if_neg hj])
    (fun d m => by simp only [around, lt_irrefl, if_false, if_true]) _ _

theorem mlwe_eq (hw : Widens) (τ : ℕ) : (World.plain H expandA).mlwe65 (toMlwe _ strong L B τ) =
    (onTrue H expandA strong L B τ).toReal - (onFlat H expandA strong L B τ).toReal := by
  refine congrArg₂ (fun x y : ℝ≥0∞ => x.toReal - y.toReal) ?_ ?_
  · refine (mean_ind_true _).symm.trans ((law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
    refine (law_sample_mean _ _ _).trans ?_
    refine (congrArg _ (funext fun s' => toMlwe_eq H expandA strong L B τ _ _)).trans ((mean_comm _ _ _).trans ?_)
    refine congrArg _ (funext fun s => ?_)
    dsimp only
    rw [← chanceAt_linear]
    have := congrArg (mean · fun b => chanceAt H expandA strong L B (rho, expandA rho) s τ
      fun d mu => probe H (expandA rho) s b d mu) (hw (expandA rho))
    simpa only [mean_bind, mean_map] using this
  · refine (mean_ind_true _).symm.trans ((law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
    refine (law_sample_mean _ _ _).trans ?_
    refine (congrArg _ (funext fun b => toMlwe_eq H expandA strong L B τ _ _)).trans ((mean_comm _ _ _).trans ?_)
    refine congrArg _ (funext fun s => (mean_comm _ _ _).trans (congrArg _ (funext fun e => ?_)))
    exact chanceAt_linear H expandA strong L B _ _ s τ fun b d mu => probe H (expandA rho) s (b + image (expandA rho) e) d mu

theorem game_eq : (World.plain H expandA).Pr (game _ strong B) = (hybrid H expandA strong L B 0).toReal := by
  refine congrArg ENNReal.toReal ?_
  refine (mean_ind_true _).symm.trans ((law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
  refine (law_sample_mean _ _ _).trans (congrArg _ (funext fun s => ?_))
  refine (mean_ind_true _).trans ((play_eq H expandA strong B _ s _).trans ?_)
  unfold chanceAt
  congr 1
  funext j d m
  simp only [around, Nat.not_lt_zero, if_false, ite_self]
  rfl

/-- The loss of one step, over the seed. -/
def meanLoss : ℝ≥0∞ := mean (unif Rho) fun rho =>
  .ofReal (stepLoss (expandA rho)) + (if strong then 1 else 0) * (L * 2⁻¹ ^ 25600)

theorem one_hop (hs : Step) (hL : 6 ≤ L) (τ : ℕ) : hybrid H expandA strong L B τ + onFlat H expandA strong L B τ ≤
    hybrid H expandA strong L B (τ + 1) + onTrue H expandA strong L B τ + meanLoss expandA strong L := by
  unfold hybrid onFlat onTrue meanLoss overKeys
  simp only [← mean_add]
  refine mean_mono _ fun rho _ => ?_
  rw [← mean_add_const]
  refine mean_mono _ fun s hk => ?_
  rw [← mean_const widening (chanceAt H expandA strong L B _ s τ _), ← mean_add]
  refine mean_le _ fun e _ => hop (τ := τ) (wins_le_one _ _ _) (wins_entry _ _ _) (fun j hj => ⟨?_, ?_, ?_⟩)
    (fun d m φ g h1 h2 h3 => ?_) _ _
  · funext d m; simp only [around, if_neg hj]
  · funext d m
    have : j < τ + 1 ↔ j < τ := by omega
    simp only [around, if_neg hj, this, ite_self]
  · funext d m; simp only [around, if_neg hj]
  · simp only [around, lt_irrefl, if_false, if_true, Nat.lt_succ_self]
    exact hs H L _ s _ d _ φ (fun v σ => g ((v, none)) σ) _ (Stock.key_short hk) hL h1 (fun v σ => h2 (v, none) σ)
      fun v => h3 (v, none)

/-- The stock game that the reduction plays. -/
def stockWin : ℝ≥0∞ := overKeys expandA fun a s =>
  mean (law ((toStock (.plain H expandA) L B (a, image a.2 s)).serve
    (((World.plain H expandA).mldsa true Stock.key L 55).oracle (a, s)) [])) fun r =>
    wins H (.of a (image a.2 s)) strong r.1 r.2

theorem last_hop (hi : Inside) {N : ℕ} (hN : Starts _ B N) : hybrid H expandA strong L B N ≤ stockWin H expandA strong L B := by
  refine mean_mono _ fun rho _ => mean_mono _ fun s _ => le_trans (le_of_eq ?_) (hi H expandA L strong B _ s)
  refine val_capped _ _ N (hN _) fun j hj => ?_
  funext d m
  simp only [around, if_pos (show j < N by simpa using hj)]

theorem stock_eq : (if strong then (World.plain H expandA).suf65 true L (toStock _ L B)
    else (World.plain H expandA).euf65 true L (toStock _ L B)) = (stockWin H expandA strong L B).toReal := by
  cases strong <;>
  · refine congrArg ENNReal.toReal ?_
    refine (mean_ind_true _).symm.trans ((congrArg (fun z => mean (law z) ind) (Law.bind_assoc ..)).trans ?_)
    refine (law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_))
    refine (law_sample_mean _ _ _).trans (congrArg _ (funext fun s => ?_))
    refine (congrArg (mean · ind) (law_bind' ((toStock (.plain H expandA) L B ((rho, expandA rho), image (expandA rho) s)).serve
      (((World.plain H expandA).mldsa true Stock.key L 55).oracle ((rho, expandA rho), s)) []) _)).trans
      ((mean_bind _ _ _).trans (congrArg _ (funext fun r => ?_)))
    refine (congrArg (mean · ind) (law_bind' (accepts (fixedHash H) 55 _ r.1.1 r.1.2) _)).trans ?_
    dsimp only [wins, valid]
    rw [mean_bind, ← mean_ind_true, ← mean_mul_const]
    exact congrArg _ (funext fun b => by rw [← ind_and]; exact (congrArg (mean · ind) (law_ret _)).trans (mean_pure _ _))

theorem meanLoss_eq (hf : ∀ A, 0 ≤ fine A) : meanLoss expandA strong L ≠ ⊤ ∧ (meanLoss expandA strong L).toReal =
    (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + 1 / 2 ^ 299 + if strong then (L : ℝ) / 2 ^ 25600 else 0 := by
  have h0 (A : Mat) : 0 ≤ stepLoss A := add_nonneg (le_min zero_le_one (mul_nonneg (by norm_num) (hf A))) (by positivity)
  have hc : ((if strong then 1 else 0 : ℝ≥0∞) * (L * 2⁻¹ ^ 25600)) = .ofReal (if strong then (L : ℝ) / 2 ^ 25600 else 0) := by
    cases strong
    · simp
    · simp only [if_true, one_mul]
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, div_eq_mul_inv, ENNReal.inv_pow]
  have hm : mean (unif Rho) (fun rho => ENNReal.ofReal (stepLoss (expandA rho))) = .ofReal (𝔼 rho, stepLoss (expandA rho)) := by
    rw [mean_unif, expect_eq_sum_div_card, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => h0 _, ENNReal.ofReal_natCast, card_univ]
  have hG : (0 : ℝ) ≤ if strong then (L : ℝ) / 2 ^ 25600 else 0 := by split_ifs <;> positivity
  unfold meanLoss
  rw [mean_add_const, hm, hc, ← ENNReal.ofReal_add (expect_nonneg fun _ _ => h0 _) hG]
  refine ⟨ENNReal.ofReal_ne_top, ?_⟩
  rw [ENNReal.toReal_ofReal (add_nonneg (expect_nonneg fun _ _ => h0 _) hG)]
  simp only [stepLoss, expect_add_distrib, expect_const univ_nonempty]

theorem chain (hs : Step) (hw : Widens) (hf : ∀ A, 0 ≤ fine A) (hL : 6 ≤ L) (n : ℕ) :
    (hybrid H expandA strong L B 0).toReal ≤ (hybrid H expandA strong L B n).toReal +
      ∑ τ ∈ range n, (World.plain H expandA).mlwe65 (toMlwe _ strong L B τ) + n * (meanLoss expandA strong L).toReal := by
  induction n with
  | zero => simp
  | succ n ih =>
    have fin {x : ℝ≥0∞} (h : x ≤ 1) : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h
    have a1 (τ) : hybrid H expandA strong L B τ ≠ ⊤ := fin (overKeys_le_one _ fun _ _ => chanceAt_le_one ..)
    have a2 : onTrue H expandA strong L B n ≠ ⊤ := fin (overKeys_le_one _ fun _ _ => chanceAt_le_one ..)
    have a3 : onFlat H expandA strong L B n ≠ ⊤ := fin (overKeys_le_one _ fun _ _ => mean_le_one _ fun _ => chanceAt_le_one ..)
    have a4 := (meanLoss_eq expandA strong L hf).1
    have h := ENNReal.toReal_mono (by simp [a1, a2, a4]) (one_hop H expandA strong L B hs hL n)
    rw [ENNReal.toReal_add (a1 _) a3, ENNReal.toReal_add (by simp [a1, a2]) a4, ENNReal.toReal_add (a1 _) a2] at h
    rw [sum_range_succ, mlwe_eq H expandA strong L B hw n]
    push_cast
    linarith

theorem unforgeable_of (hs : Step) (hw : Widens) (hi : Inside) (hf : ∀ A, 0 ≤ fine A) : Unforgeable := by
  intro H expandA N L B hN hL
  have main (strong : Bool) := chain H expandA strong L B hs hw hf hL N
  have last (strong : Bool) : (hybrid H expandA strong L B N).toReal ≤ (stockWin H expandA strong L B).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
      (overKeys_le_one _ fun _ _ => mean_le_one _ fun _ => wins_le_one ..)) (last_hop H expandA strong L B hi hN)
  have h1 := main false; have h2 := main true
  have l1 := last false; have l2 := last true
  rw [← game_eq, (meanLoss_eq expandA _ L hf).2] at h1 h2
  rw [← stock_eq] at l1 l2
  simp only [Bool.false_eq_true, if_false, if_true] at h1 h2 l1 l2
  dsimp only
  rw [mul_div_assoc (N : ℝ) L, div_eq_mul_one_div (N : ℝ) (2 ^ 299)]
  generalize (L : ℝ) / 2 ^ 25600 = z at *
  generalize (1 : ℝ) / 2 ^ 299 = w at *
  rw [mul_add, mul_add] at h1 h2
  exact ⟨by linarith, by linarith⟩
end Gyre.Online
