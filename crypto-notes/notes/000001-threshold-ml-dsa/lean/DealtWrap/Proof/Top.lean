import DealtWrap.Proof.Step
/-! # The chain of games -/
noncomputable section
namespace DealtWrap
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open Gyre.Online (Closed Short law_bind law_sample masks maskSample widening geo normRate wins muOf overKeys overKeys_le_one
  law_matrix law_sample_mean wins_le_one wins_entry)
open LowerBounds.Exact (law fixedHash)
open Form (val Law)
open scoped BigOperators ENNReal
variable (H : Bytes → Out) (expandA : Rho → Mat) (strong : Bool) (L : ℕ) (B : form.Forger (.plain H expandA))

/-- The answers with the first `τ` queries simulated, `mid` at query `τ`, and true ones later. -/
def around (a : Rho × Mat) (s : Pair) (τ : ℕ) (mid : form.Law) : ℕ → form.Law := fun j =>
  let pk := PK.of a (image a.2 s)
  if j < τ then (simulated (fixedHash H) L a.2 (image a.2 s) (Stock.sign (fixedHash H) 55 L a s)).law H pk j
  else if j = τ then mid else (real (fixedHash H) a.2 s).law H pk j
def chanceAt (a : Rho × Mat) (s : Pair) (τ : ℕ) (mid : form.Law) : ℝ≥0∞ :=
  val (around H L a s τ mid) (wins H (.of a (image a.2 s)) strong) (B (a, image a.2 s)) ⟨[], []⟩
/-- The answers on a value drawn from `ν`. -/
def probed (a : Rho × Mat) (s : Pair) (τ : ℕ) {γ : Type} (ν : PMF γ) (b : γ → Vec 6 Fq) : form.Law :=
  let f x := (probe (fixedHash H) a.2 s (b x)).law H (PK.of a (image a.2 s)) τ
  ⟨fun k m => ν.bind fun x => (f x).sign k m, fun k => ν.bind fun x => (f x).spoil k⟩
def hybrid (τ : ℕ) : ℝ≥0∞ := overKeys expandA fun a s =>
  chanceAt H expandA strong L B a s τ ((real (fixedHash H) a.2 s).law H (.of a (image a.2 s)) τ)
def onTrue (τ : ℕ) : ℝ≥0∞ := overKeys expandA fun a s =>
  chanceAt H expandA strong L B a s τ (probed H a s τ masks (maskSample a.2))
def onFlat (τ : ℕ) : ℝ≥0∞ := overKeys expandA fun a s => mean widening fun e =>
  chanceAt H expandA strong L B a s τ (probed H a s τ (unif _) (· + image a.2 e))

attribute [local irreducible] Form.play
theorem chanceAt_le_one (a s τ mid) : chanceAt H expandA strong L B a s τ mid ≤ 1 := Form.val_le_one (wins_le_one _ _ _) _ _

theorem toMlwe_eq (τ : ℕ) (a : Rho × Mat) (b : Vec 6 Fq) :
    mean (law (toMlwe (.plain H expandA) strong L B τ a b)) ind = mean Stock.key fun s => mean widening fun e =>
      chanceAt H expandA strong L B a s τ ((probe (fixedHash H) a.2 s (b + image a.2 e)).law H (.of a (image a.2 s)) τ) := by
  refine (law_sample_mean _ _ _).trans (congrArg _ (funext fun s => (law_sample_mean _ _ _).trans
    (congrArg _ (funext fun e => ?_))))
  refine (mean_ind_true _).trans ((Form.play_eq H expandA strong B a s _).trans ?_)
  unfold chanceAt
  congr 1
  funext j
  unfold around Form.Answers.law
  dsimp only
  split_ifs with h1 h2
  · rfl
  · subst h2; rfl
  · rfl

theorem chanceAt_linear {γ : Type} (ν : PMF γ) (a s τ) (b : γ → Vec 6 Fq) :
    mean ν (fun x => chanceAt H expandA strong L B a s τ ((probe (fixedHash H) a.2 s (b x)).law H (.of a (image a.2 s)) τ)) =
      chanceAt H expandA strong L B a s τ (probed H a s τ ν b) :=
  Form.val_linear ν (fun x => around H L a s τ ((probe (fixedHash H) a.2 s (b x)).law H (.of a (image a.2 s)) τ)) τ
    (fun b j hj => by simp only [around, if_neg hj]) (fun k m => by simp only [around, lt_irrefl, if_false, if_true]; rfl)
    (fun k => by simp only [around, lt_irrefl, if_false, if_true]; rfl) _ _

theorem mlwe_eq (τ : ℕ) : (World.plain H expandA).mlwe65 (toMlwe _ strong L B τ) =
    (onTrue H expandA strong L B τ).toReal - (onFlat H expandA strong L B τ).toReal := by
  refine congrArg₂ (fun x y : ℝ≥0∞ => x.toReal - y.toReal) ?_ ?_
  · refine (mean_ind_true _).symm.trans ((law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
    refine (law_sample_mean _ _ _).trans ?_
    refine (congrArg _ (funext fun s' => toMlwe_eq H expandA strong L B τ _ _)).trans ((mean_comm _ _ _).trans ?_)
    refine congrArg _ (funext fun s => ?_)
    dsimp only
    rw [← chanceAt_linear]
    have := congrArg (mean · fun b => chanceAt H expandA strong L B (rho, expandA rho) s τ
      ((probe (fixedHash H) (expandA rho) s b).law H (.of (rho, expandA rho) (image (expandA rho) s)) τ))
      (Gyre.Online.widens (expandA rho))
    simpa only [mean_bind, mean_map] using this
  · refine (mean_ind_true _).symm.trans ((law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
    refine (law_sample_mean _ _ _).trans ?_
    refine (congrArg _ (funext fun b => toMlwe_eq H expandA strong L B τ _ _)).trans ((mean_comm _ _ _).trans ?_)
    refine congrArg _ (funext fun s => (mean_comm _ _ _).trans (congrArg _ (funext fun e => ?_)))
    exact chanceAt_linear H expandA strong L B _ _ s τ fun b => b + image (expandA rho) e

theorem game_eq : (World.plain H expandA).Pr (game _ strong B) = (hybrid H expandA strong L B 0).toReal := by
  refine congrArg ENNReal.toReal ?_
  refine (mean_ind_true _).symm.trans ((law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
  refine (law_sample_mean _ _ _).trans (congrArg _ (funext fun s => ?_))
  refine (mean_ind_true _).trans ((Form.play_eq H expandA strong B _ s _).trans ?_)
  unfold chanceAt
  congr 1
  funext j
  simp only [around, Nat.not_lt_zero, if_false]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- The loss of one step, over the seed. -/
def meanLoss : ℝ≥0∞ := mean (unif Rho) fun rho =>
  .ofReal (stepLoss (expandA rho)) + (if strong then 1 else 0) * (L * 2⁻¹ ^ 25600)

/-- The facts on one attempt and on the numbers. -/
structure Needs (L : ℕ) : Prop where
  (one : OneMass) (flat : UniformView) (rare : Rare) (range : 1 ≤ nu ∧ nu ≤ 2.04) (passes : 1 ≤ L)
  (coin : nu ≤ geo L normRate) (fine : ∀ A, 0 ≤ fine A)

theorem one_hop (h : Needs L) (τ : ℕ) : hybrid H expandA strong L B τ + onFlat H expandA strong L B τ ≤
    hybrid H expandA strong L B (τ + 1) + onTrue H expandA strong L B τ + meanLoss expandA strong L := by
  unfold hybrid onFlat onTrue meanLoss overKeys
  simp only [← mean_add]
  refine mean_mono _ fun rho _ => ?_
  rw [← mean_add_const]
  refine mean_mono _ fun s hk => ?_
  rw [← mean_const widening (chanceAt H expandA strong L B _ s τ _), ← mean_add]
  refine mean_le _ fun e _ => ?_
  have ones {x y z w d : ℝ≥0∞} (h : x + 1 * y ≤ 1 * z + 1 * w + d) : x + y ≤ z + w + d := by simpa only [one_mul] using h
  refine ones (Form.hop (F := form) (τ := τ) 0 le_rfl (wins_le_one _ _ _) (wins_entry _ _ _) (fun j hj => ⟨?_, ?_, ?_⟩)
    (fun k m φ g h1 h2 h3 => ?_) (fun k φ h1 h2 => ?_) _ _)
  · simp only [around, if_neg hj]
  · have : j < τ + 1 ↔ j < τ := by omega
    simp only [around, if_neg hj, this]
    split_ifs with _ e
    · rfl
    · subst e; rfl
    · rfl
  · simp only [around, if_neg hj]
  · simp only [around, lt_irrefl, if_false, if_true, Nat.lt_succ_self, one_mul]
    exact signStep H L _ s k _ φ h.one h.flat h.rare h.range (Stock.key_short hk) h.passes h.coin (h.fine _) _ τ m g _ h1 h2 h3
  · simp only [around, lt_irrefl, if_false, if_true, Nat.lt_succ_self, one_mul]
    refine le_add_right (le_of_eq ((add_comm _ _).trans (congrArg₂ (· + ·) (spoilStep _ s k h.flat _ φ h2) ?_)))
    refine congrArg (mean · φ) ?_
    exact (law_bind _ _).trans (by rw [law_sample]; rfl)

theorem last_hop {N : ℕ} (hN : form.Starts _ B N) : hybrid H expandA strong L B N ≤ overKeys expandA
    (Form.stockAt H expandA strong L B fun hash pk signer => simulated hash L pk.1.2 pk.2 signer) := by
  refine mean_mono _ fun rho _ => mean_mono _ fun s _ => le_trans (le_of_eq ?_)
    (Form.inside H expandA strong L B _ (rho, expandA rho) s (sim H L _ _) (follows H L _ _ _) (follows H L _ _ _))
  refine Form.val_capped _ _ N (hN _) fun j hj => ?_
  simp only [around, if_pos (show j < N by simpa [Form.State.count] using hj)]
  rfl

theorem meanLoss_eq (hf : ∀ A, 0 ≤ fine A) : meanLoss expandA strong L ≠ ⊤ ∧ (meanLoss expandA strong L).toReal =
    (𝔼 rho, min 1 (1.02 * fine (expandA rho))) + 1 / 2 ^ 299 + if strong then (L : ℝ) / 2 ^ 25600 else 0 := by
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

theorem chain (h : Needs L) (n : ℕ) : (hybrid H expandA strong L B 0).toReal ≤ (hybrid H expandA strong L B n).toReal +
      ∑ τ ∈ range n, (World.plain H expandA).mlwe65 (toMlwe _ strong L B τ) + n * (meanLoss expandA strong L).toReal := by
  induction n with
  | zero => simp
  | succ n ih =>
    have fin {x : ℝ≥0∞} (h : x ≤ 1) : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h
    have a1 (τ) : hybrid H expandA strong L B τ ≠ ⊤ := fin (overKeys_le_one _ fun _ _ => chanceAt_le_one ..)
    have a2 : onTrue H expandA strong L B n ≠ ⊤ := fin (overKeys_le_one _ fun _ _ => chanceAt_le_one ..)
    have a3 : onFlat H expandA strong L B n ≠ ⊤ := fin (overKeys_le_one _ fun _ _ => mean_le_one _ fun _ => chanceAt_le_one ..)
    have a4 := (meanLoss_eq expandA strong L h.fine).1
    have h := ENNReal.toReal_mono (by simp [a1, a2, a4]) (one_hop H expandA strong L B h n)
    rw [ENNReal.toReal_add (a1 _) a3, ENNReal.toReal_add (by simp [a1, a2]) a4, ENNReal.toReal_add (a1 _) a2] at h
    rw [sum_range_succ, mlwe_eq H expandA strong L B n]
    push_cast
    linarith

theorem unforgeable_of (h : ∀ L, 3 ≤ L → Needs L) : Unforgeable := by
  intro H expandA N L B hN hL
  have hf := (h L hL).fine
  have main (strong : Bool) := chain H expandA strong L B (h L hL) N
  have last (strong : Bool) := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
      (overKeys_le_one _ fun _ _ => Form.stockAt_le_one ..)) (last_hop H expandA strong L B hN)
  have h1 := main false; have h2 := main true
  have l1 := last false; have l2 := last true
  rw [← game_eq, (meanLoss_eq expandA _ L hf).2] at h1 h2
  rw [← Form.stock_eq] at l1 l2
  simp only [Bool.false_eq_true, if_false, if_true] at h1 h2 l1 l2
  dsimp only
  rw [mul_div_assoc (N : ℝ) L, div_eq_mul_one_div (N : ℝ) (2 ^ 299)]
  generalize (L : ℝ) / 2 ^ 25600 = z at *
  generalize (1 : ℝ) / 2 ^ 299 = w at *
  rw [mul_add, mul_add] at h1 h2
  unfold toStock
  exact ⟨by linarith, by linarith⟩
end DealtWrap
