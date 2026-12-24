import Gyre.Band.Proof.Inside
import Gyre.Online.Proof.Top
/-! # The chain of games -/
noncomputable section
namespace Gyre.Band
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open Gyre.Online
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
variable (H : Bytes → Out) (expandA : Rho → Mat) (strong : Bool) (L : ℕ) (B : Forger (.plain H expandA))

/-- A change of the answer to attempt `τ` alone. -/
theorem hop₂ {Sh : Type} {last : Bytes × Sig → Log → ℝ≥0∞} {f f' : AnswersOf Sh} {τ : ℕ} {δ G : ℝ≥0∞}
    (hl : ∀ o l, last o l ≤ 1)
    (he : ∀ m σ log pre o, last o (pre ++ (m, none) :: log) ≤ last o (pre ++ (m, some σ) :: log) + G * ind (o = (m, σ)))
    (h : ∀ j, j ≠ τ → f' j = f j)
    (hs : ∀ d m (φ : Sh × Option Sig → ℝ≥0∞) (g : Sh → Sig → ℝ≥0∞), (∀ r, φ r ≤ 1) →
      (∀ y σ, φ (y, none) ≤ φ (y, some σ) + g y σ) → (∀ y, ∑' σ, g y σ ≤ G) →
      mean (f τ d m) φ ≤ mean (f' τ d m) φ + δ) (p : RunOf Sh) (log : Log) :
    val f last p log ≤ val f' last p log + δ := by
  have := hop (f1 := f) (f2 := f) (f3 := f') (f4 := f) (δ := δ) hl he (fun j hj => ⟨rfl, h j hj, rfl⟩)
    (fun d m φ g h1 h2 h3 => (add_le_add (hs d m φ g h1 h2 h3) le_rfl).trans_eq (add_right_comm ..)) p log
  rw [add_right_comm] at this
  exact (ENNReal.add_le_add_iff_right (le_one_ne_top (val_le_one hl p log))).1 this

theorem serve_val {Sh : Type} (h : (x : Empty ⊕ Ask) → Log → Closed (Two (fun _ : Empty => Unit) (fun _ => Sh) x × Log))
    (fin : (Bytes × Sig) × Log → Closed Prop) (ans : Vec 6 Fq → Bytes → Closed (Sh × Option Sig))
    (hh : ∀ x log, h (.inr x) log = (ans x.1 x.2).bind fun r => .ret (r.1, (x.2, r.2) :: log)) (p : RunOf Sh)
    (log : Log) : mean (law ((p.serve h log).bind fin)) ind =
      val (fun _ d m => law (ans d m)) (fun o l => mean (law (fin (o, l))) ind) p log := by
  induction p generalizing log with
  | ret o => rfl
  | draw p k ih =>
    refine (congrArg (mean · ind) (law_draw p _)).trans ?_
    rw [mean_bind]; exact congrArg _ (funext fun b => ih b log)
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    simp only [Online.val, ← ih, Prog.serve, hh, Law.bind_assoc]
    rw [law_bind', mean_bind]; rfl

/-- The game in which the first `τ` attempts are simulated, at one seed. -/
def atSeed (τ : ℕ) (rho : Rho) : ℝ≥0∞ := mean Stock.key fun s =>
  val (fun j d m => if j < τ then own H L (expandA rho) s d (muOf H (.of (rho, expandA rho) (image (expandA rho) s)) m)
      else law (attempt (fixedHash H) (expandA rho) s d (muOf H (.of (rho, expandA rho) (image (expandA rho) s)) m)))
    (wins H (.of (rho, expandA rho) (image (expandA rho) s)) strong) (B ((rho, expandA rho), image (expandA rho) s)) []
def hybrid (τ : ℕ) : ℝ≥0∞ := mean (unif Rho) (atSeed H expandA strong L B τ)

theorem game_eq : (World.plain H expandA).Pr (game _ strong B) = (hybrid H expandA strong L B 0).toReal := by
  refine congrArg ENNReal.toReal ?_
  refine (mean_ind_true _).symm.trans ((law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
  refine (law_sample_mean _ _ _).trans (congrArg _ (funext fun s => ?_))
  refine (serve_val _ _ (fun d m => attempt (fixedHash H) (expandA rho) s d
    (muOf H (.of (rho, expandA rho) (image (expandA rho) s)) m)) (fun _ _ => rfl) _ _).trans ?_
  simp only [Nat.not_lt_zero, if_false]
  congr 1
  funext o l
  refine (congrArg (mean · ind)
    (law_bind' (accepts (fixedHash H) 55 (.of (rho, expandA rho) (image (expandA rho) s)) o.1 o.2) _)).trans ?_
  rw [mean_bind, wins, valid, ← mean_ind_true, ← mean_mul_const]
  exact congrArg _ (funext fun b => by rw [← ind_and]; exact (congrArg (mean · ind) (law_ret _)).trans (mean_pure _ _))

/-- The chance that a discarded answer is the forgery. -/
def discard : ℝ := if strong then (L : ℝ) / 2 ^ 25600 else 0
theorem discard_nonneg : 0 ≤ discard strong L := by unfold discard; split_ifs <;> positivity
theorem discard_eq : ((if strong then 1 else 0 : ℝ≥0∞) * (L * 2⁻¹ ^ 25600)) = .ofReal (discard strong L) := by
  unfold discard
  cases strong
  · simp
  · simp only [if_true, one_mul]
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, div_eq_mul_inv, ENNReal.inv_pow]
theorem loss_nonneg (A : Mat) : 0 ≤ irregular A + 7 / 4 * fine A :=
  add_nonneg (irregular_nonneg A) (mul_nonneg (by norm_num) (Common.Regularity.Main.meanFine.1 A))
theorem stepLoss_nonneg (A : Mat) : 0 ≤ stepLoss A := add_nonneg (le_min zero_le_one (loss_nonneg A)) (by positivity)

theorem one_hop (hone : OneMass) (hL : 6 ≤ L) (rho : Rho) (τ : ℕ) : atSeed H expandA strong L B τ rho ≤
    atSeed H expandA strong L B (τ + 1) rho + .ofReal (stepLoss (expandA rho) + discard strong L) := by
  unfold atSeed
  rw [← mean_add_const, ENNReal.ofReal_add (stepLoss_nonneg _) (discard_nonneg ..), ← discard_eq]
  refine mean_mono _ fun s hk => hop₂ (τ := τ) (wins_le_one _ _ _) (wins_entry _ _ _) (fun j hj => ?_)
    (fun d m φ g h1 h2 h3 => ?_) _ _
  · have : j < τ + 1 ↔ j < τ := by omega
    simp only [this]
  · simp only [lt_irrefl, if_false, if_true, Nat.lt_succ_self]
    exact step H L _ s d _ hone (Stock.key_short hk) hL φ g _ h1 h2 h3

theorem chain (hone : OneMass) (hL : 6 ≤ L) (rho : Rho) (n : ℕ) : atSeed H expandA strong L B 0 rho ≤
    atSeed H expandA strong L B n rho + n * .ofReal (stepLoss (expandA rho) + discard strong L) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ih.trans ((add_le_add (one_hop H expandA strong L B hone hL rho n) le_rfl).trans_eq ?_)
    push_cast
    ring

/-- The loss of `N` steps at one matrix. -/
def lossAt (N : ℕ) (A : Mat) : ℝ := min 1 (N * (irregular A + 7 / 4 * fine A)) + N * (1 / 2 ^ 299 + discard strong L)
theorem lossAt_nonneg (N : ℕ) (A : Mat) : 0 ≤ lossAt strong L N A :=
  add_nonneg (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (loss_nonneg A)))
    (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by positivity) (discard_nonneg ..)))

theorem tight (hone : OneMass) (hL : 6 ≤ L) (rho : Rho) (N : ℕ) : atSeed H expandA strong L B 0 rho ≤
    atSeed H expandA strong L B N rho + .ofReal (lossAt strong L N (expandA rho)) := by
  rcases le_total 1 (N * (irregular (expandA rho) + 7 / 4 * fine (expandA rho))) with h | h
  · refine (mean_le_one _ fun s => val_le_one (wins_le_one _ _ _) _ _).trans (le_add_left ?_)
    rw [lossAt, min_eq_left h]
    exact ENNReal.one_le_ofReal.2 (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by positivity) (discard_nonneg ..))))
  · refine (chain H expandA strong L B hone hL rho N).trans (add_le_add le_rfl ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), lossAt, min_eq_right h, stepLoss, ← mul_add,
      add_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add (min_le_right _ _) le_rfl) (Nat.cast_nonneg _))

/-- The stock game that the reduction plays. -/
def stockWin : ℝ≥0∞ := overKeys expandA fun a s =>
  mean (law ((toStock (.plain H expandA) L B (a, image a.2 s)).serve
    (((World.plain H expandA).mldsa true Stock.key L 55).oracle (a, s)) [])) fun r =>
    wins H (.of a (image a.2 s)) strong r.1 r.2

theorem last_hop {N : ℕ} (hN : Starts _ B N) : hybrid H expandA strong L B N ≤ stockWin H expandA strong L B := by
  refine mean_mono _ fun rho _ => mean_mono _ fun s _ => le_trans (le_of_eq ?_) (inside H expandA L strong B _ s)
  refine val_capped _ _ N (hN _) fun j hj => ?_
  funext d m
  simp only [if_pos (show j < N by simpa using hj)]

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

theorem unforgeable_of (hone : OneMass) : Unforgeable := by
  intro H expandA N L B hN hL
  have main (strong : Bool) : (hybrid H expandA strong L B 0).toReal ≤
      (stockWin H expandA strong L B).toReal + 𝔼 rho, lossAt strong L N (expandA rho) := by
    have hm : mean (unif Rho) (fun rho => ENNReal.ofReal (lossAt strong L N (expandA rho))) =
        .ofReal (𝔼 rho, lossAt strong L N (expandA rho)) := by
      rw [mean_unif, expect_eq_sum_div_card, ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun _ _ => lossAt_nonneg .., ENNReal.ofReal_natCast, card_univ]
    refine toReal_le_add_ofReal (le_one_ne_top (overKeys_le_one _ fun _ _ => mean_le_one _ fun _ => wins_le_one ..))
      (expect_nonneg fun _ _ => lossAt_nonneg ..) (le_trans ?_ (add_le_add (last_hop H expandA strong L B hN) hm.le))
    rw [hybrid, hybrid, ← mean_add]
    exact mean_mono _ fun rho _ => tight H expandA strong L B hone hL rho N
  have h1 := main false; have h2 := main true
  rw [← game_eq, ← stock_eq] at h1 h2
  simp only [lossAt, discard, expect_add_distrib, expect_const univ_nonempty, Bool.false_eq_true, if_false, if_true] at h1 h2
  dsimp only
  rw [mul_div_assoc (N : ℝ) L, div_eq_mul_one_div (N : ℝ) (2 ^ 299)]
  generalize (L : ℝ) / 2 ^ 25600 = z at *
  generalize (1 : ℝ) / 2 ^ 299 = w at *
  rw [mul_add (N : ℝ) w] at h1 h2
  exact ⟨by linarith, by linarith⟩

set_option exponentiation.threshold 400 in
theorem small_of (near : Near) (mean : Windows.MeanEta) (h : MeanFine) : Small := by
  obtain ⟨G, hG, le⟩ := near
  have : (𝔼 A, min 1 (irregular A + 7 / 4 * fine A)) ≤ 𝔼 A, (Windows.eta G A + 2 * fine A) :=
    expect_le_expect fun A _ => (min_le_right _ _).trans (by have := h.1 A; have := le A; linarith)
  refine this.trans ?_
  rw [expect_add_distrib, ← mul_expect]
  refine (add_le_add (mean G hG).2 (mul_le_mul_of_nonneg_left h.2 zero_le_two)).trans ?_
  norm_num
end Gyre.Band
