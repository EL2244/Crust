import ExactSeeds.Filter.Proof.Stock
/-! # The chain of games -/
noncomputable section
namespace ExactSeeds.Filter.Proof
open Classical Finset ExactSeeds.Proof
open Common hiding law
open Common.Regularity (fine)
open Online (Setting Log)
open ExactSeeds.Proof.Detach (val_le_one law_serve leakOf leakOf_lowView)
open ExactSeeds.Proof.Last (wins wins_le_one verdict fresh mean_last)
open LowerBounds.Exact (law Plain fixedHash muOf cAt law_bind law_pure law_map law_sample stockOracle)
open scoped BigOperators ENNReal
attribute [local irreducible] Banded doubt sampleInBall scale leakW leakY

/-- Hölder's inequality for one view. -/
theorem one_view {V : Type} {R I : PMF V} {e c : ℝ≥0∞} (ct : c ≠ ⊤) (h : ∃ R' : V → ℝ≥0∞, (∀ v, R' v ≤ R v) ∧ 1 ≤ ∑' v, R' v + e ∧
    ∑' v, R' v ^ (256 : ℝ) / I v ^ (255 : ℝ) ≤ c ^ 256) {ψ χ : V → ℝ≥0∞} {b d : ℝ≥0∞} (h1 : ∀ v, ψ v ≤ 1) (h2 : ∀ v, ψ v ≤ b + d * χ v ^ (255 / 256 : ℝ)) :
    mean R ψ ≤ e + b + d * c * mean I χ ^ (255 / 256 : ℝ) := by
  obtain ⟨R', l, lack, mom⟩ := h
  have one : ∑' v, R' v ≤ 1 := (ENNReal.tsum_le_tsum l).trans_eq R.tsum_coe
  have rest : ∑' v, (R v - R' v) ≤ e := by
    refine (ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top ENNReal.one_ne_top one)).1 (le_trans (le_of_eq ?_) lack)
    rw [← ENNReal.tsum_add, ← R.tsum_coe]
    exact tsum_congr fun v => add_tsub_cancel_of_le (l v)
  have hold : ∑' v, R' v * χ v ^ (255 / 256 : ℝ) ≤ c * mean I χ ^ (255 / 256 : ℝ) := by
    have := holder (fun v => R' v ^ (256 : ℝ) / I v ^ (255 : ℝ)) (fun v => I v * χ v) (θ := 1 / 256) (by norm_num) (by norm_num)
    rw [show (1 - 1 / 256 : ℝ) = 255 / 256 by norm_num] at this
    refine le_trans (ENNReal.tsum_le_tsum fun v => ?_) (this.trans (mul_le_mul_left ((ENNReal.rpow_le_rpow mom (by norm_num)).trans_eq ?_) _))
    · by_cases z : I v = 0
      · by_cases r : R' v = 0
        · rw [r, zero_mul]; exact zero_le
        · refine absurd ((ENNReal.le_tsum v).trans mom) (not_le.2 ?_)
          rw [z, ENNReal.zero_rpow_of_pos (by norm_num), ENNReal.div_zero (by simp [r])]
          exact (ENNReal.pow_ne_top ct).lt_top
      · have t := PMF.apply_ne_top I v
        rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          show (256 * (1 / 256) : ℝ) = 1 by norm_num, show (255 * (1 / 256) : ℝ) = 255 / 256 by norm_num, ENNReal.rpow_one, ← mul_assoc,
          ENNReal.div_mul_cancel (by simp [z, t]) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) t)]
    · rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  refine (ENNReal.tsum_le_tsum (g := fun v => (R v - R' v) + (b * R' v + d * (R' v * χ v ^ (255 / 256 : ℝ)))) fun v => ?_).trans ?_
  · conv_lhs => rw [← tsub_add_cancel_of_le (l v), add_mul]
    exact add_le_add (mul_le_of_le_one_right' (h1 v)) ((mul_le_mul_right (h2 v) _).trans_eq (by ring))
  · rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, add_assoc, mul_assoc]
    exact add_le_add rest (add_le_add (mul_le_of_le_one_right' one) (mul_le_mul_right hold _))

/-- The event that an attempt is kept, read off the high bits and the near values. -/
def KeptOn (σ : Sorting 6) (r : ℕ) (v : Vec 6 (ZMod 16 × Option Fq)) : Prop :=
  (∀ k, (v k).2.elim True (¬ HoleW r ·)) ∧ (∀ k, (leakOf v 0 k).1 ≠ .lone) ∧ ¬ σ.Over (near (leakOf v 0))
theorem kept_on {σ : Sorting 6} {r : ℕ} (hr : r ≤ 512) {w : Vec 6 Fq} : Kept σ r w ↔ KeptOn σ r (lowView w) := by
  simp only [Kept, KeptOn, leakOf_lowView, leakW_fst]
  refine and_congr_left' (forall_congr' fun k => ?_)
  simp only [lowView]
  split_ifs with c
  · exact iff_of_true (fun h => hole_near hr h c) trivial
  · rfl
variable (H : Bytes → Out) (e : Rho → Mat) (S : Setting) (ρ : Row) (L : ℕ) (a : Rho × Mat) (s : Pair)
def trueView (y : Vec 5 ℤ) (msg : Bytes) (n : Named S.f) (m : Gate) : View := keyView S n H a.2 s (muOf H a (image a.2 s) msg) ((y, a.2.app (modq y)), m)
def seeIdeal : See S := fun _ msg n => idealView H S ρ L a.2 s (muOf H a (image a.2 s) msg) n
theorem mu_dig (t msg) : ∃ d : Dig, muOf H a t msg = List.ofFn d :=
  ⟨fun i => H _ (i.castLE (by norm_num)), by rw [muOf, take, ← Fin.ofFn_take_eq_take_ofFn (by norm_num)]; rfl⟩
theorem host_law {A : Mat} {hand : Hand} {see : Vec 5 ℤ → Bytes → Named S.f → Plain View} (x : Empty ⊕ Ask S.f) (st : State) :
    law (host S ρ A (fun y => call y) hand see x st) = step S ρ A hand (fun y m n => law (see y m n)) x st := by
  rcases x with y | (_ | i) | i | ⟨i, m, n⟩ | i
  · exact y.elim
  all_goals try rfl
  rcases h : st.attempts[i]? with _ | ⟨y, _ | _ | _ | _⟩ <;> simp only [step, host, h, law_map, law_sample]
/-- The chance of a win in the true game, at one seed and key. -/
def trueWin (strong : Bool) (p : Driver S (Bytes × Sig)) : ℝ≥0∞ :=
  Detach.val (step S ρ a.2 (fun y => pure (keptOf y)) (seeTrue S (trueView H S a s))) (score (wins H strong a s)) p ⟨[], []⟩
/-- The chance that the reduction wins its stock game, at one seed and key. -/
def stockWin (strong : Bool) (p : Driver S (Bytes × Sig)) : ℝ≥0∞ :=
  mean (law ((Prod.fst <$> p.serve (above H S ρ L a s) ⟨[], []⟩).serve (stockOracle H e L a s) [])) fun r => wins H strong a s r.1 r.2
variable {H S ρ L s} {Λ δ' : ℝ}
theorem lambda_nonneg (F : Fit S ρ) (typ : Typical S.σ ρ Λ δ' H) (hs : ρ.Passes s) : 0 ≤ Λ := by
  obtain ⟨a0, a1, b0, b1⟩ := rates_lt F.base
  linarith [(expect_nonneg fun _ _ => phi_nonneg F.delta a0 a1 b0 b1 _ _).trans (typ s hs 0).1]
theorem one_le_theta (S : Setting) : 1 ≤ theta S := le_add_of_nonneg_right (div_nonneg (delta_nonneg _) zero_le_two)
theorem keptShort_nonneg (r A) : 0 ≤ keptShort r A := statDist_nonneg _ _
theorem guess_nonneg (S L A) : 0 ≤ guess S L A :=
  add_nonneg (add_nonneg (by positivity) (Terms.fine_nonneg A)) (mul_nonneg zero_le_two (Terms.wide_nonneg _ _))
/-- **At one seed and one key that passes.** -/
theorem one_key (F : Fit S ρ) (typ : Typical S.σ ρ Λ δ' H) (hs : ρ.Passes s) (hL : 1 ≤ L) (strong : Bool) {Q Qs : ℕ} (hQ : Qs ≤ Q)
    (p : Driver S (Bytes × Sig)) (h1 : p.Calls isAttempt Q) (h2 : p.Calls isTop Qs) : trueWin H S ρ a s strong p ≤ .ofReal (Q * term S ρ a.2) +
      .ofReal (theta S ^ Qs * Real.exp (Qs * Λ)) * min 1 (stockWin H e S ρ L a s strong p + .ofReal (Q / 2 ^ 299) +
        if strong then .ofReal (Q * guess S L a.2) else 0) ^ (255 / 256 : ℝ) := by
  have w1 (r : (Bytes × Sig) × State) : score (wins H strong a s) r ≤ 1 := wins_le_one ..
  have f0 := add_nonneg (mul_nonneg zero_le_two (Terms.fine_nonneg a.2)) (mul_nonneg zero_le_three (Terms.wide_nonneg S.B a.2))
  have c1 : 1 ≤ theta S * Real.exp Λ := one_le_mul_of_one_le_of_one_le (one_le_theta S) (Real.one_le_exp (lambda_nonneg F typ hs))
  have own := detach (ρ := ρ) (view := trueView H S a s) (top := fun v i => (v i).1)
    (bit := fun v msg => ¬ AllPass (leakOf v (One.shiftW H s (muOf H a (image a.2 s) msg) fun i => (v i).1)))
    (gone := fun v => ¬ KeptOn S.σ.low ρ.r v) w1
    (fun y msg n m => by unfold trueView keyView viewOn; dsimp only; split_ifs <;> rfl) (fun y msg n m => by
      rw [leakOf_lowView]
      change _ ↔ ¬ AllPass (leakW _ (One.shiftW H s _ (tops (a.2.app (modq y)))))
      unfold trueView keyView viewOn; dsimp only; split_ifs <;> simp [openAt, *])
    (fun y => decide_eq_decide.2 (not_congr (kept_on (F.radius.trans (by norm_num))))) p h1
  have power := val_le_power (h := step S ρ a.2 (fun _ => short ρ.r 3) (seeAgain S ρ a.2 (trueView H S a s)))
    (h' := step S ρ a.2 (fun _ => short ρ.r 3) (seeIdeal H S ρ L a s)) (e := .ofReal (2 * fine a.2 + 3 * wide S.B a.2)) (ENNReal.one_le_ofReal.2 c1) w1
    (fun x st hx => by
      rcases x with y | x; · exact y.elim
      exact step_other _ _ _ _ _ _ fun ⟨_, _, _, _, e, _⟩ => by subst e; cases hx) (fun x st _ ψ χ b d g1 g2 => by
      rcases x with y | x; · exact y.elim
      by_cases c : ∃ i msg n y, x = .top i msg n ∧ st.attempts[i]? = some (y, .ready)
      · obtain ⟨i, msg, n, y, rfl, c⟩ := c
        obtain ⟨m, hm⟩ := mu_dig H a (image a.2 s) msg
        have one := (oneMessage H S ρ Λ δ' L a.2 s m n F typ hs hL).1
        rw [← hm, show theta S ^ 256 * Real.exp (256 * Λ) = (theta S * Real.exp Λ) ^ 256 by rw [mul_pow, ← Real.exp_nat_mul]; rfl,
          ENNReal.ofReal_pow (zero_le_one.trans c1)] at one
        rw [step_top _ _ _ _ _ c, step_top _ _ _ _ _ c, mean_map, mean_map]
        refine one_view ENNReal.ofReal_ne_top ?_ (fun _ => g1 _) fun _ => g2 _
        simp only [realView, law_plain] at one
        exact one
      · rw [step_other _ _ _ _ _ (seeIdeal H S ρ L a s) c]
        refine (mean_mono _ fun r _ => g2 r).trans ?_
        rw [mean_add, mean_const, mean_mul, add_assoc]
        exact le_add_left (add_le_add_right (mul_le_mul' (le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 c1))
          (mean_rpow_le _ _ (by norm_num) (by norm_num))) _)) p h2 ⟨[], []⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hL
  have gh := val_le_ghost (ρ := ρ) (A := a.2) (hand := fun _ => short ρ.r 3) (see := seeIdeal H S ρ (n + 1) a s)
    (fun y msg nm => hides F H a.2 (passes_short hs).1 (passes_short hs).2 _ nm n) strong (verdict H a s) p h2 ⟨[], []⟩ [] nofun
  have caps := val_le_count (h := ghost S ρ a.2 (fun _ => short ρ.r 3) (seeIdeal H S ρ (n + 1) a s))
    (h' := ghost S ρ a.2 (fun _ => short ρ.r 3) (seeCapped H S ρ (n + 1) a s)) (o := isTop) (e := .ofReal (1 / 2 ^ 299))
    (φ := fun r => mean (verdict H a s r.1) fun b => ind (b ∧ fresh strong r.1 r.2.2)) (fun _ => mean_ind_le_one _ _) (fun x u => by
      rcases x with y | x; · exact y.elim
      by_cases c : ∃ i msg n y, x = .top i msg n ∧ u.1.attempts[i]? = some (y, .ready)
      · obtain ⟨i, msg, nm, y, rfl, c⟩ := c
        rw [ghost_top _ _ _ _ _ c, ghost_top _ _ _ _ _ c]
        exact (excess_map ..).trans ((caps_le a.2 _ nm n F).trans_eq (by simp [isTop]))
      · rw [ghost_other _ _ _ _ _ c, ghost_other _ _ _ _ _ c, step_other _ _ _ _ _ (seeCapped H S ρ (n + 1) a s) c, excess_self]
        exact zero_le) p h2 (⟨[], []⟩, [])
  have stock : _ ≤ stockWin H e S ρ (n + 1) a s strong p := (ghost_le_stock H e S ρ (n + 1) a s strong (verdict H a s) p ⟨[], []⟩ [] [] nofun).trans_eq (by
    rw [stockWin, serve_map, serve_serve_pair, Functor.map_map, law_map, mean_map, law_serve]; rfl)
  have q : (Qs : ℝ≥0∞) ≤ Q := Nat.cast_le.2 hQ
  refine own.trans ((add_le_add_left power _).trans ?_)
  rw [add_right_comm, mul_comm (Qs : ℝ), Real.exp_mul, Real.rpow_natCast, ← mul_pow, ENNReal.ofReal_pow (zero_le_one.trans c1)]
  refine add_le_add ?_ (mul_le_mul_right (ENNReal.rpow_le_rpow (le_min (val_le_one _ _ w1 _ _) (gh.trans (add_le_add (caps.trans
    (add_le_add stock ?_)) ?_))) (by norm_num)) _)
  · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, term, ENNReal.ofReal_add f0 (by
      split_ifs; exacts [mul_nonneg zero_le_two (keptShort_nonneg _ _), le_rfl]), mul_add]
    exact add_le_add_left (mul_le_mul_left q _) _
  · rw [div_eq_mul_one_div (Q : ℝ), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact mul_le_mul_left q _
  · split_ifs
    · rw [show Detach.val _ _ p _ = 0 from (mean_congr _ fun r _ => ind_neg fun c => List.not_mem_nil c.1).trans (mean_const _ 0), add_zero,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      exact mul_le_mul_left q _
    · exact le_rfl

variable (H S ρ) (B : Forger (.plain H e) S)
theorem game_eq (strong : Bool) : (World.plain H e).Pr (game _ S ρ strong B) = (mean (unif Rho) fun rho => mean (given Stock.key ρ.Passes) fun s =>
    trueWin H S ρ (rho, e rho) s strong (B ((rho, e rho), image (e rho) s))).toReal := by
  refine congrArg ENNReal.toReal ((mean_ind_true _).symm.trans ?_)
  change mean (law (.draw (unif Rho) fun rho => .draw (given Stock.key ρ.Passes) fun s => (Prog.serve (host S ρ (e rho) (fun y => call y)
    (fun y => pure (keptOf y)) fun y msg n => plain (fixedHash H) S (e rho) s (muOf H (rho, e rho) (image (e rho) s) msg) n y)
      (B ((rho, e rho), image (e rho) s)) ⟨[], []⟩ : Plain _) >>= fun r => accepts (fixedHash H) 55 (.of (rho, e rho) (image (e rho) s)) r.1.1 r.1.2 >>=
        fun b => pure (b ∧ fresh strong r.1 r.2.log) : Plain Prop)) ind = _
  simp only [LowerBounds.Exact.law_draw, mean_bind, mean_last, law_serve, trueWin, Detach.val]
  refine congrArg _ (funext fun rho => congrArg _ (funext fun s => congrArg₂ _ ((law_serve _ _ _).trans ?_) rfl))
  simp only [host_law, law_plain]
  rfl
theorem stock_eq (L : ℕ) (strong : Bool) : (if strong then (World.plain H e).suf65 true (L + 1) (toStock _ S ρ L B)
    else (World.plain H e).euf65 true (L + 1) (toStock _ S ρ L B)) =
      (Last.overKeys e fun a s => stockWin H e S ρ L a s strong (B (a, image a.2 s))).toReal := by
  have key := Last.pr_keys H e fun a s => ((Prod.fst <$> Prog.serve (above H S ρ L a s) (B (a, image a.2 s)) ⟨[], []⟩).serve
    (stockOracle H e L a s) [] : Plain _) >>= fun r => accepts (fixedHash H) 55 (.of a (image a.2 s)) r.1.1 r.1.2 >>= fun b => pure (b ∧ fresh strong r.1 r.2)
  simp only [mean_last] at key
  cases strong <;> exact key
theorem ofReal_min (z : ℝ) : min 1 (ENNReal.ofReal z) = .ofReal (min 1 z) := by
  rcases le_total 1 z with h | h
  · rw [min_eq_left h, min_eq_left (ENNReal.one_le_ofReal.2 h), ENNReal.ofReal_one]
  · rw [min_eq_right h, min_eq_right (ENNReal.ofReal_le_one.2 h)]
variable {H S ρ B}
theorem both_games {Q Qs L : ℕ} (F : Fit S ρ) (typ : Typical S.σ ρ Λ δ' H) (hB : Within _ S B Q Qs) (hQ : Qs ≤ Q) (hL : 1 ≤ L) (strong : Bool) :
    ρ.share * (World.plain H e).Pr (game _ S ρ strong B) ≤ (𝔼 rho, min 1 (Q * term S ρ (e rho))) + theta S ^ Qs * Real.exp (Qs * Λ) *
      ((if strong then (World.plain H e).suf65 true (L + 1) (toStock _ S ρ L B) else (World.plain H e).euf65 true (L + 1) (toStock _ S ρ L B)) +
        Q / 2 ^ 299 + if strong then 𝔼 rho, min 1 (Q * guess S L (e rho)) else 0) ^ (1 - 1 / 256 : ℝ) := by
  have t0 (A) : 0 ≤ min 1 (Q * term S ρ A) := le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (add_nonneg
    (mul_nonneg zero_le_two (Terms.fine_nonneg A)) (mul_nonneg zero_le_three (Terms.wide_nonneg S.B A))) (by
      split_ifs; exacts [mul_nonneg zero_le_two (keptShort_nonneg _ _), le_rfl])))
  have g0 (A) : 0 ≤ min 1 (Q * guess S L A) := le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (guess_nonneg S L A))
  have c0 : 0 ≤ theta S ^ Qs * Real.exp (Qs * Λ) := mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_theta S)) _) (Real.exp_pos _).le
  have z0 : 0 ≤ if strong then 𝔼 rho, min 1 (Q * guess S L (e rho)) else 0 := by split_ifs; exacts [expect_nonneg fun _ _ => g0 _, le_rfl]
  have y1 : Last.overKeys e (fun a s => stockWin H e S ρ L a s strong (B (a, image a.2 s))) ≠ ⊤ :=
    mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => wins_le_one ..
  rw [game_eq, stock_eq, Row.share, ← ENNReal.toReal_mul, show (1 - 1 / 256 : ℝ) = 255 / 256 by norm_num]
  have s0 := add_nonneg (add_nonneg (ENNReal.toReal_nonneg (a := Last.overKeys e fun a s => stockWin H e S ρ L a s strong (B (a, image a.2 s))))
    (show (0 : ℝ) ≤ Q / 2 ^ 299 by positivity)) z0
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg (expect_nonneg fun _ _ => t0 _) (mul_nonneg c0 (Real.rpow_nonneg s0 _))) ?_
  rw [ENNReal.ofReal_add (expect_nonneg fun _ _ => t0 _) (mul_nonneg c0 (Real.rpow_nonneg s0 _)), ENNReal.ofReal_mul c0,
    ← ENNReal.ofReal_rpow_of_nonneg s0 (by norm_num), ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg (by positivity)) z0,
    ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal y1, ← mean_ofReal _ fun _ => t0 _, ← mean_mul]
  simp only [given_scaled]
  let T (rho : Rho) (s : Pair) : ℝ≥0∞ := stockWin H e S ρ L (rho, e rho) s strong (B ((rho, e rho), image (e rho) s)) + .ofReal (Q / 2 ^ 299) +
    if strong then .ofReal (min 1 (Q * guess S L (e rho))) else 0
  refine (mean_mono _ fun rho _ => mean_mono _ (g' := fun s => .ofReal (min 1 (Q * term S ρ (e rho))) +
    .ofReal (theta S ^ Qs * Real.exp (Qs * Λ)) * T rho s ^ (255 / 256 : ℝ)) fun s _ => ?_).trans ?_
  · by_cases hs : ρ.Passes s
    swap; · rw [ind_neg hs, zero_mul]; exact zero_le
    rw [ind_pos hs, one_mul, ← ofReal_min, min_add]
    refine le_min (le_add_right (val_le_one _ _ (fun _ => wins_le_one ..) _ _)) ((one_key e (rho, e rho) F typ hs hL strong hQ _
      ((hB _).1.of_le fun x h => by rcases x with y | _ | _ | _ | _ <;> first | exact y.elim | exact h)
      ((hB _).2.of_le fun x h => by rcases x with y | _ | _ | _ | _ <;> first | exact y.elim | exact h)).trans
      (add_le_add_right (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (by norm_num)) _) _))
    cases strong
    · exact min_le_right _ _
    · simp only [T, if_true, ← ofReal_min, add_min]
      exact le_min ((min_le_left _ _).trans le_add_self) (min_le_right _ _)
  · simp only [mean_add, mean_const, mean_mul]
    refine add_le_add_right (mul_le_mul_right ((mean_mono _ fun rho _ => mean_rpow_le _ _ (by norm_num) (by norm_num)).trans
      ((mean_rpow_le _ _ (by norm_num) (by norm_num)).trans (ENNReal.rpow_le_rpow (le_of_eq ?_) (by norm_num)))) _) _
    simp only [T, mean_add, mean_const, Last.overKeys]
    cases strong
    · simp
    · simp only [if_true, mean_ofReal _ fun _ => g0 _]
theorem unforgeable : Unforgeable := fun H e S ρ Λ δ' Q Qs L B F typ hB hQ hL =>
  ⟨by simpa only [Bool.false_eq_true, if_false, add_zero] using both_games e F typ hB hQ hL false, both_games e F typ hB hQ hL true⟩

theorem overHashes : OverHashes := fun D H₀ e S ρ Λ δ' Q Qs L B F room hB hQ hL h1 h2 => by
  intro H
  have bad := randomTypical S.σ ρ Λ δ' D H₀ F.delta room h1 h2
  have c0 : 0 ≤ theta S ^ Qs * Real.exp (Qs * Λ) := mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_theta S)) _) (Real.exp_pos _).le
  have t0 : 0 ≤ 𝔼 rho, min 1 (Q * term S ρ (e rho)) := expect_nonneg fun rho _ => le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (add_nonneg
    (mul_nonneg zero_le_two (Terms.fine_nonneg _)) (mul_nonneg zero_le_three (Terms.wide_nonneg S.B _))) (by
      split_ifs; exacts [mul_nonneg zero_le_two (keptShort_nonneg _ _), le_rfl])))
  let u (T : D → Out) : ℝ := (World.plain (H T) e).euf65 true (L + 1) (toStock _ S ρ L (B (H T))) + Q / 2 ^ 299
  have u0 (T) : 0 ≤ u T := add_nonneg ENNReal.toReal_nonneg (by positivity)
  have jensen : 𝔼 T, u T ^ (1 - 1 / 256 : ℝ) ≤ (𝔼 T, u T) ^ (1 - 1 / 256 : ℝ) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (expect_nonneg fun _ _ => u0 _) _), ← mean_ofReal _ fun _ => Real.rpow_nonneg (u0 _) _,
      ← ENNReal.ofReal_rpow_of_nonneg (expect_nonneg fun _ _ => u0 _) (by norm_num), ← mean_ofReal _ u0]
    simp only [← ENNReal.ofReal_rpow_of_nonneg (u0 _) (show (0 : ℝ) ≤ 1 - 1 / 256 by norm_num)]
    exact mean_rpow_le _ _ (by norm_num) (by norm_num)
  have miss : 𝔼 T, (ind (¬ Typical S.σ ρ Λ δ' (H T))).toReal ≤ (2 ^ 2 ^ 260)⁻¹ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (inv_pos.2 (pow_pos two_pos _)).le, ← mean_ofReal _ fun _ => ENNReal.toReal_nonneg,
      ENNReal.ofReal_inv_of_pos (pow_pos two_pos _), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    simp only [ENNReal.ofReal_toReal (ind_ne_top _)]
    exact (mean_ind _ _).trans_le bad
  rw [mul_expect, ← expect_const (s := univ) (univ_nonempty (α := D → Out)) ((Q : ℝ) / 2 ^ 299), ← expect_add_distrib]
  refine le_trans (expect_le_expect (g := fun T => (ind (¬ Typical S.σ ρ Λ δ' (H T))).toReal + (𝔼 rho, min 1 (Q * term S ρ (e rho))) +
    theta S ^ Qs * Real.exp (Qs * Λ) * u T ^ (1 - 1 / 256 : ℝ)) fun T _ => ?_) ?_
  · by_cases typ : Typical S.σ ρ Λ δ' (H T)
    · rw [ind_neg (not_not.2 typ), ENNReal.toReal_zero, zero_add]
      exact (unforgeable (H T) e S ρ Λ δ' Q Qs L _ F typ (hB _) hQ hL).1
    · rw [ind_pos typ, ENNReal.toReal_one, add_assoc]
      refine le_add_of_le_of_nonneg (mul_le_one₀ (pr_le_one Stock.key ρ.Passes) ENNReal.toReal_nonneg
        (ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)))
        (add_nonneg t0 (mul_nonneg c0 (Real.rpow_nonneg (u0 T) _)))
  · rw [expect_add_distrib, expect_add_distrib, expect_const univ_nonempty, ← mul_expect]
    exact add_le_add (add_le_add_left miss _) (mul_le_mul_of_nonneg_left jensen c0)
end ExactSeeds.Filter.Proof
