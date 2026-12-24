import ExactSeeds.Filter.Proof.AloneStock
import ExactSeeds.Filter.Proof.Game
/-! # The chain of games, with lies on the low part -/
noncomputable section
namespace ExactSeeds.Filter.Alone.Proof
open Classical Finset ExactSeeds.Proof Filter.Proof
open Common hiding law
open Common.Regularity (fine)
open Online (Setting Log)
open ExactSeeds.Proof.Detach (val_le_one law_serve leakOf leakOf_lowView)
open ExactSeeds.Proof.Last (wins wins_le_one verdict fresh mean_last)
open LowerBounds.Exact (law Plain fixedHash muOf cAt law_bind law_pure law_map law_sample stockOracle)
open scoped BigOperators ENNReal
attribute [local irreducible] Banded doubt sampleInBall scale leakW leakY

/-- The leak after a lie is near a fresh one. -/
theorem lie_le {S : Setting} {ρ : Row} (F : Fit S ρ) (A : Mat) (sh : Chal → Vec 6 ℤ → Vec 6 ℤ) (I : Tops → Probe) :
    ∑ a, (mean (short ρ.r 5) (fun y => ind (tops (A.app (modq y)) = a) * mean (pure (leakW (A.app (modq y)) (sh (I a).1 (I a).2.1))) (I a).2.2.1) -
      mean (short ρ.r 5) fun y => ind (tops (A.app (modq y)) = a) * mean (afresh a) (I a).2.2.1) ≤ .ofReal (3 * wide S.B A) := by
  simp only [mean_pure']
  set X := fun a => mean (short ρ.r 5) fun y => ind (tops (A.app (modq y)) = a) * (I a).2.2.1 (leakW (A.app (modq y)) (sh (I a).1 (I a).2.1))
  set Y := fun a => mean (short ρ.r 5) fun y => ind (tops (A.app (modq y)) = a) * mean (afresh a) (I a).2.2.1
  let C (a : Tops) (l : Leak 6) : ℝ≥0∞ := ind (Y a ≤ X a) * (I a).2.2.1 l
  have C1 (a l) : C a l ≤ 1 := mul_le_one' (ind_le_one _) ((I a).2.2.2 l)
  have cells (G : Tops → Vec 5 ℤ → ℝ≥0∞) : ∑ a, mean (short ρ.r 5) (fun y => ind (tops (A.app (modq y)) = a) * G a y) =
      mean (short ρ.r 5) fun y => G (tops (A.app (modq y))) y := by
    rw [← mean_sum]
    exact congrArg _ (funext fun y => by
      rw [sum_eq_single _ (fun a _ c => by rw [ind_neg (Ne.symm c), zero_mul]) (fun c => absurd (mem_univ _) c), ind_pos rfl, one_mul])
  have k0 := kY_pos F.base
  have wd (G : Tops → Leak 6 → ℝ≥0∞) (hG : ∀ a l, G a l ≤ 1) (E : Tops → Vec 6 ℤ) := One.mean_wide A (B := S.B) (D := fun _ _ => ∅) (fun _ _ => Nat.zero_le _)
    (fun z _ => ind (Stays S.σ ρ z) * G (tops z.2) (leakW z.2 (E (tops z.2)))) (fun _ _ => mul_le_one' (ind_le_one _) (hG _ _)) fun x m x' m' h => by
      rw [ind_congr ⟨stays_of_finer F.radius h, stays_of_finer F.radius h.symm⟩, One.tops_of_finer h, One.leakW_of_finer h]
  have one := short_scaled F.radius 5 fun _ => 1
  simp only [mul_one, mean_const] at one
  simp only [mean_const, realDraw, mean_map', stays_iff F, short_scaled F.radius, One.mean_middle_draw, mean_mul, mean_mul_const, one, pow_five] at wd
  have key : .ofReal (kY ρ) * ∑ a, ind (Y a ≤ X a) * X a ≤ .ofReal (kY ρ) * (∑ a, ind (Y a ≤ X a) * Y a + .ofReal (3 * wide S.B A)) := by
    have eX : ∑ a, ind (Y a ≤ X a) * X a = _ := (sum_congr rfl fun a _ => by
      rw [← mean_mul]; simp only [mul_left_comm (ind (_ ≤ _))]; rfl).trans (cells fun a y => C a (leakW (A.app (modq y)) (sh (I a).1 (I a).2.1)))
    have eY : ∑ a, ind (Y a ≤ X a) * Y a = _ := (sum_congr rfl fun a _ => by
      rw [← mean_mul]; simp only [mul_left_comm (ind (_ ≤ _)), C, mean_mul]).trans (cells fun a _ => mean (afresh a) (C a))
    rw [eX, eY]
    refine (wd C C1 fun a => sh (I a).1 (I a).2.1).1.trans ?_
    rw [One.After.low_afresh middleLeaks (fun a => sh (I a).1 (I a).2.1) C]
    refine (add_le_add_left (le_trans (le_of_eq ?_) (wd (fun a _ => mean (afresh a) (C a)) (fun _ _ => mean_le_one _ (C1 _)) 0).2) _).trans ?_
    · simp only [afresh, mean_map']
    · have w0 := Terms.wide_nonneg S.B A
      rw [mul_add, add_assoc, ← ENNReal.ofReal_add w0 w0, ← ENNReal.ofReal_mul k0.le]
      refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
      have := F.stays
      rw [stays_eq _ F.radius, kW_alone _ (by simp [F.alone]), one_mul] at this
      nlinarith
  have fin : ∑ a, ind (Y a ≤ X a) * Y a ≠ ⊤ := ENNReal.sum_ne_top.2 fun a _ => ENNReal.mul_ne_top (ind_ne_top _)
    (mean_ne_top _ fun _ => mul_le_one' (ind_le_one _) (mean_le_one _ (I a).2.2.2))
  refine (ENNReal.add_le_add_iff_left fin).1 (le_trans (le_of_eq ?_) ((ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 k0).ne' ENNReal.ofReal_ne_top).1 key))
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : Y a ≤ X a
  · rw [ind_pos h, one_mul, one_mul, add_tsub_cancel_of_le h]
  · rw [ind_neg h, zero_mul, zero_mul, zero_add, tsub_eq_zero_of_le (not_le.1 h).le]
variable (H : Bytes → Out) (e : Rho → Mat) (S : Setting) (ρ : Row) (L : ℕ) (a : Rho × Mat) (s : Pair)
def trueView (y : Vec 5 ℤ) (msg : Bytes) (n : Named S.f) (m : Gate) : Sight := keyView H S n a.2 s (muOf H a (image a.2 s) msg) ((y, a.2.app (modq y)), m)
def trueFib (y : Vec 5 ℤ) (_ : Tops) (c : Chal) (d : Vec 6 ℤ) : PMF (Leak 6) := pure (leakW (a.2.app (modq y)) (scale c s.2 + d))
def seeIdeal : See S := ⟨fun _ msg n => idealView H S ρ L a.2 s (muOf H a (image a.2 s) msg) n, fun _ w1 _ _ => afresh w1⟩
theorem host_law {hand : Hand} {see : Vec 5 ℤ → Bytes → Named S.f → Plain Sight} {fib} (x : Empty ⊕ Ask S.f) (st : State) :
    law (host S ρ (fun y => call y) hand see fib x st) = step S ρ hand ⟨fun y m n => law (see y m n), fib⟩ x st := by
  rcases x with y | (_ | i) | i | ⟨i, m, n⟩ | i | i | i
  · exact y.elim
  all_goals try rfl
  rcases h : st.attempts[i]? with _ | ⟨y, _ | _ | _ | _ | _⟩ <;> simp only [step, host, h, law_map, law_sample]
/-- The chance of a win in the true game, at one seed and key. -/
def trueWin (strong : Bool) (p : Driver S (Bytes × Sig)) : ℝ≥0∞ :=
  Detach.val (step S ρ (fun y => pure (keptOf y)) (seeTrue S (trueView H S a s) (trueFib a s))) (score (wins H strong a s)) p ⟨[], []⟩
/-- The chance that the reduction wins its stock game, at one seed and key. -/
def stockWin (strong : Bool) (p : Driver S (Bytes × Sig)) : ℝ≥0∞ :=
  mean (law ((Prod.fst <$> p.serve (above H S ρ L a s) ⟨[], []⟩).serve (stockOracle H e L a s) [])) fun r => wins H strong a s r.1 r.2
variable {H S ρ L s} {Λ δ' : ℝ}
theorem lambda_nonneg (F : Fit S ρ) (typ : Typical S.σ ρ Λ δ' H) (hs : ρ.Passes s) : 0 ≤ Λ := by
  obtain ⟨a0, a1, b0, b1⟩ := rates_lt F.base
  linarith [(expect_nonneg fun _ _ => phi_nonneg F.delta a0 a1 b0 b1 _ _).trans (typ s hs 0).1]
theorem term_nonneg (S : Setting) (ρ : Row) (A : Mat) : 0 ≤ term S ρ A := add_nonneg (add_nonneg (mul_nonneg zero_le_three (Terms.fine_nonneg A))
  (mul_nonneg (by norm_num) (Terms.wide_nonneg S.B A))) (by split_ifs; exacts [mul_nonneg zero_le_two (keptShort_nonneg _ _), le_rfl])
theorem ideal_plain (F : Fit S ρ) (A : Mat) (mu) (n : Named S.f) (k : ℕ) : ∀ w ∈ (idealView H S ρ (k + 1) A s mu n).support, Acc w → w.2 = none := by
  intro w hw acc
  obtain ⟨z, -, -, -, hI⟩ := ideal_apply H A s mu n k F
  by_contra c
  refine (PMF.mem_support_iff _ _).1 hw ?_
  rw [hI, nought_acc _ _ _ _ _ _ acc, mul_zero, add_zero, show passMass H A s mu n w = 0 from (mean_congr _ fun o _ => ?_).trans (mean_const _ 0), mul_zero]
  rcases o with _ | σ
  · rfl
  · rw [Option.elim_some, law_map, ← mean_ind_eq, mean_map, mean_ind_eq_zero]
    exact fun v _ e => c (e ▸ rfl)
/-- **At one seed and one key that passes.** -/
theorem one_key (F : Fit S ρ) (typ : Typical S.σ ρ Λ δ' H) (hs : ρ.Passes s) (hL : 1 ≤ L) (strong : Bool) {Q Qs : ℕ} (hQ : Qs ≤ Q)
    (p : Driver S (Bytes × Sig)) (h1 : p.Calls isAttempt Q) (h2 : p.Calls isTop Qs) : trueWin H S ρ a s strong p ≤ .ofReal (Q * term S ρ a.2) +
      .ofReal (theta S ^ Qs * Real.exp (Qs * Λ)) * min 1 (stockWin H e S ρ L a s strong p + .ofReal (Q / 2 ^ 299) +
        if strong then .ofReal (Q * guess S L a.2) else 0) ^ (255 / 256 : ℝ) := by
  have w1 (r : (Bytes × Sig) × State) : score (wins H strong a s) r ≤ 1 := wins_le_one ..
  have f0 := add_nonneg (mul_nonneg zero_le_two (Terms.fine_nonneg a.2)) (mul_nonneg zero_le_three (Terms.wide_nonneg S.B a.2))
  have c1 : 1 ≤ theta S * Real.exp Λ := one_le_mul_of_one_le_of_one_le (one_le_theta S) (Real.one_le_exp (lambda_nonneg F typ hs))
  have own := detach (ρ := ρ) (view := trueView H S a s) (fib := trueFib a s) (top := fun v i => (v i).1)
    (mark := fun v msg => let l := leakOf v (One.shiftW H s (muOf H a (image a.2 s) msg) fun i => (v i).1); if S.σ.low.Clear l then none else some l)
    (lk := fun v _ c d => pure (leakOf v (scale c s.2 + d))) w1 (fun y => by simp only [leakOf_lowView]; rfl) (fun y msg n m => top_viewOn _)
    (fun y msg n m => by
      simp only [leakOf_lowView]
      change _ = (if S.σ.low.Clear (leakW _ (One.shiftW H s _ (tops (a.2.app (modq y))))) then _ else _) ∧
        (_ ↔ (if S.σ.low.Clear (leakW _ (One.shiftW H s _ (tops (a.2.app (modq y))))) then _ else _) ≠ none)
      unfold trueView keyView viewOn
      dsimp only
      split_ifs with c
      · refine ⟨rfl, iff_of_false (fun h => ?_) (not_not.2 rfl)⟩
        unfold Filter.Proof.viewOn at h
        dsimp only at h
        rw [if_neg (not_not.2 (show AllPass _ from c.2))] at h
        split_ifs at h <;> cases h
      · exact ⟨rfl, iff_of_true rfl nofun⟩) (lie_le F a.2 fun c d => scale c s.2 + d) p h1
  have power := val_le_power (h := step S ρ (fun _ => short ρ.r 3) (seeAgain S ρ (trueView H S a s)))
    (h' := step S ρ (fun _ => short ρ.r 3) (seeIdeal H S ρ L a s)) (e := .ofReal (2 * fine a.2 + 3 * wide S.B a.2)) (ENNReal.one_le_ofReal.2 c1) w1
    (fun x st hx => by
      rcases x with y | x; · exact y.elim
      exact step_other S ρ _ _ _ (by rfl) fun ⟨_, _, _, _, e, _⟩ => by subst e; cases hx) (fun x st _ ψ χ b d g1 g2 => by
      rcases x with y | x; · exact y.elim
      by_cases c : ∃ i msg n y, x = .top i msg n ∧ st.attempts[i]? = some (y, .ready)
      · obtain ⟨i, msg, n, y, rfl, c⟩ := c
        obtain ⟨m, hm⟩ := mu_dig H a (image a.2 s) msg
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hL
        have one := under a.2 (List.ofFn m) n k F (passes_short hs).1 (passes_short hs).2 (typ s hs m).1
        rw [← hm, show theta S ^ 256 * Real.exp (256 * Λ) = (theta S * Real.exp Λ) ^ 256 by rw [mul_pow, ← Real.exp_nat_mul]; rfl,
          ENNReal.ofReal_pow (zero_le_one.trans c1)] at one
        rw [step_top _ _ _ _ c, step_top _ _ _ _ c, mean_map, mean_map]
        refine one_view ENNReal.ofReal_ne_top ?_ (fun _ => g1 _) fun _ => g2 _
        simp only [realView, law_plain] at one
        exact one
      · rw [step_other S ρ _ (seeAgain S ρ (trueView H S a s)) (seeIdeal H S ρ L a s) rfl c]
        refine (mean_mono _ fun r _ => g2 r).trans ?_
        rw [mean_add, mean_const, mean_mul, add_assoc]
        exact le_add_left (add_le_add_right (mul_le_mul' (le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 c1))
          (mean_rpow_le _ _ (by norm_num) (by norm_num))) _)) p h2 ⟨[], []⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hL
  have gh := val_le_ghost (ρ := ρ) (hand := fun _ => short ρ.r 3) (see := seeIdeal H S ρ (n + 1) a s)
    (fun y msg nm => hides F H a.2 (passes_short hs).1 (passes_short hs).2 _ nm n) (fun _ _ nm => ideal_plain F a.2 _ nm n) strong (verdict H a s) p h2 ⟨[], []⟩ [] nofun
  have caps := val_le_count (h := ghost S ρ (fun _ => short ρ.r 3) (seeIdeal H S ρ (n + 1) a s))
    (h' := ghost S ρ (fun _ => short ρ.r 3) (seeCapped H S ρ (n + 1) a s)) (o := isTop) (e := .ofReal (1 / 2 ^ 299))
    (φ := fun r => mean (verdict H a s r.1) fun b => ind (b ∧ fresh strong r.1 r.2.2)) (fun _ => mean_ind_le_one _ _) (fun x u => by
      rcases x with y | x; · exact y.elim
      by_cases c : ∃ i msg n y, x = .top i msg n ∧ u.1.attempts[i]? = some (y, .ready)
      · obtain ⟨i, msg, nm, y, rfl, c⟩ := c
        rw [ghost_top _ _ _ _ c, ghost_top _ _ _ _ c]
        exact (excess_map ..).trans ((caps_le a.2 _ nm n F).trans_eq (by simp [isTop]))
      · rw [ghost_other _ _ _ _ c, ghost_other _ _ _ _ c, step_other S ρ _ (seeIdeal H S ρ (n + 1) a s) (seeCapped H S ρ (n + 1) a s) rfl c,
          excess_self]
        exact zero_le) p h2 (⟨[], []⟩, [])
  have stock : _ ≤ stockWin H e S ρ (n + 1) a s strong p := (ghost_le_stock H e S ρ (n + 1) a s strong (verdict H a s) p ⟨[], []⟩ [] [] nofun).trans_eq (by
    rw [stockWin, serve_map, serve_serve_pair, Functor.map_map, law_map, mean_map, law_serve]; rfl)
  have q : (Qs : ℝ≥0∞) ≤ Q := Nat.cast_le.2 hQ
  refine own.trans ((add_le_add_left power _).trans ?_)
  rw [add_right_comm, mul_comm (Qs : ℝ), Real.exp_mul, Real.rpow_natCast, ← mul_pow, ENNReal.ofReal_pow (zero_le_one.trans c1)]
  refine add_le_add ?_ (mul_le_mul_right (ENNReal.rpow_le_rpow (le_min (val_le_one _ _ w1 _ _) (gh.trans (add_le_add (caps.trans
    (add_le_add stock ?_)) ?_))) (by norm_num)) _)
  · have w0 := Terms.wide_nonneg S.B a.2
    have c0 : 0 ≤ if S.carry then 2 * keptShort ρ.r a.2 else 0 := by split_ifs; exacts [mul_nonneg zero_le_two (keptShort_nonneg _ _), le_rfl]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    refine (add_le_add_left (mul_le_mul_left q _) _).trans ((mul_add _ _ _).ge.trans (mul_le_mul_right ?_ _))
    rw [carried, ← ENNReal.ofReal_add (by linarith) c0, ← ENNReal.ofReal_add f0 (by linarith), term]
    exact ENNReal.ofReal_le_ofReal (by linarith [Terms.fine_nonneg a.2])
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
  change mean (law (.draw (unif Rho) fun rho => .draw (given Stock.key ρ.Passes) fun s => (Prog.serve (host S ρ (fun y => call y)
    (fun y => pure (keptOf y)) (fun y msg n => plain (fixedHash H) S (e rho) s (muOf H (rho, e rho) (image (e rho) s) msg) n y) (trueFib (rho, e rho) s))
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
variable {H S ρ B}
theorem both_games {Q Qs L : ℕ} (F : Fit S ρ) (typ : Typical S.σ ρ Λ δ' H) (hB : Within _ S B Q Qs) (hQ : Qs ≤ Q) (hL : 1 ≤ L) (strong : Bool) :
    ρ.share * (World.plain H e).Pr (game _ S ρ strong B) ≤ (𝔼 rho, min 1 (Q * term S ρ (e rho))) + theta S ^ Qs * Real.exp (Qs * Λ) *
      ((if strong then (World.plain H e).suf65 true (L + 1) (toStock _ S ρ L B) else (World.plain H e).euf65 true (L + 1) (toStock _ S ρ L B)) +
        Q / 2 ^ 299 + if strong then 𝔼 rho, min 1 (Q * guess S L (e rho)) else 0) ^ (1 - 1 / 256 : ℝ) := by
  have t0 (A) : 0 ≤ min 1 (Q * term S ρ A) := le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (term_nonneg S ρ A))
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
      ((hB _).1.of_le fun x h => by rcases x with y | _ | _ | _ | _ | _ | _ <;> first | exact y.elim | exact h)
      ((hB _).2.of_le fun x h => by rcases x with y | _ | _ | _ | _ | _ | _ <;> first | exact y.elim | exact h)).trans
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
  have t0 : 0 ≤ 𝔼 rho, min 1 (Q * term S ρ (e rho)) := expect_nonneg fun rho _ => le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (term_nonneg S ρ _))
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
end ExactSeeds.Filter.Alone.Proof
