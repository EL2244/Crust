import ExactSeeds.Filter.Proof.AloneTop
import ExactSeeds.Filter.Proof.AloneDetach
import ExactSeeds.Filter.Proof.Guess
/-! # A guess of a signature that was not released, in the game with lies -/
noncomputable section
namespace ExactSeeds.Filter.Alone.Proof
open Classical Finset ExactSeeds.Proof Filter.Proof
open Common hiding law
open Common.Regularity (fine)
open Online (Setting Log Band)
open ExactSeeds.Proof.Detach (val_ret val_draw val_ask val_le_one)
open LowerBounds.Exact (law Plain fixedHash cAt law_bind law_pure law_map law_sample)
open scoped BigOperators ENNReal
attribute [local irreducible] Banded doubt tops sampleInBall scale leakW leakY Guess.share Guess.big Guess.bigAll

/-- No guess is right with a chance above `e`. -/
def Hides (ν : PMF Sight) (e : ℝ≥0∞) : Prop := ∀ g, (∀ a v, ∑' σ, g a v σ ≤ 1) → mean ν (fun v => worth g v.1) ≤ e
theorem hides {S : Setting} {ρ : Row} (F : Fit S ρ) (H : Bytes → Out) (A : Mat) {s : Pair} (k1 : size s.1 ≤ 4) (k2 : size s.2 ≤ 4) (mu : Bytes)
    (named : Named S.f) (n : ℕ) : Hides (idealView H S ρ (n + 1) A s mu named) (.ofReal (guess S (n + 1) A)) := by
  intro g hg
  obtain ⟨z, z0, z1, hz, hI⟩ := ideal_apply H A s mu named n F
  have att : law (Stock.attempt (fixedHash H) 55 A s mu) = (nonce 5).map (Guess.sigOn H A s mu) := by
    rw [← LowerBounds.Exact.stockAttempt, LowerBounds.Exact.prog_map_eq, LowerBounds.Exact.attempt_bind, LowerBounds.Exact.law_sample_bind]
    simp only [law_pure]; rfl
  have one : ∑' v, passMass H A s mu named v * worth g v.1 ≤ 2⁻¹ ^ 3600 + Guess.bigAll H S A s mu (sums named) := by
    rw [← Guess.sum_big]
    refine le_trans ?_ ((sum_le_sum fun a _ => Guess.one_top H S A s mu lowTest k2 a (sums named a) (g a) (hg a)).trans
      (sum_add_distrib.trans_le (add_le_add_left Guess.sum_share _)))
    simp only [passMass, att, mean_map, ← mean_sum, ← mean_mul_const]
    simp only [mean, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine ENNReal.tsum_le_tsum fun y => ?_
    rw [ENNReal.tsum_mul_left]
    refine mul_le_mul_right ?_ _
    rcases Guess.sigOn H A s mu y with _ | σ
    · simp
    · refine le_trans (le_of_eq ?_) (le_sum_all _ (Guess.planOf H A (image A s) σ).w1)
      simp only [Option.elim_some]
      change mean _ _ = ind True * mean _ _
      rw [ind_true, one_mul, law_map, law_accepted, Guess.law_opening, mean_map, mean_map, mean_map]
      refine congrArg _ (funext fun m => ?_)
      simp only [worth, openAt, One.opened, Guess.bandOf, true_and]; rfl
  have b0 := LowerBounds.Exact.pr_nonneg (Stock.attempt (fixedHash H) 55 A s mu) none
  have b1 := LowerBounds.Exact.pr_le_one (Stock.attempt (fixedHash H) 55 A s mu) none
  have gap : LowerBounds.Exact.pr (Stock.attempt (fixedHash H) 55 A s mu) none ≤ 1 - One.passRate H (image A s) mu + fine A / 2 := by
    have := LowerBounds.Exact.one_test H (A := A) (mu := mu) k1 k2 fun v => pure (@decide (¬ LowerBounds.Exact.Passes v.2.2) (propDecidable _))
    rw [One.passRate, ← LowerBounds.Exact.chanceOf_not]
    refine le_trans (le_of_eq ?_) this
    rw [LowerBounds.Exact.pr, att, ← law_sample (nonce 5), ← law_map, LowerBounds.Exact.attempt_bind]
    refine LowerBounds.Exact.pr_none (q := fun b => ¬ LowerBounds.Exact.Passes (LowerBounds.Exact.keyedOut H A s mu (modq b)).1.2.2) fun b => ?_
    simp only [Guess.sigOn, LowerBounds.Exact.keyedOut]
    split_ifs with h <;> simp [h]
  have X1 : Guess.bigAll H S A s mu (sums named) ≤ .ofReal (1 - LowerBounds.Exact.pr (Stock.attempt (fixedHash H) 55 A s mu) none) := by
    refine (Guess.bigAll_le_signs ..).trans_eq ?_
    rw [← One.toReal_some, ENNReal.ofReal_toReal (mean_ne_top _ (One.elim_le_one zero_le_one fun _ => le_rfl)), att, mean_map]
    exact congrArg _ (funext fun y => by cases Guess.sigOn H A s mu y <;> simp)
  have X2 := Guess.bigAll_le_wide H S A s mu (sums named)
  have e : mean (idealView H S ρ (n + 1) A s mu named) (fun v => worth g v.1) =
      .ofReal (z * ∑ j ∈ range (n + 2), LowerBounds.Exact.pr (Stock.attempt (fixedHash H) 55 A s mu) none ^ j) * ∑' v, passMass H A s mu named v * worth g v.1 := by
    rw [mean, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun v => ?_
    rw [hI, add_mul, mul_assoc, mul_assoc]
    by_cases h : Acc v
    · rw [nought_acc _ _ _ _ _ _ h, zero_mul, mul_zero, add_zero]
    · simp only [worth_not g h, mul_zero, add_zero]
  rw [e]
  generalize LowerBounds.Exact.pr (Stock.attempt (fixedHash H) 55 A s mu) none = b at *
  obtain ⟨X, X0, hX⟩ : ∃ X : ℝ, 0 ≤ X ∧ Guess.bigAll H S A s mu (sums named) = .ofReal X :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top X1)).symm⟩
  have w0 := Terms.wide_nonneg S.B A
  have f0 := Terms.fine_nonneg A
  have k0 := stays_pos F.base
  rw [hX, ENNReal.ofReal_le_ofReal_iff w0] at X2
  rw [hX, ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 b1)] at X1
  have G0 : 0 ≤ z * ∑ j ∈ range (n + 2), b ^ j := mul_nonneg z0 (sum_nonneg fun _ _ => pow_nonneg b0 _)
  have G1 : z * ∑ j ∈ range (n + 2), b ^ j ≤ (n + 1 : ℕ) + 1 := (mul_le_of_le_one_left (sum_nonneg fun _ _ => pow_nonneg b0 _) z1).trans
    ((sum_le_card_nsmul _ _ 1 fun _ _ => pow_le_one₀ b0 b1).trans_eq (by rw [card_range, nsmul_one]; push_cast; ring))
  have r := Guess.rate_arith (ρ := z * (∑ j ∈ range (n + 2), b ^ j) * stays S.σ ρ) le_rfl (mul_nonneg G0 k0.le) X0 X1 f0 (by linarith)
    (LowerBounds.Exact.between (a := One.passRate H (image A s) mu) (sub_nonneg.2 b1) (sub_le_self _ b0) (LowerBounds.Exact.Pr'_range _).1
      (LowerBounds.Exact.Pr'_range _).2 (n + 1) (by rw [sub_sub_cancel, mul_assoc, mul_right_comm]; exact (congrArg (· * _) hz).trans (one_mul _)))
  refine (mul_le_mul_right one _).trans ?_
  rw [hX, ← ENNReal.inv_pow, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow zero_le_two, ← ENNReal.ofReal_inv_of_pos (pow_pos two_pos _),
    ← ENNReal.ofReal_add (inv_pos.2 (pow_pos two_pos _)).le X0, ← ENNReal.ofReal_mul G0, guess, mul_add, add_assoc, div_eq_mul_inv]
  refine ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_right G1 (inv_pos.2 (pow_pos two_pos _)).le) ?_)
  have := mul_le_mul_of_nonneg_left F.stays (mul_nonneg G0 X0)
  generalize z * ∑ j ∈ range (n + 2), b ^ j = τ at r this ⊢
  nlinarith only [r, this, X2, f0, w0]

variable {S : Setting} {ρ : Row} {hand : Hand} {see : See S}
theorem val_released (p : Driver S (Bytes × Sig)) {st : State} {e : Bytes × Sig} (h : (e.1, some e.2) ∈ st.log) :
    Detach.val (step S ρ hand see) (fun r => ind (r.1 = e ∧ (r.1.1, some r.1.2) ∉ r.2.log)) p st = 0 := by
  induction p generalizing st with
  | ret a => exact (val_ret ..).trans (ind_neg fun c => c.2 (c.1 ▸ h))
  | draw l k ih => simp only [val_draw, ih _ h, mean_const]
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    rw [val_ask]
    exact (mean_congr _ fun o ho => ih _ ((step_length S ρ _ _ o ho).2.2 _ h)).trans (mean_const _ 0)
/-- Until its release, a run reads nothing of the signature of an attempt. -/
theorem late (p : Driver S (Bytes × Sig)) {st : State} {k : ℕ} (hk : k < st.attempts.length) (y msg V band σ) {n : ℕ} (hn : n ≤ 3) :
    Detach.val (step S ρ hand see) (fun r => ind (r.1 = (msg, σ) ∧ (r.1.1, some r.1.2) ∉ r.2.log)) p (put st k (y, .shown msg (.opened V band (some σ)) n)) ≤
      Detach.val (step S ρ hand see) (fun r => ind (σ = r.1.2)) p (put st k (y, .shown msg (.opened V band none) n)) := by
  induction p generalizing st n with
  | ret a => rw [val_ret, val_ret]; exact ind_mono fun c => by rw [c.1]
  | draw l f ih => rw [val_draw, val_draw]; exact mean_mono _ fun b _ => ih b hk hn
  | ask x f ih =>
    rcases x with z | x; · exact z.elim
    rw [val_ask, val_ask]
    by_cases hx : named x = some k
    · rcases x with (_ | a) | a | ⟨a, m, nm⟩ | a | ⟨a, c', d⟩ | a <;> cases hx
      · by_cases c : S.carry ∧ n ≤ 1
        · rw [step_carry S ρ _ _ (put_get _ _ hk _) (by exact c), step_carry S ρ _ _ (put_get _ _ hk _) (by exact c), mean_map, mean_map]
          simp only [put_put]
          exact mean_mono _ fun _ _ => mean_mono _ fun r _ => ind_mono fun c => by rw [c.1]
        · rw [step_carry_none S ρ _ _ fun _ _ e => by cases (put_get _ _ hk _).symm.trans e; exact c,
            step_carry_none S ρ _ _ fun _ _ e => by cases (put_get _ _ hk _).symm.trans e; exact c, mean_pure, mean_pure]
          exact ih _ hk hn
      · simp only [step_act S ρ _ _ (x := .spoil k) rfl rfl (put_get _ _ hk _), act, PMF.pure_map, mean_pure, put_put]
        exact ih _ hk hn
      · simp only [step_act S ρ _ _ (x := .top k m nm) rfl rfl (put_get _ _ hk _), act, PMF.pure_map, mean_pure, put_put]
        exact ih _ hk hn
      · simp only [step_act S ρ _ _ (x := .low k) rfl rfl (put_get _ _ hk _), act, PMF.pure_map, mean_pure, put_put]
        exact ih _ hk hn
      · simp only [step_act S ρ _ _ (x := .lie k c' d) rfl rfl (put_get _ _ hk _), act, PMF.pure_map, mean_pure, put_put]
        exact ih _ hk hn
      · simp only [step_act S ρ _ _ (x := .next k) rfl rfl (put_get _ _ hk _), act, PMF.pure_map, mean_pure, put_put]
        interval_cases n
        · exact ih _ hk (n := 1) (by norm_num)
        · exact ih _ hk (n := 2) (by norm_num)
        · exact ih _ hk (n := 3) (by norm_num)
        · exact (val_released _ (e := (msg, σ)) (List.mem_cons_self ..)).trans_le zero_le
    · simp only [step_frame S ρ _ _ hx hk, mean_map]
      exact mean_mono _ fun o ho => ih _ (hk.trans_le (step_length S ρ _ _ o ho).1) hn
theorem late_top (p : Driver S (Bytes × Sig)) {st : State} {k : ℕ} (hk : k < st.attempts.length) (y msg t V band σ mk) :
    Detach.val (step S ρ hand see) (fun r => ind (r.1 = (msg, σ) ∧ (r.1.1, some r.1.2) ∉ r.2.log)) p
        (put st k (y, .topped msg ((t, .opened V band (some σ)), mk))) ≤
      Detach.val (step S ρ hand see) (fun r => ind (σ = r.1.2)) p (put st k (y, .topped msg ((t, .opened V band none), mk))) := by
  induction p generalizing st with
  | ret a => rw [val_ret, val_ret]; exact ind_mono fun c => by rw [c.1]
  | draw l f ih => rw [val_draw, val_draw]; exact mean_mono _ fun b _ => ih b hk
  | ask x f ih =>
    rcases x with z | x; · exact z.elim
    rw [val_ask, val_ask]
    by_cases hx : named x = some k
    · rcases x with (_ | a) | a | ⟨a, m, nm⟩ | a | ⟨a, c', d⟩ | a <;> cases hx
      · by_cases c : S.carry
        · rw [step_carry S ρ _ _ (put_get _ _ hk _) ⟨c, by trivial⟩, step_carry S ρ _ _ (put_get _ _ hk _) ⟨c, by trivial⟩, mean_map, mean_map]
          simp only [put_put]
          exact mean_mono _ fun _ _ => mean_mono _ fun r _ => ind_mono fun c => by rw [c.1]
        · rw [step_carry_none S ρ _ _ fun _ _ _ e => c e.1, step_carry_none S ρ _ _ fun _ _ _ e => c e.1, mean_pure, mean_pure]
          exact ih _ hk
      · simp only [step_act S ρ _ _ (x := .spoil k) rfl rfl (put_get _ _ hk _), act, PMF.pure_map, mean_pure, put_put]
        exact ih _ hk
      · simp only [step_act S ρ _ _ (x := .top k m nm) rfl rfl (put_get _ _ hk _), act, PMF.pure_map, mean_pure, put_put]
        exact ih _ hk
      · simp only [step_act S ρ _ _ (x := .low k) rfl rfl (put_get _ _ hk _), act, PMF.pure_map, mean_pure, put_put]
        exact late _ hk y msg V band σ (by norm_num)
      · simp only [step_act S ρ _ _ (x := .lie k c' d) rfl rfl (put_get _ _ hk _), act, mean_map, put_put]
        exact mean_mono _ fun _ _ => mean_mono _ fun r _ => ind_mono fun c => by rw [c.1]
      · simp only [step_act S ρ _ _ (x := .next k) rfl rfl (put_get _ _ hk _), act, PMF.pure_map, mean_pure, put_put]
        exact ih _ hk
    · simp only [step_frame S ρ _ _ hx hk, mean_map]
      exact mean_mono _ fun o ho => ih _ (hk.trans_le (step_length S ρ _ _ o ho).1)

variable (S ρ hand see)
/-- The game with a second log, which holds the signature of each view as soon as the view is drawn. -/
def ghost (x : Empty ⊕ Ask S.f) (u : State × Log) : PMF (Answer S x × State × Log) :=
  match x, u.1.attempts[(x.elim (fun _ => none) named).getD 0]? with
  | .inr (.top a msg n), some (y, .ready) =>
    (see.view y msg n).map fun v => (some v.1.1, put u.1 a (y, .topped msg v) [(msg, none)], (msg, v.1.sig) :: u.2)
  | x, _ => (step S ρ hand see x u.1).map fun o => (o.1, o.2, u.2)
theorem ghost_top {a msg n y} {u : State × Log} (h : u.1.attempts[a]? = some (y, .ready)) : ghost S ρ hand see (.inr (.top a msg n)) u =
    (see.view y msg n).map fun v => (some v.1.1, put u.1 a (y, .topped msg v) [(msg, none)], (msg, v.1.sig) :: u.2) := by
  simp only [ghost, Sum.elim_inr, named, Option.getD_some, h]
theorem step_top {a msg n y} {st : State} (h : st.attempts[a]? = some (y, .ready)) : step S ρ hand see (.inr (.top a msg n)) st =
    (see.view y msg n).map fun v => (some v.1.1, put st a (y, .topped msg v) [(msg, none)]) := by
  rw [step_act S ρ hand see rfl rfl h, act, PMF.map_comp]; rfl
theorem ghost_other {x : Ask S.f} {u : State × Log} (h : ¬ ∃ a msg n y, x = .top a msg n ∧ u.1.attempts[a]? = some (y, .ready)) :
    ghost S ρ hand see (.inr x) u = (step S ρ hand see (.inr x) u.1).map fun o => (o.1, o.2, u.2) := by
  rcases x with (_ | a) | a | ⟨a, m, nm⟩ | a | a | a <;> try rfl
  rcases e : u.1.attempts[a]? with _ | ⟨y, _ | _ | _ | _ | _⟩ <;> simp only [ghost, Sum.elim_inr, named, Option.getD_some, e]
  exact absurd ⟨_, _, _, _, rfl, e⟩ h
theorem step_other (see' : See S) (hf : see.fib = see'.fib) {x : Ask S.f} {st : State} (h : ¬ ∃ a msg n y, x = .top a msg n ∧ st.attempts[a]? = some (y, .ready)) :
    step S ρ hand see (.inr x) st = step S ρ hand see' (.inr x) st := by
  rcases x with (_ | a) | a | ⟨a, m, nm⟩ | a | ⟨a, c, d⟩ | a <;> try rfl
  swap; · simp only [step, host, hf]
  rcases e : st.attempts[a]? with _ | ⟨y, g⟩
  · rw [step_absent S ρ _ _ rfl e, step_absent S ρ _ _ rfl e]
  · rw [step_act S ρ _ _ rfl rfl e, step_act S ρ _ _ rfl rfl e, act_congr _ _ y y _ (fun c => h ⟨a, m, nm, y, rfl, c ▸ e⟩) fun _ _ _ => congrFun hf y]
variable {S ρ hand see}
/-- A win in the game is a win against the second log, or a right guess. -/
theorem val_le_ghost {e : ℝ≥0∞} (hid : ∀ y msg n, Hides (see.view y msg n) e)
    (hm : ∀ y msg n, ∀ w ∈ (see.view y msg n).support, Acc w → w.2 = none) (strong : Bool) (v : Bytes × Sig → PMF Prop) (p : Driver S (Bytes × Sig))
    {n : ℕ} (hp : p.Calls isTop n) (st : State) (g : Log) (hg : ∀ z ∈ g, z.1 ∈ st.log.map Prod.fst) :
    Detach.val (step S ρ hand see) (fun r => mean (v r.1) fun b => ind (b ∧ Last.fresh strong r.1 r.2.log)) p st ≤
      Detach.val (ghost S ρ hand see) (fun r => mean (v r.1) fun b => ind (b ∧ Last.fresh strong r.1 r.2.2)) p (st, g) + (if strong then n * e +
        Detach.val (step S ρ hand see) (fun r => ind ((r.1.1, some r.1.2) ∈ g ∧ (r.1.1, some r.1.2) ∉ r.2.log)) p st else 0) := by
  induction p generalizing n st g with
  | ret a =>
    simp only [val_ret]
    cases strong
    · refine le_add_right (mean_mono _ fun b _ => ind_mono fun c => ⟨c.1, fun m => c.2 ?_⟩)
      obtain ⟨z, hz, e⟩ := List.mem_map.1 m
      exact e ▸ hg z hz
    · by_cases c : (a.1, some a.2) ∈ g ∧ (a.1, some a.2) ∉ st.log
      · rw [ind_pos c]; exact le_add_left (le_add_left (mean_ind_le_one _ _))
      · exact le_add_right (mean_mono _ fun b _ => ind_mono fun d => ⟨d.1, fun m => c ⟨m, d.2⟩⟩)
  | draw l k ih =>
    simp only [val_draw]
    refine (mean_mono _ fun b _ => ih b (hp b) st g hg).trans_eq ?_
    cases strong <;> simp only [mean_add, mean_const, if_true, Bool.false_eq_true, if_false]
  | ask x k ih =>
    rcases x with z | x; · exact z.elim
    simp only [val_ask]
    by_cases c : ∃ a msg n y, x = .top a msg n ∧ st.attempts[a]? = some (y, .ready)
    · obtain ⟨a, msg, nm, y, rfl, h⟩ := c
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from hp.1)
      have hk := lt_of_get _ _ h
      rw [ghost_top S ρ hand see h, step_top S ρ hand see h, mean_map, mean_map, mean_map]
      refine (mean_mono _ fun w _ => ih _ (n := m) (hp.2 _) _ ((msg, w.1.sig) :: g) fun z hz => ?_).trans ?_
      · rcases List.mem_cons.1 hz with rfl | hz
        exacts [List.mem_cons_self .., List.mem_cons_of_mem _ (hg z hz)]
      rw [mean_add]
      refine add_le_add_right ?_ _
      cases strong
      · simp
      simp only [if_true]
      rw [mean_add, mean_const, Nat.cast_succ, add_mul, one_mul, add_assoc]
      refine add_le_add_right (le_trans ?_ (add_le_add_left (hid y msg nm (fun t o σ => Detach.val (step S ρ hand see) (fun r => ind (σ = r.1.2)) (k (some t))
        (put ⟨st.attempts, [(msg, none)] ++ st.log⟩ a (y, .topped msg ((t, .opened o.1 o.2 none), none)))) fun t o => ?_) _)) _
      · rw [← mean_add]
        refine mean_mono _ fun w hw => le_trans (mean_mono _ fun r _ => (ind_mono fun c => ?_).trans (ind_or_le
          ((r.1.1, some r.1.2) = (msg, w.1.sig) ∧ (r.1.1, some r.1.2) ∉ r.2.log) _)) ((mean_add _ _ _).trans_le (add_le_add_left ?_ _))
        · exact (List.mem_cons.1 c.1).imp (⟨·, c.2⟩) (⟨·, c.2⟩)
        · by_cases acc : Acc w
          · have mk := hm y msg nm w hw acc
            rcases w with ⟨⟨t, _ | _ | ⟨V, band, _ | σ⟩⟩, mk'⟩ <;> try exact absurd rfl acc
            cases mk
            refine le_trans ?_ (late_top _ (st := ⟨st.attempts, [(msg, none)] ++ st.log⟩) hk y msg t V band σ none)
            refine mean_mono _ fun r _ => ind_mono fun c => ⟨?_, c.2⟩
            exact Prod.ext (Prod.mk.inj c.1).1 (Option.some.inj (Prod.mk.inj c.1).2)
          · exact (((mean_ind_eq_zero _ _).2 fun r _ c => acc fun z => Option.some_ne_none _ ((Prod.mk.inj c.1).2.trans z))).trans_le zero_le
      · exact tsum_guess _ fun r : (Bytes × Sig) × State => r.1.2
    · rw [ghost_other S ρ hand see c, mean_map]
      refine (mean_mono _ fun o ho => ih _ (hp.2 _) o.2 g fun z hz => ?_).trans ?_
      · obtain ⟨u, hu, e⟩ := List.mem_map.1 (hg z hz)
        exact List.mem_map.2 ⟨u, (step_length S ρ _ _ o ho).2.2 u hu, e⟩
      · cases strong <;> simp only [mean_add, mean_const, if_true, Bool.false_eq_true, if_false, le_refl]
        gcongr
        exact Nat.sub_le _ _
end ExactSeeds.Filter.Alone.Proof
