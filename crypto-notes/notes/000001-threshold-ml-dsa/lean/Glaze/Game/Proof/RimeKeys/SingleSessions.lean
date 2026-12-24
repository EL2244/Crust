import Glaze.Game.Proof.RimeKeys.SingleWatch
import Glaze.Game.Proof.Generated.ShiftEndsFilled
/-! # Sessions reduce to the game on attempts -/
noncomputable section
namespace Glaze.Game.Generated.Waiting.On
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Sess Generated.On
variable {Γ : Setting} (δ : PMF (Deal Γ.ρ)) (U : PieceSet Γ.ρ)

section
variable (j : Party Γ.ρ) (g : Bytes → Out) (n : Numbers) (A : Shifter (scheme Γ) (Forgery (types Γ)))
theorem mean_play' (φ : (Bytes × Sig) × (Rho × Mat) × (Deal Γ.ρ × Pair) × Option Pair × Core U n.Z → ℝ≥0∞)
    (h0 : ∀ f a d, φ (f, a, d, none, core₀ U n.Z) = 0) :
    mean (fixed (V := fun _ => Out) g (playLate (Γ.test U n.Z) shift n.counts (keyedOn δ) (simulateLate n U j A))) φ =
      mean (Common.unif (Rho × Mat)) fun a => mean δ fun d => mean (Common.unif (PairKeys Γ.ρ)) fun K =>
        prize (tabled g) (fun w B t => mean (plainFrom U j g K (shift d w) a n B t)
          fun r => φ ((r.1.1.msg, r.1.1.sig), a, (d, d.secret), some w, r.2.2.1)) (A (early U.1 (a, (Γ.test U n.Z).seen d, K))) fun _ => none := by
  simp only [playLate, fixed_bind, fixed_sample, fixed_pure, keyedOn, mean_bind, mean_map, mean_pure, fixed_lawWith]
  exact mean_congr _ fun a _ => mean_congr _ fun d _ =>
    mean_simulate U j g n d a A (fun f s => φ (f, a, (d, d.secret), s)) fun _ => h0 ..

variable (pass : Deal Γ.ρ → Prop)
/-- The two games on attempts, as programs. -/
def forgingLate' : P Prop := playLate (Γ.test U n.Z) shift n.counts (keyedOn δ) (simulateLate n U j A) >>= fun r =>
  r.2.2.2.1.elim (pure False) fun w => accepts call 55 (Key.pub (r.2.1, r.2.2.1.2 - w)).pk r.1.1 r.1.2 >>= fun ok =>
    pure (ok ∧ r.1.1 ∉ r.2.2.2.2.2 ∧ pass r.2.2.1.1)
def failingLate' : P Prop := playLate (Γ.test U n.Z) shift n.counts (keyedOn δ) (simulateLate n U j A) >>= fun r =>
  pure (Failed r.2.2.2.2 ∧ pass r.2.2.1.1)
theorem forgery_eq' : forgeryLate (Γ.test U n.Z) shift n.counts (keyedOn δ) (pass ·.1) (simulateLate n U j A) =
    Pr (forgingLate' δ U j n A pass) := rfl
theorem failed_eq' : failedLate (Γ.test U n.Z) shift n.counts (keyedOn δ) (pass ·.1) (simulateLate n U j A) =
    Pr (failingLate' δ U j n A pass) := rfl
/-- The chance of an event of the simulator on plain draws. -/
def plainLate' (E : Public → Forgery (types Γ) → Core U n.Z → Prop) : ℝ≥0∞ :=
  mean (Common.unif (Rho × Mat)) fun a => mean δ fun d => mean (Common.unif (PairKeys Γ.ρ)) fun K =>
    prize (tabled g) (fun w B t => mean (plainFrom U j g K (shift d w) a n B t)
      fun r => ind (E (keyOf (shift d w) a).pub r.1.1 r.2.2.1 ∧ pass d)) (A (early U.1 (a, (Γ.test U n.Z).seen d, K))) fun _ => none
theorem fixed_forging' : fixed (V := fun _ => Out) g (forgingLate' δ U j n A pass) True = plainLate' δ U j g n A pass (CoreWin U g) := by
  rw [forgingLate', fixed_bind, ← mean_ind_true, mean_bind, mean_play' δ U j g n A _ fun _ _ _ => (mean_pure ..).trans ind_false]
  simp only [plainLate', Option.elim_some, fixed_bind, fixed_accepts (fixed_call g), fixed_pure, mean_bind, mean_pure, CoreWin, keyOf,
    secret_shift, and_assoc]
theorem fixed_failing' : fixed (V := fun _ => Out) g (failingLate' δ U j n A pass) True = plainLate' δ U j g n A pass fun _ _ => Failed := by
  rw [failingLate', fixed_bind, ← mean_ind_true, mean_bind,
    mean_play' δ U j g n A _ fun _ _ _ => (mean_pure ..).trans (ind_neg fun ⟨⟨_, _, e, _⟩, _⟩ => nomatch e)]
  simp only [plainLate', fixed_pure, mean_pure]

end
variable (n : Numbers) (pass : Deal Γ.ρ → Prop) (A : Shifter (scheme Γ) (Forgery (types Γ)))
theorem collides_late' (row : Γ.ρ ∈ rows) (cheap : ∀ e, Costs (lateWeight (2 ^ 16)) (A e) n.calls) :
    stoppedLate' δ U n pass A .coll ≤ 3 * n.calls ^ 2 / 2 ^ 513 := by
  have small : Γ.ρ.N ≤ 20 := (row_sizes row).2
  have big : 2 * Γ.ρ.N ≤ n.calls := by unfold Numbers.calls; omega
  refine stopped_rare' δ U n pass A (by positivity) _ fun x => ?_
  refine (prize_bound (Ψ := fun u : Watch Γ × Tab (Hashes Γ) => ind (u.1.stop = some .coll)) (δ := (n.calls + Γ.ρ.N : ℕ) / 2 ^ 512)
    (Inv := fun m u => Idle u.1 ∧ Sess.Tidy U n.calls m ((blank x.2.2, u.1), u.2)) (fun z u m hm h r hr => ⟨idle_under U _ _ z u h.1 r hr, ?_⟩)
    (fun z u m h => ?_) (fun w B u m hB h => ?_) (cheap _) ⟨idle_start U _, by simp [values, watch₀], fun z _ e => (e rfl).elim⟩).trans ?_
  · rcases z with z | z
    · rw [under_inl] at hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      refine ⟨h.2.size, fun z hz e => h.2.fresh z hz fun e' => e ?_⟩
      rw [(mem_ro _ hy).1]; exact (update_off Sum.inr_ne_inl).trans e'
    · rw [under_inr] at hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact tidy_ora U h.2 hm z y hy
  · rcases z with z | z
    · rw [under_inl, mean_map]; exact mean_le _ fun _ _ => le_self_add
    · rw [under_inr, mean_map, moveWeight, Nat.cast_one, one_mul]; exact coll_ora U h.2 z
  · refine (mean_mono _ fun r _ => ind_mono And.left).trans ?_
    exact Obeys.potential (Ψ := fun s : Sess.Seen Γ => ind (s.1.2.stop = some .coll)) (Inv := Sess.Tidy U n.calls)
      (fun y s m hm ok h => tidy_step U _ y hm ok h) (fun y s m _ ok h => coll_step U _ y ok h)
      (Obeys.serve (I := fun t s => ∀ i, Staged i (t.2 i) s.1.2.cm s.1.2.view) (ruling_orderly U n.Qa n.Qs _) _
        fun i id b => ⟨fun _ => ⟨congrFun h.1.1 _, congrFun h.1.2.1 _⟩, fun _ e => by cases e⟩) (costs_outer row hB ..) (tidy_blank U h.2 ..)
  rw [ind_neg (by simp only [watch₀]; split_ifs <;> simp), zero_add]
  refine (ENNReal.le_ofReal_iff_toReal_le (by finiteness) (by positivity)).2 ?_
  have : (2 * Γ.ρ.N : ℝ) ≤ n.calls := by exact_mod_cast big
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  rw [Nat.cast_add, pow_succ (2 : ℝ) 512, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have p : (0 : ℝ) < 2 ^ 512 := by positivity
  generalize (2 : ℝ) ^ 512 = q at *
  nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ n.calls * q)]

theorem long_late' (fit : Fitting Γ n) (cheap : ∀ e, Costs (lateWeight (2 ^ 16)) (A e) n.calls) :
    stoppedLate' δ U n pass A .long ≤ n.Qa * (Γ.ρ.m * n.long) := by
  have pos := fit.chances.ranges.2.2.2
  refine stopped_rare' δ U n pass A (by positivity) _ fun x => ?_
  exact (prize_bound (Ψ := fun _ => .ofReal (n.Qa * (Γ.ρ.m * n.long))) (δ := 0) (Inv := fun _ u => Idle u.1)
    (fun z u m _ h => idle_under U _ _ z u h) (fun z u m h => mean_le _ fun _ _ => le_self_add)
    (fun w B u m _ h => (mean_mono _ fun r _ => ind_mono And.left).trans ((long_from U n fit _ _ _ B h).trans le_self_add)) (cheap _)
    (idle_start U _)).trans (by rw [mul_zero, add_zero])

variable (j : Party Γ.ρ) (g : Bytes → Out)
/-- A bound at the shift, for each draw, bounds the real run by a mean over the simulator's table. -/
theorem left_le' (row : Γ.ρ ∈ rows) (E : Public → Result Γ × LeftSt Γ → Prop)
    (go : Rho × Mat → Deal Γ.ρ → PairKeys Γ.ρ → PairKeys Γ.ρ → Pair → Adversary (scheme Γ) (Forgery (types Γ)) → Sess.Table Γ → ℝ≥0∞)
    (c : PairKeys Γ.ρ → PairKeys Γ.ρ → ℝ≥0∞) (h : ∀ a d K K' w B u, Before U n.Z j g n.counts K K' u →
      mean (leftFrom U n j g B (shift d w) a (mixed U K K') u) (fun r => ind (E (keyOf (shift d w) a).pub r ∧ pass d)) ≤
        go a d K K' w B u.2 + c K K') :
    leftLate' δ U n pass A j g E ≤ mean (Common.unif (Rho × Mat)) fun a => mean δ fun d => mean (Common.unif (PairKeys Γ.ρ)) fun K =>
      mean (Common.unif (PairKeys Γ.ρ)) fun K' =>
        prize (tabled g) (go a d K K') (A (early U.1 (a, (Γ.test U n.Z).seen d, K))) (fun _ => none) + c K K' := by
  simp only [leftLate', drawing, mean_bind', mean_pure']
  refine mean_mono _ fun a _ => mean_mono _ fun d _ => ?_
  rw [mean_mixed U]
  refine mean_mono _ fun K _ => mean_mono _ fun K' _ => ?_
  rw [early_open U n]
  exact prize_le Prod.snd (under_snd U _ _) (before_step U n.Z j g n.counts K K' (rows_T row)) (h a d K K') _
    (before_start U n.Z j g n.counts K K')
theorem sessions (C : Finset (Party Γ.ρ)) (fit : Fitting Γ n) (cnt : Stepping n A) : let B := fill' C n A; let T := Γ.test U n.Z
    onPlain δ pass U.1 n B ≤
      3 * n.calls ^ 2 / 2 ^ 513 + (Γ.ρ.m + 1 + Γ.ρ.m.choose 2) * n.calls / 2 ^ 256 + n.Qa * (Γ.ρ.m * n.long) +
      forgeryLate T shift n.counts (keyedOn δ) (pass ·.1) (simulateLate n U j B) +
      ∑ l ∈ U.1ᶜ, failedLate T shift n.counts (keyedOn δ) (pass ·.1) (simulateLate n U l B) := by
  intro B T
  have ch (e) : Costs (lateWeight (2 ^ 16)) (B e) n.calls := costs_fill' fit.row cnt C e
  have w : cleanLate' δ U n pass B ≤ Pr (forgingLate' δ U j n B pass) + 0 := clean_le' δ U n pass B j le_rfl fun g => by
    rw [fixed_forging', ENNReal.ofReal_zero, add_zero]
    refine (left_le' δ U n pass B j g fit.row _ (fun a d K _ w B t => mean (plainFrom U j g K (shift d w) a n B t) fun r =>
      ind (CoreWin U g (keyOf (shift d w) a).pub r.1.1 r.2.2.1 ∧ pass d)) (fun _ _ => 0) fun a d K K' w B u hu => ?_).trans
      (by simp only [add_zero, mean_const]; rfl)
    exact (middle_from U j g K K' _ a n B fit.row hu _).1.trans ((late_from U j g K _ a n B _ fun r c =>
      ind (CoreWin U g (keyOf (shift d w) a).pub r.1 c ∧ pass d)).le.trans le_self_add)
  have f (l) : stoppedLate' δ U n pass B (.fail l) ≤ Pr (failingLate' δ U l n B pass) + 0 := stopped_le' δ U n pass B l le_rfl _ fun g => by
    rw [fixed_failing', ENNReal.ofReal_zero, add_zero]
    refine (left_le' δ U n pass B l g fit.row _ (fun a d K _ w B t => mean (plainFrom U l g K (shift d w) a n B t) fun r =>
      ind (Failed r.2.2.1 ∧ pass d)) (fun _ _ => 0) fun a d K K' w B u hu => ?_).trans (by simp only [add_zero, mean_const]; rfl)
    exact (middle_from U l g K K' _ a n B fit.row hu _).2.1.trans ((late_from U l g K _ a n B _ fun _ c =>
      ind (Failed c ∧ pass d)).le.trans le_self_add)
  have h : stoppedLate' δ U n pass B .hit ≤ Pr (pure False) + (Γ.ρ.m + 1 + Γ.ρ.m.choose 2) * n.calls / 2 ^ 256 :=
    stopped_le' δ U n pass B j (by positivity) _ fun g => by
      refine le_trans ((left_le' δ U n pass B j g fit.row _ (fun a d K K' w B t => mean (nowFrom U j g K (shift d w) a n B t) fun r =>
        ind (Hit U n.Z K' r.2)) (fun K K' => ind ¬ Lone U (mixed U K K'))
        fun a d K K' w B u hu => (middle_from U j g K K' _ a n B fit.row hu _).2.2).trans ?_) le_add_self
      exact mean_le _ fun a _ => mean_le _ fun d _ => mean_le _ fun K _ => hidden_late U j g K d a n fit.row (ch _)
  have z : Pr (pure False) = 0 := by
    show ((PMF.pure False : PMF Prop) True).toReal = 0
    simp
  have s := split_late' δ U n pass B
  have c := collides_late' δ U n pass B fit.row ch
  have o := long_late' δ U n pass B fit ch
  have sum := sum_le_sum fun l (_ : l ∈ U.1ᶜ) => f l
  simp only [add_zero, ← failed_eq'] at sum
  rw [add_zero, ← forgery_eq'] at w
  rw [z] at h
  linarith

open Generated.Ending in
theorem filled {C : Finset (Party Γ.ρ)} (sub : C ⊆ U.1) : on₁ δ pass C n A ≤ onPlain δ pass U.1 n (fill' C n A) := by
  refine Prog.Below.pr (Prog.Below.right _ fun x => ?_) _
  have a : ((early U.1 x).1, (early U.1 x).2.1, fun i => if i ∈ C then (early U.1 x).2.2 i else none) = early C x :=
    Prod.ext rfl (Prod.ext rfl (funext fun i => by by_cases b : i ∈ C; simp [early, b, sub b]; simp [early, b]))
  simp only [fill', a]
  refine fill_late (fillable ..) sub _ _ _ ?_
  rintro f _ _ _ (t | F)
  · exact .refl (pure False)
  · exact below_and (won f F) _

end Glaze.Game.Generated.Waiting.On
