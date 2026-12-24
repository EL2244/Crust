import Graupel.Adaptive.Keygen.Proof.Back.Upper
import Graupel.Adaptive.Keygen.Proof.Back.Costs
import Graupel.Adaptive.Keygen.Proof.Back.Long
import Graupel.Adaptive.Keygen.Proof.Back.Rises
/-! # The way back: the steps give the claim -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Graupel.Keygen.Whole (Made Draw Halves Others Tuple Narrow TailMatrix checks price tuple)
open After.Exact
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk Keygen.Whole.places Keygen.Whole.group
variable {T N : ℕ} {h : Party} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count}

theorem game_le_one {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (A) : ENNReal.ofReal (Γ.chance A) ≤ 1 :=
  (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).trans_le (PMF.coe_le_one ..)
theorem judged_le (rel s a rows S) : judged rel s a rows S ≤ 1 := game_le_one ..
theorem worth_le_one (U : Under T N F) (p u) : U.worth p u ≤ 1 := mean_le_one _ fun _ => U.le_one ..
theorem worth_draw (U : Under T N F) {β : Type} (μ : PMF β) (f u) : U.worth (sample μ >>= f) u = mean μ fun b => U.worth (f b) u :=
  mean_bind ..
theorem moved_fits (A : Mat) (t : Vec 6 Fq) (s : Pair) : (∀ p, (∀ i, p ≠ .s2 i) → moved A t s p = 0) ∧ ∀ p, 2 * |moved A t s p| ≤ q := by
  refine ⟨fun p e => ?_, fun p => ?_⟩ <;> cases p
  case refine_1.s2 i => exact (e _ rfl).elim
  case refine_2.s2 i =>
    have := ZMod.natAbs_valMinAbs_le ((t - image A s) i)
    rw [moved, Int.abs_eq_natAbs]; omega
  all_goals simp only [moved, abs_zero, mul_zero, Nat.cast_nonneg]
/-- The two factors and the power of the way back. -/
def raised (y : ℝ≥0∞) : ℝ≥0∞ :=
  .ofReal (Real.exp (2 ^ (-60 : ℝ))) * (.ofReal (Real.exp (640 * 2 ^ (-11.7 : ℝ))) * y) ^ (639 / 640 : ℝ)
theorem raised_mono {x y : ℝ≥0∞} (l : x ≤ y) : raised x ≤ raised y := by unfold raised; gcongr
theorem mean_raised {β : Type} (μ : PMF β) (y : β → ℝ≥0∞) : mean μ (fun b => raised (y b)) ≤ raised (mean μ y) := by
  unfold raised
  rw [mean_mul, ← mean_mul μ _ y]
  exact mul_le_mul_right (mean_rpow_le _ _ (by norm_num) (by norm_num)) _

/-! ## One dummy key -/
section
variable (B : (solo T N h F c).Adversary) {κ : Made} (fit : Fit T N h) (mem : κ ∈ Made.law.support) (bit : κ.bit = 1)
  (short : Keygen.Whole.Bounded κ.value)
include fit mem bit short
theorem standing_le (laws : Laws) (mirrors : Mirrors) (matrix : TailMatrix) (U : Under T N F) (u) (t : Table) (none : U.fallen u = ∅) :
    (mean (sharing T κ.ok) fun x => U.worth (standAll T N h F c B κ x (t, fun _ => .none)) u) ≤
      raised (U.worth (trueAll T N h F c B κ (t, fun _ => .none)) u) + (.ofReal (2 ^ (-139 : ℝ)) + .ofReal (2 ^ (-140 : ℝ))) := by
  let φ (P) (X : Tuple) := mean Others.law fun R => mean (sharing T κ.ok) fun x => U.worth (standRun T N h F c B t P κ X R x) u
  let ψ (P : Keygen.Whole.Public) := mean exact fun f => mean (unif _) fun β => mean (unif _) fun k => mean (unif _) fun k' =>
    mean (unif _) fun y => U.worth (trueRun T N h F c B t P κ ⟨κ, β, P.coin, k, k'⟩ f y) u
  have one (P X) : φ P X ≤ 1 := mean_le_one _ fun _ => mean_le_one _ fun _ => worth_le_one ..
  have left : (mean (sharing T κ.ok) fun x => U.worth (standAll T N h F c B κ x (t, fun _ => .none)) u) =
      mean (publics t) fun P => mean (loose P κ.value) fun I => φ P I.tuple := by
    refine (mean_congr _ fun x _ => (worth_draw ..).trans (mean_congr _ fun P _ => (worth_draw ..).trans
      (mean_congr _ fun I _ => worth_draw ..))).trans ((mean_comm ..).trans (mean_congr _ fun P _ => (mean_comm ..).trans
        (mean_congr _ fun I _ => mean_comm ..)))
  have right : U.worth (trueAll T N h F c B κ (t, fun _ => .none)) u = mean (publics t) ψ := by
    refine (worth_draw ..).trans (mean_congr _ fun P _ => Eq.symm ((mean_comm ..).trans (Eq.symm ((worth_draw ..).trans
      (mean_congr _ fun β _ => Eq.symm ((mean_comm ..).trans (Eq.symm ((worth_draw ..).trans
        (mean_congr _ fun k _ => Eq.symm ((mean_comm ..).trans (Eq.symm ((worth_draw ..).trans
          (mean_congr _ fun k' _ => (worth_draw ..).trans (mean_congr _ fun f _ => worth_draw ..))))))))))))))
  rw [left, right, ← add_assoc]
  refine (mean_le_add_bad _ (g' := fun P => raised (ψ P) + .ofReal (2 ^ (-139 : ℝ))) (B := fun P => ¬ Narrow P.bits)
    (fun P => mean_le_one _ fun _ => one ..) fun P m narrow => ?_).trans (add_le_add ?_ ?_)
  · refine (laws P _ _ _ (not_not.1 narrow) short (moved_fits t.A t.t κ.s).1 (moved_fits t.A t.t κ.s).2 (one P)).trans ?_
    rw [add_comm]
    exact add_le_add_left (raised_mono (mean_mono _ fun f _ => mirrors T N h E F c B κ fit mem bit short U u t P f none m)) _
  · rw [mean_add_const]; exact add_le_add_left (mean_raised ..) _
  · refine le_of_eq_of_le ?_ matrix
    simp only [publics, mean_bind', mean_pure', mean_const]
theorem key_le (eager : Eager) (lowers : Lowers) (hosts : Hosts) (laws : Laws) (mirrors : Mirrors) (matrix : TailMatrix) :
    (mean (unif Halves) fun a => judged c.late κ.s a (trueRows κ a) (After.central F T N (Solo.forger T N F c h B))) ≤
      raised (lowered T N F c κ (trueAll T N h F c B κ)) +
        (.ofReal (2 ^ (-139 : ℝ)) + .ofReal (2 ^ (-140 : ℝ)) + .ofReal (2 ^ (-144 : ℝ))) := by
  have early (a) : judged c.late κ.s a (trueRows κ a) (After.central F T N (Solo.forger T N F c h B)) = mean (sharing T κ.ok) fun x =>
      judged c.late κ.s a (trueRows κ a) (central F T N x (Solo.forger T N F c h B)) := by
    have e (S) : Game.chance ((((toRows κ.s a (trueRows κ a)).comp (After.toInner exactly)).comp (After.toStatic exactly)).comp
        (judge c.late)) S = (judge c.late).chance (fresh ((toRows κ.s a (trueRows κ a)).run S)) := by
      rw [Game.chance, Hop.composes, Hop.composes, Hop.composes]; rfl
    have := eager T N E F (Solo.forger T N F c h B) ((((toRows κ.s a (trueRows κ a)).comp (After.toInner exactly)).comp
      (After.toStatic exactly)).comp (judge c.late)) κ.ok (one_le_two.trans fit.1) (fit.2.1.trans fit.2.2.1)
    simpa only [e, judged] using this
  obtain ⟨U, μ, start, host⟩ := hosts T N E F c κ
  simp only [early]
  rw [mean_comm, ← add_assoc]
  refine (mean_mono _ (lowers T N h E F c B κ fit mem bit short)).trans ?_
  rw [mean_add_const]
  refine add_le_add_left ?_ _
  simp only [host]
  rw [mean_comm]
  refine (mean_mono _ fun y m => standing_le B fit mem bit short laws mirrors matrix U y.2 y.1 (start y m)).trans ?_
  rw [mean_add_const]
  exact add_le_add_left (mean_raised ..) _
end

/-! ## One cell -/
variable (T N h F c) in
/-- The share of the cell of h. -/
def portion (B : (solo T N h F c).Adversary) : ℝ≥0∞ := mean (given Made.law (·.bit = 1)) fun κ => lowered T N F c κ (trueAll T N h F c B κ)
theorem portion_le_one (B) : portion T N h F c B ≤ 1 := mean_le_one _ fun _ => game_le_one ..
theorem small_sum : (2 : ℝ) ^ (-136 : ℝ) + (2 ^ (-139 : ℝ) + 2 ^ (-140 : ℝ) + 2 ^ (-144 : ℝ)) ≤ 2 ^ (-135 : ℝ) := by
  have e (k : ℕ) : (2 : ℝ) ^ (-(k : ℝ)) = 1 / 2 ^ k := by rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
  have := e 136; have := e 139; have := e 140; have := e 144; have := e 135
  norm_num at *
attribute [local irreducible] Law.Calls Leaves judged gridded lowered After.central in
theorem cell_le (rounds : Rounds) (tables : Tables) (long : Long) (tails : Tails) (eager : Eager) (lowers : Lowers) (hosts : Hosts)
    (laws : Laws) (mirrors : Mirrors) (matrix : TailMatrix) (fit : Fit T N h) (B : (solo T N h F c).Adversary) {n : ℕ} {a : ℝ}
    (few : ∀ i, Law.Calls (fun _ => true) (After.central F T N (Solo.forger T N F c h B) i) n) (top : n ≤ 2 ^ 256)
    (terms : let S := After.central F T N (Solo.forger T N F c h B)
      advantage IdealKeygen.circular (toCircular c.late S) + advantage IdealKeygen.openingLwe (toOpening c.late S) +
        (longRate + 2 ^ (-20 : ℝ)) * core c (toLong c.late S) ≤ a) :
    gridded c.late ((After.toStatic After.drawn).run (After.freshBlocks After.drawn (After.central F T N (Solo.forger T N F c h B)))) ≤
      back a (portion T N h F c B).toReal := by
  dsimp only at terms
  have hint := After.hinted _ E F T N (Solo.forger T N F c h B)
  have key := fun κ mem bit short => key_le (κ := κ) B fit mem bit short eager lowers hosts laws mirrors matrix
  generalize After.central F T N (Solo.forger T N F c h B) = S at few terms hint key ⊢
  let J (κ : Made) := mean (unif Halves) fun a => judged c.late κ.s a (trueRows κ a) S
  have one (κ) : J κ ≤ 1 := mean_le_one _ fun _ => judged_le ..
  have split : mean dummies J ≤ (mean dummies fun κ => ind (κ.bit 0 ≠ 1) * J κ) +
      (mean dummies (fun κ => ind (κ.bit 0 = 1 ∧ ¬ (κ.bit = 1 ∧ Keygen.Whole.Bounded κ.value))) +
        mean dummies fun κ => ind (κ.bit = 1) * (ind (κ.bit = 1 ∧ Keygen.Whole.Bounded κ.value) * J κ)) := by
    rw [← mean_add, ← mean_add]
    refine mean_mono _ fun κ _ => ?_
    by_cases b : κ.bit 0 = 1
    swap; · rw [ind_pos b, one_mul]; exact le_self_add
    by_cases g : κ.bit = 1 ∧ Keygen.Whole.Bounded κ.value
    · rw [ind_pos g, ind_pos g.1, one_mul, one_mul]; exact le_add_left le_add_self
    · exact le_add_left (le_add_right ((one κ).trans_eq (ind_pos ⟨b, g⟩).symm))
  have good : (mean (given Made.law (·.bit = 1)) fun κ => ind (κ.bit = 1 ∧ Keygen.Whole.Bounded κ.value) * J κ) ≤
      raised (portion T N h F c B) + (.ofReal (2 ^ (-139 : ℝ)) + .ofReal (2 ^ (-140 : ℝ)) + .ofReal (2 ^ (-144 : ℝ))) := by
    refine le_trans (mean_mono _ fun κ m => ?_) ((mean_add_const ..).trans_le (add_le_add_left (mean_raised ..) _))
    by_cases g : κ.bit = 1 ∧ Keygen.Whole.Bounded κ.value
    · rw [ind_pos g, one_mul]; exact key κ (support_given_subset m) g.1 g.2
    · rw [ind_neg g, zero_mul]; exact zero_le
  have all := (tables c.late S).trans (add_le_add_right (split.trans (add_le_add (long c.late S n few hint top)
    (add_le_add tails.1 ((tails.2 _).trans good)))) _)
  have first := ((mean_const keyed _).symm.trans_le (mean_mono _ fun s _ => rounds c.late S s)).trans_eq
    ((mean_add ..).trans (congrArg₂ _ (mean_const ..) (mean_mul ..)))
  replace all := first.trans (add_le_add_right (mul_le_mul_right all _) _)
  have l0 : 0 ≤ (longRate + 2 ^ (-20 : ℝ)) * core c (toLong c.late S) := by
    have : 0 ≤ longRate := ENNReal.toReal_nonneg
    have : 0 ≤ World.rom.nma65 true (toLong c.late S) := Env.pr_nonneg ..
    unfold core; split_ifs <;> positivity
  have t0 : 0 ≤ advantage IdealKeygen.circular (toCircular c.late S) + advantage IdealKeygen.openingLwe (toOpening c.late S) :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  have a0 : 0 ≤ a := (add_nonneg t0 l0).trans terms
  change _ ≤ _ + _ * (_ + (ENNReal.ofReal ((longRate + 2 ^ (-20 : ℝ)) * core c (toLong c.late S)) + _)) at all
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (portion_le_one B)), raised] at all
  have y0 : 0 ≤ (portion T N h F c B).toReal := ENNReal.toReal_nonneg
  generalize (portion T N h F c B).toReal = y at all y0 ⊢
  generalize (longRate + 2 ^ (-20 : ℝ)) * core c (toLong c.late S) = l at all l0 terms
  generalize advantage IdealKeygen.circular (toCircular c.late S) + advantage IdealKeygen.openingLwe (toOpening c.late S) = b at all t0 terms
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at all
  refine all.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
  linarith [small_sum]

/-! ## All cells -/
attribute [local irreducible] Law.Calls Leaves in
theorem portions_le (ends : Ends) (hosts : Hosts) (gathers : Gathers) (h1 : 2 ≤ T) (h2 : T ≤ N) (h3 : N ≤ 128) {A : Pads.Adversary T N D F}
    {qH M : ℕ} (u : Pads.Counted T N D F A qH M) (top : reach (qH + 6 * M) (M + 1) ≤ 2 ^ 256) :
    ∑ h : Party with h.val < T, (portion T N h F c (guess T N loads D F c h (Pads.padding T N loads D F c A))).toReal ≤
      core c (oblivious T N loads D F c A) := by
  have c0 : 0 ≤ factor c.late := by unfold factor; split_ifs <;> positivity
  let K (κ : Made) : Ladder.KeyOnly .rom := (toForger c.late).run (fresh ((After.toCore exactly).run
    (central F T N (fun _ => ringElement κ.ok) (reseeded T N F (dummy T N loads D F κ A)))))
  have one (κ) : lowered T N F c κ (dummy T N loads D F κ A) ≤ .ofReal (factor c.late) * wins (K κ) + .ofReal (2 ^ (-197 : ℝ)) := by
    have few (i) := (central_costs (one_le_two.trans h1) h2 h3 (reseeded_bounded (dummy_bounded (loads := loads) u κ))
      (fun _ => ringElement κ.ok) 1 1 1 i).calls (c := fun _ => true) marks_le
    exact (ENNReal.ofReal_le_ofReal (ends c.late _ _ (calls_fresh (After.calls_tableless (D := exactly) few))
      (hinted_fresh (hinted_core (central_hinted _))) top (short_fresh (short_core _)))).trans
        (ENNReal.ofReal_add_le.trans (add_le_add_left (ENNReal.ofReal_mul c0).le _))
  rw [← ENNReal.toReal_sum fun h _ => ne_top_of_le_ne_top ENNReal.one_ne_top (portion_le_one _)]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg (mul_nonneg c0 (Env.pr_nonneg ..)) (by positivity)) ?_
  refine le_trans (b := mean (given Made.law (·.bit = 1)) fun κ => lowered T N F c κ (dummy T N loads D F κ A)) ?_ ?_
  · refine (mean_sum ..).symm.trans_le (mean_mono _ fun κ _ => ?_)
    obtain ⟨U, μ, start, host⟩ := hosts T N E F c κ
    simp only [host]
    exact (mean_sum ..).symm.trans_le (mean_mono _ fun y m => gathers T N loads D E F c A κ U y.2 y.1 h1 h2 h3 (start y m))
  · refine (mean_mono _ fun κ _ => one κ).trans ?_
    rw [mean_add_const, mean_mul, ← wins_draw]
    exact (add_le_add_left (ENNReal.ofReal_mul c0).ge _).trans (ENNReal.ofReal_add (mul_nonneg c0 (Env.pr_nonneg ..)) (by positivity)).ge
theorem reach_le (q m : ℕ) : (reach q m : ℝ) ≤ calls q m := by
  have := (Nat.cast_nonneg q : (0 : ℝ) ≤ q); have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  unfold reach calls; rw [max_self]; push_cast; linarith
attribute [local irreducible] Law.Calls Leaves bound price checks back core in
theorem wayBack_of (parts : Parts) (one : OneParty) (reaches : Reaches) (rounds : Rounds) (tables : Tables) (long : Long) (tails : Tails)
    (ends : Ends) (eager : Eager) (lowers : Lowers) (hosts : Hosts) (laws : Laws) (mirrors : Mirrors) (gathers : Gathers)
    (matrix : TailMatrix) : WayBack := fun T N loads D E F c A qH M ε a₀ a₁ a₂ h1 h2 h3 ε0 blind right u terms => by
  intro n
  have pos : 1 ≤ T := one_le_two.trans h1
  have n0 : 0 ≤ n := Figure.calls_nonneg ..
  obtain ⟨z₀, z₁, z₂⟩ := terms 0 pos
  have a0 : 0 ≤ a₀ := le_trans ENNReal.toReal_nonneg z₀
  have a1 : 0 ≤ a₁ := le_trans (add_nonneg (add_nonneg (After.ideal_nonneg ..) (abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _)) z₁
  have k0 (K) : 0 ≤ core c K := by
    have : 0 ≤ World.rom.nma65 true K := Env.pr_nonneg ..
    unfold core; split_ifs <;> positivity
  have a2 : 0 ≤ a₂ := le_trans (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_nonneg (add_nonneg ENNReal.toReal_nonneg (by positivity)) (k0 _))) z₂
  have c0 : 0 ≤ checks (qH + 9 * M) := le_trans (by positivity) (Figure.checks_ge (by positivity))
  have inner := (rises_bound n0 ε0 (show 0 ≤ a₀ + n / 2 ^ 256 by positivity) a1).comp (rises_back a2)
  have whole := Rises.plus c0 (rises_price.comp inner)
  by_cases top : reach (qH + 9 * M) (M + 1) ≤ 2 ^ 256
  swap
  · have big : 1 ≤ n / 2 ^ 256 := (one_le_div (by positivity)).2 (le_trans (by exact_mod_cast (not_le.1 top).le) (reach_le ..))
    refine (Env.pr_le_one ..).trans (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (by positivity)) (by exact_mod_cast pos)) (le_add_of_nonneg_of_le c0 (Figure.one_le_price ?_)))
    have := (rises_bound n0 le_rfl le_rfl a1).nonneg _ ((rises_back a2).nonneg _ (div_nonneg (k0 (oblivious T N loads D F c A)) T.cast_nonneg))
    unfold bound at this ⊢
    linarith
  have card : #{h : Party | h.val < T} = T := (Fin.card_filter_val_lt ..).trans (min_eq_right (h2.trans h3))
  have sum := whole.sum_le _ _ (fun _ _ => ENNReal.toReal_nonneg)
    (portions_le (loads := loads) (c := c) ends hosts gathers h1 h2 h3 u (le_trans (by simp only [reach, max_self]; omega) top)) (card.symm ▸ pos)
  rw [card] at sum
  rw [mul_assoc]
  refine (parts T N loads D E F c _ pos h2 h3).trans (mul_le_mul_of_nonneg_left (le_trans (sum_le_sum fun h m => ?_) sum) (Real.exp_pos _).le)
  have fit : Fit T N h := ⟨h1, h2, h3, (mem_filter.1 m).2⟩
  obtain ⟨t₀, t₁, t₂⟩ := terms h fit.2.2.2
  have few := forger_bounded (loads := loads) (c := c) (h := h) u
  have low (i) := (After.central_costs After.fronted After.imitated After.paid pos h2 h3 few 1 1 1 i).calls (c := fun _ => true) marks_le
  have cell := cell_le rounds tables long tails eager lowers hosts laws mirrors matrix fit _ low top t₂
  have main := one T N h E F c _ _ h1 h2 h3 fit.2.2.2 blind (guess_within (loads := loads) u)
  push_cast at main
  refine main.trans (add_le_add_right (Join.price_after ((reaches T N E F c _ ε _ _ _ pos h2 h3 ε0 right few cell).trans ?_)) _)
  have r0 := rises_rejection.nonneg _ ((rises_back a2).nonneg _ (ENNReal.toReal_nonneg (a := portion T N h F c
    (guess T N loads D F c h (Pads.padding T N loads D F c A)))))
  have m0 := le_trans (add_nonneg (add_nonneg (After.ideal_nonneg ..) (abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _)) (le_refl
    (After.Ideal.table c.late (After.central F T N (forger T N loads D F c h A)) +
      After.advGenerator c.late After.drawn (After.central F T N (forger T N loads D F c h A)) +
      After.advLock c.late After.drawn (After.central F T N (forger T N loads D F c h A))))
  unfold bound
  exact add_le_add (add_le_add_left (add_le_add_left t₀ _) _) (Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left t₁ _) _) (by norm_num)) (by norm_num))
end Graupel.Adaptive.Keygen.Back
