import Pingo.Bound.Witness.Figures
import Glaze.Witness.Chain

/-! # Pingo: the hops can be met, and controls

Toy games meet all hops on each row, with a positive chance of a win and a small bound. Small runs reach the bounds of the
general theorems, and controls show that each needs its premise. -/
set_option exponentiation.threshold 700
noncomputable section
namespace Pingo.Bound.Witness
open Common Classical Real MeasureTheory
open Glaze (win NearOne)
open Glaze.Terms (bits es)
open Glaze.Proof
open Glaze.Witness (rare win_rare afterCall law_afterCall plainRun plain_steps plain_first plain_second)
open Pingo.Bound.Proof
open Pingo.Scores (cutFactor)
open Pingo.Coin (eps)
open scoped ENNReal

/-! ## The hops -/

/-- The host that answers a call with nothing. -/
def still (_ _ : Unit) : PMF (Unit × Unit) := .pure ((), ())

/-- One call that changes nothing, and then a win with chance `2⁻¹⁹²`. -/
def plainSwap : Swap := ⟨Unit, fun _ => Unit, Unit, afterCall (), still, still, ()⟩

/-- The same, with a count that stays at zero. -/
def plainFlags : Flags := ⟨Unit, fun _ => Unit, Unit, afterCall (), still, (), fun _ => true, fun _ => 0⟩

lemma swap_between : Between rare plainSwap.first plainSwap.second rare :=
  ⟨(congrArg win (law_afterCall still () ())).ge, (congrArg win (law_afterCall still () ())).le⟩

lemma run_between : Between rare plainRun.first plainRun.second rare :=
  ⟨(congrArg win plain_first).ge, (congrArg win plain_second).le⟩

lemma plain_flags {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Between rare plainFlags.free (plainFlags.capped k) rare ∧ plainFlags.Steps n ∧ ∀ x s, plainFlags.rises x s = 0 := by
  have e : plainFlags.free = rare := law_afterCall still () ()
  have e' : plainFlags.capped k = rare := by
    rw [← e, Flags.capped, Flags.free]; congr 1; funext a; simp [plainFlags, Nat.lt_of_succ_le hk]
  exact ⟨⟨(congrArg win e).ge, (congrArg win e').le⟩, ⟨⟨hn, fun _ _ _ => trivial⟩, rfl, fun _ _ _ _ => Nat.zero_le _⟩,
    fun _ _ => by rw [Flags.rises, ← mean_ind]; simp [plainFlags]⟩

lemma no_failure : LoopFails 0 :=
  ⟨Unit, Unit, Unit, fun _ => Unit, still, .ret (some ()), (), fun _ => by rw [← mean_ind]; simp [lawWith], zero_le⟩

lemma plain_spends {L : ℝ} (h : 0 ≤ L) : Spends plainSwap.g (fun _ _ => 0) plainSwap.prog plainSwap.start L :=
  fun _ _ _ _ => show 0 ≤ L - 0 by linarith

/-- One game in all places. -/
def toyGames (R : ℕ) : Games R :=
  ⟨rare, rare, fun _ => ⟨rare, rare, fun _ => rare, rare, rare, rare, rare, rare, rare, rare, rare, rare⟩⟩

lemma toy_key {x : Coin.Row × Printed} (hx : x ∈ lines) {y : ℝ} (hy : bits 192 ≤ y) :
    KeyHops (lineTerms x (2 ^ 128) (2 * y)) ((toyGames 1).key 0) := by
  set t := lineTerms x (2 ^ 128) (2 * y) with ht
  have h : t.OnLine x := line_met hx (by norm_num) _
  have r := (ranges.2.2 x hx t h).2
  have p := fun y => (bits_pos y).le
  have a : t.advK = y ∧ t.advST = y := by constructor <;> simp [ht, lineTerms, capTerms]
  have one : 1 ≤ t.Qa ∧ 1 ≤ t.Qs := ⟨Nat.one_le_two_pow, Nat.one_le_two_pow⟩
  have es1 := one_le_es
  obtain ⟨f1, f2, f3⟩ := plain_flags one.1 le_rfl
  refine ⟨le_add_of_nonneg_left ?_, le_add_of_nonneg_left ?_, fun i => le_add_of_nonneg_left ?_,
    ⟨plainSwap, fun _ _ => 0, 1, swap_between, le_trans (by norm_num) low_77_6, ⟨le_rfl, fun _ _ _ => trivial⟩,
      plain_spends ?_, fun _ _ => ?_⟩,
    ⟨plainSwap, fun _ _ => 0, fun _ _ => 0, fun _ => false, swap_between, plain_spends ?_, plain_spends r.key.2,
      ⟨Nat.zero_le _, fun _ _ _ => trivial⟩, fun _ _ => ?_⟩,
    le_add_of_nonneg_left ?_, ⟨plainRun, fun _ _ _ => 1, run_between, ?_, fun _ _ _ => ?_⟩,
    le_add_of_nonneg_left (mul_nonneg (by positivity) (p _)),
    ⟨plainRun, run_between, plain_steps (ENNReal.one_le_ofReal.2 (one_le_pow₀ es1)) one.1 one.2⟩,
    ⟨plainFlags, f1, f2, fun x s => f3 x s ▸ no_failure⟩,
    ⟨plainFlags, (plain_flags one.1 (by norm_num)).1, f2, fun x s => f3 x s ▸ zero_le⟩, ?_, win_rare.le.trans (hy.trans_eq a.2.symm)⟩
  · unfold Terms.guesses; simp only [bits_num]; positivity
  · unfold Terms.coin; simp only [bits_num]; positivity
  · have := p 169.9
    fin_cases i <;> simp only [Terms.change, bits_num] <;> simp <;> positivity
  · have := h.row.sBlock.1; have := h.row.sPool.1; positivity
  · have := p 86.9
    have a1 : 1 < t.α₁ := by linarith [r.α₁.1]
    rw [show plainSwap.g' = plainSwap.g from rfl, renyi_self a1]
    exact ENNReal.one_le_ofReal.2 (one_le_exp (by rw [mul_zero, add_zero]; positivity))
  · exact mul_nonneg (by positivity) (p _)
  · rw [show plainSwap.g' = plainSwap.g from rfl, renyi_self (by norm_num)]; simp
  · exact add_nonneg (mul_nonneg (by positivity) (mul_nonneg (zero_le_one.trans es1)
      (mul_nonneg (pow_nonneg zero_le_two _) (pow_nonneg (by norm_num) _)))) (mul_nonneg (by positivity) (p _))
  · simpa [plainRun] using plain_steps (ENNReal.one_le_ofReal.2 (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le r.Z.1 (one_le_pow₀ (n := t.active) one_le_cut)) (one_le_pow₀ (n := t.active) es1)))
      one.1 one.2
  · have := eps_pos
    exact ⟨by simp, fun _ => by simpa using by positivity, by simp⟩
  · have η : 1 ≤ t.ηK := le_add_of_nonneg_right (p _)
    change win rare ≤ t.ηK * (t.advK + win rare)
    rw [win_rare, a.1]
    nlinarith [p 192, hy]

lemma clashes_nonneg (t : Terms) : 0 ≤ t.clashes := by unfold Terms.clashes; simp only [bits_num]; positivity

lemma toy_met {x : Coin.Row × Printed} (hx : x ∈ lines) {y : ℝ} (hy : bits 192 ≤ y) : let t := lineTerms x (2 ^ 128) (2 * y)
    t.Caps ∧ t.InRange ∧ Hops t (toyGames t.R) ∧ 0 < win (toyGames t.R).real ∧ t.bound ≤ 0.72 / 2 ^ 80 + 2 ^ 12 * y := by
  intro t
  have h : t.OnLine x := line_met hx (by norm_num) _
  have hN := (row_sizes _ (line_row hx)).2.2.2
  have w := Proof.win_nonneg rare
  refine ⟨h.row.caps, (ranges.2.2 x hx t h).2, ⟨le_add_of_nonneg_left ?_, ?_, fun _ => toy_key hx hy⟩,
    (bits_pos 192).trans_eq win_rare.symm, ?_⟩
  · exact clashes_nonneg t
  · have o : 0 ≤ t.onceK := by
      change 0 ≤ (keysOf x.1).once (2 ^ 128)
      simp only [Keys.once, keysOf, bits_num]; positivity
    have u : 0 ≤ t.runK := by
      change 0 ≤ (keysOf x.1).run (2 ^ 128)
      simp only [Keys.run, bits_num]; positivity
    change win rare ≤ t.onceK + ∑ _r : Fin (2 ^ 10), (t.runK + win rare)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  · have y0 := (bits_pos 192).le.trans hy
    have seed : 0 ≤ (keysOf x.1).oneSeed (2 ^ 128) := by unfold Keys.oneSeed; simp only [bits_num]; positivity
    set s := lineTerms x (2 ^ 128) 0 with hs
    have h₀ : s.OnLine x := line_met hx (by norm_num) _
    have zero : s.advK + s.advST = 0 := add_halves _
    have free := bound_small hx (k := keysOf x.1) h₀ hN (by norm_num [keysOf]) (le_add_of_nonneg_right seed) rfl rfl rfl
      zero.ge (zero.le.trans (bits_pos _).le) le_rfl
    have c0 := (core_le h₀.row.caps h₀.row.Z le_rfl h₀.orders.2 h₀.row.ηK zero.ge (zero.le.trans (bits_pos 192).le) le_rfl).1
    have o0 : 0 ≤ s.outer s.core := by unfold Terms.outer; positivity
    have adv : t.advK + t.advST = 2 * y := add_halves _
    have last := (loss_line hx h (by rw [adv]; linarith) adv.le (by linarith)).2
    have two : (2 : ℝ) ^ (0.59 : ℝ) ≤ 2 := (rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (rpow_one 2)
    have last' := last.trans (mul_le_mul_of_nonneg_right two (by linarith))
    have a := bits_floor (x := 126.5) 126 (by norm_num)
    have b : bits 90.8 ≤ 0.71 / 2 ^ 90 := (bits_anti (x := 90.5) (by norm_num)).trans
      (bits_up 90 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have R : (s.R : ℝ) = 2 ^ 10 := by simp only [hs, lineTerms, capTerms]; norm_num
    have e : t.bound = s.once + s.R * (s.run + s.coin + s.chk + t.outer t.core) := rfl
    rw [Terms.bound, Terms.perKey, R] at free
    rw [e, R]; linarith

/-- On each row, at `2¹²⁸` calls, `R = 2¹⁰`, the caps on the other counts and two advantages of `y ≥ 2⁻¹⁹²`, toy games with no protocol
in them meet all premises of `Chain` with a win of positive chance, and the bound is at most `0.72 · 2⁻⁸⁰ + 2¹² y`. The value `2⁻⁹⁸` leaves
room for a search among the challenges at two calls a try, and gives `2⁻⁸⁰`. For MLWE it lies under the linear rule of
security/margins.md. Calls over a price of 179 bits, that of the hidden sum on a ramp in the model Rough, give `2⁻³⁸`. -/
theorem hopsMet : (∀ x ∈ lines, ∀ y, bits 192 ≤ y → let t := lineTerms x (2 ^ 128) (2 * y)
      t.Caps ∧ t.InRange ∧ Hops t (toyGames t.R) ∧ 0 < win (toyGames t.R).real ∧ t.bound ≤ 0.72 / 2 ^ 80 + 2 ^ 12 * y) ∧
    2 ^ 127 / (Ball.card : ℝ) ≤ bits 98 ∧ 0.72 / 2 ^ 80 + 2 ^ 12 * bits 98 ≤ bits 80 ∧
    0.72 / 2 ^ 80 + 2 ^ 12 * (2 ^ 128 / 2 ^ 179) ≤ bits 38 :=
  ⟨fun _ hx _ hy => toy_met hx hy, Glaze.Witness.eight_room.1, by rw [bits_lit, bits_lit]; norm_num, by rw [bits_lit]; norm_num⟩

/-! ## The sure total -/

/-- The host whose bit is always one. -/
def always (_ _ : Unit) : PMF (Bool × Unit) := .pure (true, ())
/-- The host whose bit is fair. -/
def fair (_ _ : Unit) : PMF (Bool × Unit) := unif (Bool × Unit)
/-- One call, whose bit is the result. -/
def oneBit : Prog Unit (fun _ => Bool) Bool := .ask () .ret

lemma fair_apply (a : Bool × Unit) : fair () () a = 2⁻¹ := (unif_apply a).trans (by simp)

lemma bit_moment (x s : Unit) : renyi 2 (always x s) (fair x s) ≤ .ofReal (exp (log 2)) := by
  rw [exp_log two_pos, renyi, tsum_fintype]
  simp [Fintype.sum_prod_type, always, show ∀ a, fair x s a = 2⁻¹ from fair_apply, PMF.pure_apply]
  norm_num

lemma bit_chances : (lawWith always oneBit ()).toOuterMeasure {a | a.1 = true} = 1 ∧
    (lawWith fair oneBit ()).toOuterMeasure {a | a.1 = true} = 2⁻¹ := by
  constructor <;> rw [← mean_ind]
  · simp [oneBit, lawWith, always]
  · simp [oneBit, lawWith, fair, mean_unif, Fintype.sum_prod_type, ind]

/-- One call at the order 2 and the price `ln 2` has a total of `ln 2` and reaches the bound of `Masks.SureTotal`. -/
theorem totalReached : (∀ x s, renyi 2 (always x s) (fair x s) ≤ .ofReal (exp (log 2))) ∧
    Spends always (fun _ _ => log 2) oneBit () (log 2) ∧
    (lawWith always oneBit ()).toOuterMeasure {a | a.1 = true} =
      .ofReal (exp (log 2 / 2)) * (lawWith fair oneBit ()).toOuterMeasure {a | a.1 = true} ^ (1 - (2 : ℝ)⁻¹) := by
  refine ⟨bit_moment, fun _ _ => (sub_self _).ge, ?_⟩
  rw [bit_chances.1, bit_chances.2, div_eq_mul_inv, exp_mul, exp_log two_pos,
    ← ENNReal.ofReal_rpow_of_pos two_pos, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_ofNat, ENNReal.mul_inv_cancel (by simp) (by simp),
    ENNReal.one_rpow]

/-- Control: the composition fails for a total `L ≥ 0` that does not bound the prices. -/
theorem totalNeeded : ¬ ∀ (Q σ α : Type) (R : Q → Type) (g g' : (x : Q) → σ → PMF (R x × σ)) (price : Q → σ → ℝ)
    (A : Prog Q R α) (s : σ) (a L : ℝ), 1 < a → (∀ x s, renyi a (g x s) (g' x s) ≤ .ofReal (exp (price x s))) → 0 ≤ L →
    ∀ E : Set (α × σ),
      (lawWith g A s).toOuterMeasure E ≤ .ofReal (exp (L / a)) * (lawWith g' A s).toOuterMeasure E ^ (1 - a⁻¹) := by
  intro h
  have b := h _ _ _ _ always fair _ oneBit () 2 0 one_lt_two bit_moment le_rfl {a | a.1 = true}
  rw [bit_chances.1, bit_chances.2] at b
  simp only [zero_div, exp_zero, ENNReal.ofReal_one, one_mul] at b
  exact absurd b (not_le.2 (ENNReal.rpow_lt_one (by simp) (by norm_num)))

/-! ## The moment -/

/-- A fair bit, as a measure. -/
def coinFlip : Measure Bool := (unif Bool).toMeasure

instance : IsProbabilityMeasure coinFlip := PMF.toMeasure.isProbabilityMeasure _

lemma integral_flip (u : Bool → ℝ) : ∫ y, u y ∂coinFlip = (u true + u false) / 2 := by
  rw [coinFlip, PMF.integral_eq_sum]; simp [unif_apply]; ring

/-- The density `1 ± ε` on a fair bit meets the three bounds. Control: the density `1 ± 2 ε` has mean one and lies within `2.01 ε`
of one, and its moment of order 2 passes the bound. So the bound on the variance is needed. -/
theorem varianceNeeded : NearOne coinFlip (fun y => if y then 1 + eps else 1 - eps) eps ∧
    let Ξ : Bool → ℝ := fun y => if y then 1 + 2 * eps else 1 - 2 * eps
    ∫ y, Ξ y ∂coinFlip = 1 ∧ (∀ y, |Ξ y - 1| ≤ 2.01 * eps) ∧ exp (0.51 * 2 ^ 2 * eps ^ 2) < ∫ y, Ξ y ^ (2 : ℝ) ∂coinFlip := by
  have e := eps_pos
  have e2 : 0 < eps ^ 2 := by positivity
  refine ⟨⟨by rw [integral_flip]; simp, fun y => ?_, ?_⟩, by rw [integral_flip]; simp, fun y => ?_, ?_⟩
  · cases y <;> simp [abs_of_pos e] <;> linarith
  · rw [integral_flip]; simp; linarith
  · cases y <;> simp [abs_mul, abs_of_pos e] <;> linarith
  · have s := eps_sq
    have b := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := 0.51 * 2 ^ 2 * eps ^ 2)
      (by rw [abs_of_nonneg (by positivity)]; linarith))).2
    rw [integral_flip]; simp only [rpow_two, if_true, Bool.false_eq_true, if_false]
    nlinarith

/-! ## Counts and rounds -/

/-- One marked call, whose fair bit raises the count by `j`. -/
def jump (j : ℕ) : Flags where
  Q := Unit
  R := fun _ => Unit
  σ := ℕ
  prog := .ask () fun _ => .ret True
  g := fun _ s => (unif Bool).map fun b => ((), if b then s + j else s)
  start := 0
  marks := fun _ => true
  count := id

lemma jump_rare (j : ℕ) (x : Unit) (s : ℕ) : (jump j).rises x s ≤ 2⁻¹ := by
  unfold Flags.rises
  rw [← mean_ind]
  simp only [jump, mean_map, mean_unif, Fintype.sum_bool, id]
  simpa [ind] using ENNReal.div_le_div_right (ind_le_one (s < s + j)) 2

lemma jump_chance {j : ℕ} (h : 0 < j) : (jump j).law.toOuterMeasure {a | j ≤ (jump j).count a.2} = 2⁻¹ := by
  rw [← mean_ind]
  simp [Flags.law, jump, lawWith, mean_unif, ind, h.ne']

/-- One call that raises the count by one with chance one half reaches the bound of `Counts`. Control: if it raises the count
by two, all other premises hold, and the count reaches two with chance one half, where the bound is zero. -/
theorem stepNeeded : ((jump 1).Steps 1 ∧ (∀ x s, (jump 1).rises x s ≤ 2⁻¹) ∧
      (jump 1).law.toOuterMeasure {a | 1 ≤ (jump 1).count a.2} = (1 : ℕ).choose 1 * 2⁻¹ ^ 1) ∧
    (Law.Calls (jump 2).marks (jump 2).prog 1 ∧ (jump 2).count (jump 2).start = 0 ∧ ∀ x s, (jump 2).rises x s ≤ 2⁻¹) ∧
    ((1 : ℕ).choose 2 : ℝ≥0∞) * 2⁻¹ ^ 2 < (jump 2).law.toOuterMeasure {a | 2 ≤ (jump 2).count a.2} := by
  refine ⟨⟨⟨⟨le_rfl, fun _ => trivial⟩, rfl, fun x s a ha => ?_⟩, jump_rare 1, by rw [jump_chance one_pos]; simp⟩,
    ⟨⟨le_rfl, fun _ => trivial⟩, rfl, jump_rare 2⟩, by rw [jump_chance two_pos]; simp⟩
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
  cases b
  · exact Nat.le_add_right _ _
  · exact le_rfl

/-- A round that goes on if a fair bit from the host is zero. -/
def flipRound : Prog Unit (fun _ => Bool) (Option Unit) := .ask () fun b => .ret (if b then some () else none)

/-- Rounds that each go on with chance one half reach the bound of `Rounds`. -/
theorem roundsReached (n : ℕ) : (lawWith fair (firstSome flipRound n) ()).toOuterMeasure {a | a.1 = none} = 2⁻¹ ^ n := by
  rw [← mean_ind]
  induction n with
  | zero => simp [firstSome_zero]
  | succ n ih =>
    rw [firstSome_succ, lawWith_seq, mean_bind, pow_succ, ← ih]
    simp [flipRound, lawWith, fair, mean_unif, Fintype.sum_prod_type, div_eq_mul_inv]

end Pingo.Bound.Witness
