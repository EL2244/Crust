import Common.Tools.ChallengeLaw
import Glaze.Proof.Chain
import Glaze.Witness.Figures

/-! # Glaze: the hops can be met, and controls

Toy games meet all hops at the counts of the row 8 of 8, with a positive chance of a win and a bound under `2⁻⁶²`. A run
of two calls shows what the credit is for, and two runs of one call show that either host may abort alone. The factor `R` is reached, and the product needs its premise on the moment. -/
set_option exponentiation.threshold 600
noncomputable section
namespace Glaze.Witness
open Common Classical Real Glaze Glaze.Terms Glaze.Proof
open scoped ENNReal NNReal

/-! ## The hops at 8 of 8 -/

/-- A win with chance `2⁻¹⁹²`. -/
def rare : PMF Prop := (Common.unif (Fin (2 ^ 192))).map fun i => i = 0

theorem win_rare : win rare = bits 192 := by
  rw [win, ← mean_ind_true, rare, mean_map, mean_ind_eq, unif_apply, Fintype.card_fin, bits_lit, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, one_div]
  norm_cast

/-- One call, and then the verdict `rare`. -/
def afterCall {Q : Type} {R : Q → Type} (x : Q) : Prog Q R Prop := .ask x fun _ => .draw rare .ret

theorem law_afterCall {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (x : Q) (s : σ) :
    (lawWith h (afterCall x) s).map Prod.fst = rare := by
  simp [afterCall, lawWith, PMF.map_bind, PMF.pure_map]

theorem env_afterCall {Q : Type} {R : Q → Type} (E : Env Q R) (x : Q) : E.law (afterCall x) = rare := by
  simp [Env.law, law_afterCall]

/-- The row 8 of 8 at `Q_h = 2¹²⁸` and the caps on the other counts, where 49 keys in 50 pass. -/
def eightTerms : Terms where
  T := 8
  m := 1
  Qh := 2 ^ 128
  Qa := 2 ^ 72
  Qs := 2 ^ 64
  Qrun := 2 ^ 64
  P := 240 * 8380417 * 2 ^ 13 + 1
  R := 50 / 49
  Z := 1 + 0.255 / 2 ^ 72
  ε := bits 40.5
  gridLoss := 0
  α := 5975
  prf := bits 127
  mlwe₆ := bits 192
  rlwe := bits 192
  mlwe₃₈ := bits 192
  grid := bits 192
  st := bits 98

theorem eight_rows : eightTerms.OnRows ∧ eightTerms.InRange := by
  have z : (1 : ℝ) ≤ eightTerms.Z := by simp only [eightTerms]; norm_num
  have p := fun x => (bits_pos x).le
  refine ⟨⟨by decide, by decide, le_rfl, le_rfl, le_rfl, by decide, rfl, rfl, z, ?_, p _, le_rfl, p _⟩,
    by decide, by decide, scorePrime, z, p _, le_rfl, le_rfl, ?_, ?_, p _, p _⟩ <;>
  · simp only [eightTerms]; norm_num

instance : Fact (Nat.Prime (240 * 8380417 * 2 ^ 13 + 1)) := ⟨scorePrime⟩

/-- The field of scores. -/
abbrev Scores := ZMod (240 * 8380417 * 2 ^ 13 + 1)

/-- One toss, for an attempt whose hashed values are off by one. -/
def oneToss : Prog (List (Listed Scores)) (fun _ => Fin 4 → Scores) Prop := afterCall [(1, 0)]

/-- A run with one call, which opens and releases an attempt and changes nothing. -/
def plainRun : Run where
  Q := Unit
  R := fun _ => Unit
  σ := Unit
  prog := afterCall ()
  g := fun _ _ => .pure ((), ())
  g' := fun _ _ => .pure ((), ())
  start := ()
  opens := fun _ => true
  releases := fun _ => true
  credit := fun _ => 1
  aborted := fun _ => False

theorem plain_steps {k : ℝ≥0∞} (k1 : 1 ≤ k) {Qa Qs : ℕ} (ha : 1 ≤ Qa) (hs : 1 ≤ Qs) :
    plainRun.Steps k (fun _ _ _ => 1) Qa Qs := by
  refine ⟨⟨ha, fun _ _ _ => trivial⟩, ⟨hs, fun _ _ _ => trivial⟩, rfl, fun _ => le_rfl, fun _ _ h => h.elim,
    fun x s a _ => ?_⟩
  simp only [plainRun, if_true, mul_one, one_mul]
  exact le_mul_of_one_le_left' k1

theorem plain_first : plainRun.first = rare := by
  simpa [Run.first, plainRun] using law_afterCall plainRun.g () ()

theorem plain_second : plainRun.second = rare := by
  simpa [Run.second, plainRun] using law_afterCall plainRun.g' () ()

/-- The games: each ends in the verdict `rare`, after a deal, a toss or a masked answer. -/
def toyGames : Games where
  real := rare
  one := (given (Common.unif (Fin 50)) fun k => k ≠ 0).bind fun _ => rare
  once := (Common.unif (Fin 50)).bind fun k => if k ≠ 0 then rare else .pure False
  two := rare
  three := rare
  four := rare
  four' := (lawWith (tosses Scores) oneToss False).map Prod.fst
  five := (lawWith (tosses Scores) oneToss False).map fun a => a.1 ∧ ¬ a.2
  five' := (masked (N := 2) (L := Unit) (Γ := ZMod 8380417) fun _ => Finset.univ).law (afterCall ⟨0, (), 1⟩)
  six := (simulated (N := 2) (L := Unit) (Γ := ZMod 8380417) fun _ => Finset.univ).law (afterCall ⟨0, (), 1⟩)
  seven := plainRun.first
  tilted := plainRun.second
  eight := plainRun.second
  capped := rare
  mapped := rare
  nine := rare

theorem toy_dealt : Dealt (50 / 49) toyGames.one toyGames.once := by
  refine ⟨Fin 50, Common.unif (Fin 50), fun k => k ≠ 0, fun _ => rare, ?_, rfl, by simp only [toyGames]⟩
  have h := toReal_event_compl (Common.unif (Fin 50)) {0}
  rw [PMF.toOuterMeasure_apply_singleton, unif_apply, Fintype.card_fin] at h
  rw [show {k : Fin 50 | k ≠ 0} = {0}ᶜ from rfl, h]
  norm_num

theorem toy_hops : Hops eightTerms toyGames := by
  have p := fun x => (bits_pos x).le
  have es1 := one_le_es
  have one : toyGames.one = rare := PMF.bind_const _ _
  have first := plain_first
  have second := plain_second
  have z : (1 : ℝ) ≤ eightTerms.Z := eight_rows.2.2.2.2.1
  have w := win_nonneg rare
  refine ⟨?_, toy_dealt, ?_, ?_, ?_, ?_, ⟨Scores, inferInstance, inferInstance, oneToss, ZMod.card _,
    ⟨by simp [eightTerms], fun _ _ _ => trivial⟩, rfl, rfl⟩, ⟨2, Unit, ZMod 8380417, inferInstance, inferInstance,
    inferInstance, _, _, rfl, rfl⟩, ?_, ⟨plainRun, fun _ _ _ => 1, fun _ _ _ => 0, rfl, rfl, ?_, fun _ _ _ => ?_⟩,
    ⟨plainRun, (first.trans second.symm).symm, rfl, plain_steps (ENNReal.one_le_ofReal.2 (one_le_pow₀ es1))
      (by decide) (by decide)⟩, ?_, ?_, ?_, win_rare.le.trans (bits_anti (by norm_num))⟩
  · rw [one]
    refine le_add_of_nonneg_left ?_
    simp only [once, chan, eightTerms]
    have := p 127; have := p 256; have := p 512; have := p 508; have := p 513
    positivity
  · have d := (dealt_eq toy_dealt).2
    rw [one] at d
    have : 0 ≤ eightTerms.run + eightTerms.pair + eightTerms.trap := by
      simp only [run, pair, trap, eightTerms]
      have := p 127; have := p 192; have := p 256; have := p 248; have := p 249; have := p 293
      norm_num
      positivity
    have := win_nonneg toyGames.once
    change _ ≤ _ + win rare
    linarith
  · have e : 0 ≤ (eightTerms.Qrun : ℝ) * eightTerms.eng := by
      simp only [eng, eightTerms]
      have := p 192; have := p 300
      positivity
    have h1 : 1 ≤ eightTerms.η := one_le_exp (mul_nonneg (Nat.cast_nonneg _) (p _))
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) eightTerms.Qrun) (p 130.7)
    change win rare ≤ _ + _ * (win rare + _)
    nlinarith
  · exact le_add_of_nonneg_left (p _)
  · rw [show toyGames.four' = rare from law_afterCall _ _ _]
    refine le_add_of_nonneg_left ?_
    simp only [ε₁, εP]
    have := p 256; have := p 191.9; have := p 384; have := p 169; have := p 169.9
    positivity
  · rw [show toyGames.six = rare from env_afterCall _ _, show toyGames.seven = rare from first]
    refine le_add_of_nonneg_left ?_
    simp only [mid, ε₂]
    have := p 6000; have := p 165; have := p 212
    positivity
  · simpa [plainRun] using plain_steps (ENNReal.one_le_ofReal.2
      (one_le_mul_of_one_le_of_one_le z (one_le_pow₀ (n := eightTerms.T) es1)))
      (Qa := eightTerms.Qa) (Qs := eightTerms.Qs) (by decide) (by decide)
  · have e0 : 0 ≤ eightTerms.ε := p _
    have := p 67.8
    refine ⟨by simp, fun _ => by simpa using by positivity, by simp, fun _ => ⟨le_rfl, by positivity⟩, by simp⟩
  · rw [show toyGames.eight = rare from second]
    refine le_add_of_nonneg_left ?_
    have := p 221; have := p 165.5
    positivity
  · simp [eightTerms, toyGames]
  · exact le_add_of_nonneg_left (add_nonneg (p _) (p _))

theorem toy_late : win toyGames.five ≤ win toyGames.five' := by
  rw [show toyGames.five' = rare from env_afterCall _ _, ← law_afterCall (tosses Scores) [(1, 0)] False, win, win,
    ← mean_ind_true, ← mean_ind_true, toyGames, mean_map, mean_map]
  exact ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_ind_mono _ fun _ _ h => h.1)

theorem eight_bound : eightTerms.bound eightTerms.core ≤ bits 62 := by
  have p := fun x => (bits_pos x).le
  obtain ⟨η1, small, -⟩ := smallTerms _ eight_rows.1
  have η0 : 0 ≤ eightTerms.η := (exp_pos _).le
  have es1 := one_le_es
  have mid0 : 0 ≤ eightTerms.mid := by
    simp only [mid, ε₂]
    have := p 6000; have := p 165; have := p 212
    positivity
  have post0 : 0 ≤ eightTerms.post := by
    simp only [post]
    have := p 221; have := p 165
    positivity
  have tail0 : 0 ≤ (eightTerms.Qa : ℝ) * (1 / (eightTerms.P : ℝ) ^ 4 + eightTerms.T * bits 169.9) := by
    have := p 169.9
    positivity
  have g : eightTerms.grid = bits 192 := rfl
  have s : eightTerms.st = bits 98 := rfl
  have b : bits 192 ≤ bits 90 := bits_anti (by norm_num)
  have b' : bits 98 ≤ bits 90 := bits_anti (by norm_num)
  have core : eightTerms.core ≤ 7 / 2 ^ 90 := by
    have l := ((loss _ eight_rows.1).2 (eightTerms.grid + eightTerms.st + eightTerms.post)
      (by rw [g, s]; linarith [p 98])).1
    have t : (2 : ℝ) ^ (0.465 : ℝ) ≤ 2 := (rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (rpow_one 2)
    have m := mul_le_mul_of_nonneg_right t
      (show 0 ≤ eightTerms.grid + eightTerms.st + eightTerms.post by rw [g, s]; linarith [p 192, p 98])
    have e : bits 90 = 1 / 2 ^ 90 := bits_lit 90
    unfold Terms.core
    rw [g, s] at l m ⊢
    linarith
  have pre : eightTerms.pre ≤ 1.1 / 2 ^ 63 := by
    have a : bits 191.9 ≤ 1 / 2 ^ 191 := (bits_anti (by norm_num)).trans_eq (bits_lit 191)
    have e : bits 90 = 1 / 2 ^ 90 := bits_lit 90
    have r : εA + eightTerms.ε₁ + eightTerms.εP + eightTerms.Qrun * (2 / (eightTerms.P : ℝ) ^ 3 + bits 169) ≤
        1.09 / 2 ^ 63 := by
      simp only [εA, ε₁, εP, hmax, eightTerms, bits_lit 218, bits_lit 256, bits_lit 384, bits_lit 169]
      norm_num at a ⊢
      linarith
    unfold Terms.pre
    norm_num at r small e ⊢
    norm_num at tail0
    linarith
  have a : bits 130.7 ≤ 1 / 2 ^ 130 := (bits_anti (by norm_num)).trans_eq (bits_lit 130)
  have h1 := mul_le_mul η1.le pre (le_trans ?_ le_rfl) (by norm_num)
  have h2 := mul_le_mul η1.le core (le_trans ?_ le_rfl) (by norm_num)
  · unfold Terms.bound Terms.mpc
    generalize eightTerms.η * eightTerms.pre = u at h1 ⊢
    generalize eightTerms.η * eightTerms.core = v at h2 ⊢
    generalize eightTerms.η = η at η1 η0 ⊢
    simp only [once, chan, pair, trap, eng, run, eightTerms, bits_lit 513, bits_lit 192, bits_lit 127, bits_lit 256, bits_lit 512,
      bits_lit 508, bits_lit 249, bits_lit 293, bits_lit 300, bits_lit 248, bits_lit 62]
    norm_num at a h1 h2 η1 ⊢
    linarith
  · have f : 0 ≤ eightTerms.factor :=
      mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans eight_rows.2.2.2.2.1) _)
        (pow_nonneg (zero_le_one.trans es1) _)) (exp_pos _).le
    exact add_nonneg mid0 (mul_nonneg f (rpow_nonneg (by rw [g, s]; linarith [p 192, p 98]) _))
  · simp only [Terms.pre, εA, ε₁, εP]
    have := p 218; have := p 256; have := p 191.9; have := p 384; have := p 169; have := p 169.9
    positivity

theorem eight_room : 2 ^ 127 / (Ball.card : ℝ) ≤ eightTerms.st ∧ 2 ^ 128 / 2 ^ 256 ≤ eightTerms.prf := by
  have ball : (2 : ℝ) ^ 225 ≤ Ball.card := by exact_mod_cast le_card_Ball
  refine ⟨le_trans (b := 2 ^ 127 / 2 ^ 225) (by gcongr) ?_, ?_⟩ <;>
  · simp only [eightTerms, bits_lit 98, bits_lit 127]; norm_num

/-- At the counts of the row 8 of 8, toy games meet all premises of `Chain` with a win of chance `2⁻¹⁹²`, and the bound
is under `2⁻⁶²`. The values for SelfTargetMSIS and the PRF leave room for a search among the challenges, at two calls a try,
and for a search among keys of 256 bits. The four problems of module-LWE and ring-LWE stand at `2⁻¹⁹²`. In the model Core the linear
rule of security/margins.md gives this value to the three of the engine. For the key it is nominal: the rule puts that term near `2⁻⁵⁵`
at these calls, where it leads (estimated). -/
theorem hopsMet : eightTerms.InRange ∧ Hops eightTerms toyGames ∧ win toyGames.five ≤ win toyGames.five' ∧
    0 < win toyGames.real ∧ eightTerms.bound eightTerms.core ≤ bits 62 ∧
    2 ^ 127 / (Ball.card : ℝ) ≤ eightTerms.st ∧ 2 ^ 128 / 2 ^ 256 ≤ eightTerms.prf :=
  ⟨eight_rows.2, toy_hops, toy_late, (bits_pos 192).trans_eq win_rare.symm, eight_bound, eight_room⟩

/-! ## A run in which the credit is used

The call `true` opens an attempt and draws a hidden bit `v`, which is the state. It is fair in the first game. The second
game adds a lack of `1/4` at `v = 1` and divides by `Z = 5/4`, so the credit at `v = 1` is `2/3`. The call `false` releases: the
second game draws a fair bit, and the weight `Ξ` is `5/4` or `3/4`. At `v = 1` the first game's mass passes `Ξ` times the
second's, by the factor `3/2` that the opening paid ahead. -/

/-- The masses of the first game: call, state, answer and next state. -/
def massFirst : Bool → Bool → Bool × Bool → ℝ≥0
  | true, false, (true, true) => 1 / 2
  | true, false, (false, false) => 1 / 2
  | true, true, (true, true) => 1
  | false, false, (true, false) => 5 / 8
  | false, false, (false, false) => 3 / 8
  | false, true, (true, false) => 15 / 16
  | false, true, (false, false) => 1 / 16
  | _, _, _ => 0

/-- The masses of the second game. -/
def massSecond : Bool → Bool → Bool × Bool → ℝ≥0
  | true, false, (true, true) => 3 / 5
  | true, false, (false, false) => 2 / 5
  | true, true, (true, true) => 1
  | false, _, (_, false) => 1 / 2
  | _, _, _ => 0

/-- The weight: `Ξ` at a release, and one at an opening. -/
def weight : Bool → Bool × Bool → ℝ≥0
  | false, (true, _) => 5 / 4
  | false, (false, _) => 3 / 4
  | true, _ => 1

/-- An opening and a release. The verdict is the released bit. -/
def creditRun : Run where
  Q := Bool
  R := fun _ => Bool
  σ := Bool
  prog := .ask true fun _ => .ask false fun y => .ret (y = true)
  g := fun x s => PMF.ofFintype (fun a => massFirst x s a) (by
    cases x <;> cases s <;> simp only [Fintype.sum_prod_type, Fintype.sum_bool, massFirst] <;> norm_cast <;> norm_num)
  g' := fun x s => PMF.ofFintype (fun a => massSecond x s a) (by
    cases x <;> cases s <;> simp only [Fintype.sum_prod_type, Fintype.sum_bool, massSecond] <;> norm_cast <;> norm_num)
  start := false
  opens := id
  releases := not
  credit := fun s => ((if s then 2 / 3 else 1 : ℝ≥0) : ℝ≥0∞)
  aborted := fun _ => False

/-- The run meets `Steps` with a credit below one and a weight that is not constant, and with no credit the bound on its
release fails. -/
theorem creditUsed : creditRun.Steps ((5 / 4 : ℝ≥0) : ℝ≥0∞) (fun x _ a => weight x a) 1 1 ∧ creditRun.credit true < 1 ∧
    weight false (true, false) ≠ weight false (false, false) ∧
    ¬ creditRun.g false true (true, false) ≤ weight false (true, false) * creditRun.g' false true (true, false) := by
  refine ⟨⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, rfl,
    fun s => ?_, fun _ _ h => h.elim, fun (x s : Bool) ((y, s') : Bool × Bool) _ => ?_⟩, ?_, ?_, ?_⟩
  · cases s <;> simp only [creditRun] <;> norm_cast <;> norm_num [← NNReal.coe_le_coe]
  · change ((if s then 2 / 3 else 1 : ℝ≥0) : ℝ≥0∞) * massFirst x s (y, s') ≤
      (if x then ((5 / 4 : ℝ≥0) : ℝ≥0∞) else 1) * weight x (y, s') * ((if s' then 2 / 3 else 1 : ℝ≥0) : ℝ≥0∞) *
        massSecond x s (y, s')
    cases x <;> cases s <;> cases y <;> cases s' <;>
      simp only [massFirst, massSecond, weight, if_true, Bool.false_eq_true, if_false] <;> norm_cast <;>
      norm_num [← NNReal.coe_le_coe]
  · simp only [creditRun]; norm_cast; norm_num [← NNReal.coe_lt_coe]
  · norm_num [weight, ← NNReal.coe_inj]
  · change ¬ ((15 / 16 : ℝ≥0) : ℝ≥0∞) ≤ (5 / 4 : ℝ≥0) * (1 / 2 : ℝ≥0)
    norm_cast; norm_num [← NNReal.coe_le_coe]

/-! ## Runs in which one host aborts alone

The state records an abort, and the program wins after one opening. -/

/-- The host that aborts with chance `p` at a call, and keeps an abort. -/
def aborting (p : ℝ≥0) (hp : p ≤ 1) (_ : Unit) (s : Bool) : PMF (Unit × Bool) :=
  PMF.ofFintype (fun a => ((if s then (if a.2 then 1 else 0) else if a.2 then p else 1 - p : ℝ≥0) : ℝ≥0∞)) (by
    cases s <;> simp only [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool] <;> norm_cast <;> simp [hp])

/-- One opening, where the first host aborts with chance `p` and the second with chance `p'`. -/
def abortRun (p p' : ℝ≥0) (hp : p ≤ 1) (hp' : p' ≤ 1) : Run where
  Q := Unit
  R := fun _ => Unit
  σ := Bool
  prog := .ask () fun _ => .ret True
  g := aborting p hp
  g' := aborting p' hp'
  start := false
  opens := fun _ => true
  releases := fun _ => false
  credit := fun _ => 1
  aborted := fun s => s = true

theorem abort_steps {p p' k : ℝ≥0} (hp : p ≤ 1) (hp' : p' ≤ 1) (h : 1 - p ≤ k * (1 - p')) :
    (abortRun p p' hp hp').Steps k (fun _ _ _ => 1) 1 0 := by
  refine ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, rfl, fun _ => le_rfl, ?_, ?_⟩
  · rintro x (s : Bool) (rfl : s = true) ⟨u, (s' : Bool)⟩ ha
    cases s'
    · exact absurd (show aborting p hp () true ((), false) = 0 from rfl) ha
    · rfl
  · rintro x (s : Bool) ⟨u, (s' : Bool)⟩ ha
    cases s'
    · cases s
      · change 1 * ((1 - p : ℝ≥0) : ℝ≥0∞) ≤ (k : ℝ≥0∞) * 1 * 1 * ((1 - p' : ℝ≥0) : ℝ≥0∞)
        rw [one_mul, mul_one, mul_one]
        exact_mod_cast h
      · change 1 * ((0 : ℝ≥0) : ℝ≥0∞) ≤ _
        simp
    · exact absurd rfl ha

theorem abort_mean {p : ℝ≥0} (hp : p ≤ 1) :
    mean (lawWith (aborting p hp) (.ask () fun _ => .ret True : Prog Unit (fun _ => Unit) Prop) false)
      (fun r => ind (r.1 ∧ ¬ r.2 = true)) = (1 - p : ℝ≥0) := by
  simp only [lawWith, mean_bind, mean_pure]
  simp [mean, tsum_fintype, Fintype.sum_prod_type, aborting, ind]

theorem abort_chances {p p' : ℝ≥0} (hp : p ≤ 1) (hp' : p' ≤ 1) :
    (abortRun p p' hp hp').first True = (1 - p : ℝ≥0) ∧ (abortRun p p' hp hp').second True = (1 - p' : ℝ≥0) :=
  ⟨(map_alive_true _ _).trans (abort_mean hp), (map_alive_true _ _).trans (abort_mean hp')⟩

/-- A run in which the first host alone aborts, with chance `1/4`, meets `Steps` at the factor one. A run in which the
second host alone aborts, with the chance `1 - 1/Z` that is left at `Z = 5/4`, meets it at the factor `Z`, which is reached. -/
theorem abortsAllowed : ∃ r r' : Run,
    r.Steps 1 (fun _ _ _ => 1) 1 0 ∧ r.first True = 3 / 4 ∧ r.second True = 1 ∧
    r'.Steps (5 / 4) (fun _ _ _ => 1) 1 0 ∧ r'.first True = 1 ∧ r'.second True = 4 / 5 := by
  have a : (1 / 4 : ℝ≥0) ≤ 1 := by norm_num [← NNReal.coe_le_coe]
  have b : (1 / 5 : ℝ≥0) ≤ 1 := by norm_num [← NNReal.coe_le_coe]
  have a' : (1 - 1 / 4 : ℝ≥0) = 3 / 4 := by rw [tsub_eq_iff_eq_add_of_le a]; norm_num
  have b' : (1 - 1 / 5 : ℝ≥0) = 4 / 5 := by rw [tsub_eq_iff_eq_add_of_le b]; norm_num
  have c (x y : ℕ) (hy : y ≠ 0) : (((x : ℝ≥0) / y : ℝ≥0) : ℝ≥0∞) = (x : ℝ≥0∞) / y := by
    rw [ENNReal.coe_div (by exact_mod_cast hy)]; rfl
  refine ⟨abortRun (1 / 4) 0 a zero_le_one, abortRun 0 (1 / 5) zero_le_one b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact abort_steps (k := 1) a zero_le_one (by simp)
  · rw [(abort_chances _ _).1, a']; exact c 3 4 (by norm_num)
  · rw [(abort_chances _ _).2]; simp
  · have := abort_steps (k := 5 / 4) zero_le_one b (by rw [b']; norm_num)
    rwa [show ((5 / 4 : ℝ≥0) : ℝ≥0∞) = 5 / 4 from c 5 4 (by norm_num)] at this
  · rw [(abort_chances _ _).1]; simp
  · rw [(abort_chances _ _).2, b']; exact c 4 5 (by norm_num)

/-! ## Controls -/

/-- Control: where half of the keys pass and each passing key is a win, the factor `R = 2` is reached. -/
theorem factorReached : ∃ G G', Dealt 2 G G' ∧ win G = 1 ∧ win G' = 1 / 2 := by
  have d : Dealt 2 ((given (Common.unif Bool) fun k => k = true).bind fun _ => .pure True)
      ((Common.unif Bool).bind fun k => if k = true then .pure True else .pure False) := by
    refine ⟨Bool, Common.unif Bool, fun k => k = true, fun _ => .pure True, ?_, rfl, by congr; funext k; congr⟩
    rw [show {k : Bool | k = true} = {true} from rfl, PMF.toOuterMeasure_apply_singleton, unif_apply]
    norm_num
  have w : win ((given (Common.unif Bool) fun k => k = true).bind fun _ => .pure True) = 1 := by
    rw [PMF.bind_const]; simp [win]
  exact ⟨_, _, d, w, by linarith [(dealt_eq d).2]⟩

/-- One release, whose bit is always one in the first game and fair in the second. -/
def heavyRun : Run where
  Q := Unit
  R := fun _ => Bool
  σ := Unit
  prog := .ask () fun y => .ret (y = true)
  g := fun _ _ => .pure (true, ())
  g' := fun _ _ => Common.unif (Bool × Unit)
  start := ()
  opens := fun _ => false
  releases := fun _ => true
  credit := fun _ => 1
  aborted := fun _ => False

/-- Control: `Product` fails without its premise on the moment of the weight. -/
theorem momentNeeded : ¬ ∀ (r : Run) (k M : ℝ≥0∞) (w : (x : r.Q) → r.σ → r.R x × r.σ → ℝ≥0∞) (α : ℝ) (Qa Qs : ℕ),
    1 < α → 1 ≤ k → 1 ≤ M → r.Steps k w Qa Qs →
    r.first True ≤ k ^ Qa * (M ^ Qs) ^ α⁻¹ * r.second True ^ (1 - α⁻¹) := by
  intro h
  have steps : heavyRun.Steps 1 (fun _ _ _ => 2) 0 1 := by
    refine ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, rfl, fun _ => le_rfl, fun _ _ h => h.elim,
      fun x s a _ => ?_⟩
    have : heavyRun.g' x s a = 2⁻¹ := (unif_apply (α := Bool × Unit) a).trans (by simp)
    rw [this]
    simpa [heavyRun, ENNReal.mul_inv_cancel] using PMF.coe_le_one _ a
  have b := h heavyRun 1 1 _ 2 0 1 one_lt_two le_rfl le_rfl steps
  have f : heavyRun.first True = 1 := by
    rw [Run.first, map_alive_true]; simp [heavyRun, lawWith, ind]
  have s : heavyRun.second True = 2⁻¹ := by
    rw [Run.second, map_alive_true]
    simp [heavyRun, lawWith, mean_unif, Fintype.sum_prod_type, ind]
  rw [f, s] at b
  simp only [one_pow, ENNReal.one_rpow, one_mul] at b
  exact absurd b (not_le.2 (ENNReal.rpow_lt_one (by simp) (by norm_num)))

end Glaze.Witness
