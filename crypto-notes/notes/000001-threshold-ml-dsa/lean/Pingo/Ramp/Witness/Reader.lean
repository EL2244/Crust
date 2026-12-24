import Pingo.Ramp.Main
import Glaze.Game.Decision.Main

/-! # Pingo: a game with pieces and a shift that are fixed first is a `Reader`

The first code fixes the pieces that a party of `U` holds, the noises of the groups that meet `U`, and a vector that is added to the key, as
corrupt parties can in key generation. Only the other pieces and noises are drawn. `Embeds` bounds this game. At errors of width zero, and
at widths from 1 to 7.2, a test on the integers wins the problem with continuous errors, so the advantage in the bound is no constant. A test on the differences alone gains
nothing at any width, also after the rounding and the shifts of the reductions. -/
noncomputable section
namespace Pingo.Ramp.Witness
open Classical Finset MeasureTheory Common Coin JointTest
open scoped ENNReal
variable {K : Ramp} {ρ : Row} (U : Finset (Fin ρ.N)) {Q : Type} {R : Q → Type}

/-- The hidden pieces and noises of `d`, and the others of `w`. -/
def glue (w d : K.Draw ρ) : K.Draw ρ := let p V := if U ⊆ V.1 then d.piece V else w.piece V
  ⟨p, fun G => ∑ V with Disjoint V.1 G.1, p V + if Disjoint G.1 U then d.noise G else w.noise G⟩
/-- A game whose first code fixes the known values. -/
structure Fixed (K : Ramp) (ρ : Row) (Q : Type) (R : Q → Type) where
  (X : Type) (before : Mat → Common.Prog Q R X) (own : X → K.Draw ρ) (extra : X → Pair)
  (after : X → K.Draw ρ → Pair → Vec 6 Fq → Common.Prog Q R Prop)
def Fixed.play (F : Fixed K ρ Q R) : Common.Prog Q R Prop := do
  let A ← sample (unif Mat); let x ← F.before A; let d := glue U (F.own x) (← sample (K.draw ρ))
  F.after x (d.opened U) (frac (d.total + F.extra x)) (image A (int (d.total + F.extra x)))
def Fixed.reader (F : Fixed K ρ Q R) : Reader K ρ Q R :=
  ⟨F.X, F.before, fun x _ => ((F.own x).opened U).total + F.extra x, fun x o => F.after x (glue U (F.own x) o)⟩

theorem opened_glue (w d : K.Draw ρ) : (glue U w d).opened U = glue U w (d.opened U) := by
  refine congrArg₂ Draw.mk (funext fun V => by simp only [glue, Draw.opened]; split_ifs <;> rfl) (funext fun G => ?_)
  simp only [glue, Draw.opened, Draw.noise]
  split_ifs with h
  · rw [add_sub, add_sub, sub_eq_sub_iff_add_eq_add, add_right_comm, add_right_comm _ (d.est G), ← sum_add_distrib, ← sum_add_distrib]
    exact congrArg (· + _) (sum_congr rfl fun V _ => by split_ifs <;> simp [add_comm])
  · exact congrArg (· + _) (sum_congr rfl fun V hV => by
      have : ¬ U ⊆ V.1 := fun e => h ((mem_filter.1 hV).2.mono_left e).symm
      simp only [if_neg this])
theorem total_glue (w d : K.Draw ρ) : (glue U w d).total = d.hidden U + (w.opened U).total := by
  simp only [Draw.total, Draw.hidden, Draw.opened, glue, sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun V _ => by split_ifs <;> simp
/-- The game is a `Reader`, so its chance is bounded as in `Embeds`. -/
theorem fixed_reads (F : Fixed K ρ Q R) : F.play U = (F.reader U).play U ∧ ∀ (E : Env Q R) (a : ℝ × ℝ), ρ ∈ rows → K.Roomy ρ a →
    #U = ρ.f → E.Pr (F.play U) ≤ (1 + 2⁻¹ ^ 14) * (mlweC a (reading E rounding ((F.reader U).reduce U a)) +
      E.Pr do (F.reader U).ideal U (← sample (unif _)) (← sample (unif _))) := by
  have e : F.play U = (F.reader U).play U := by
    simp only [Fixed.play, Reader.play, Fixed.reader, opened_glue, total_glue, add_assoc]
  exact ⟨e, fun E a row fit hU => e ▸ (embeds.1 ρ K U a Q R E _ row fit hU).1⟩

/-- A test that reads the matrices and the differences alone has no advantage. -/
theorem differences_alone (a : ℝ × ℝ) (G : Square × Mat → RealPair → ℝ≥0∞) : mlweC a (fun M f _ => G M f) = 0 := by
  simp only [mlweC, mean_const, sub_self, abs_zero]
/-- The advantage at which the claims on a ramp end is `p` times an advantage against MLWE with a rounded secret. -/
theorem advantage_rounded (a : ℝ × ℝ) (D : K.Draw ρ × Pair → World.rom.Distinguisher (Vec 6 Fq)) : advantage U a D =
    ((Common.unif Square).toOuterMeasure {A | Function.Bijective A.app}).toReal * mlweR a.1 a.2 (Proof.plain World.rom.env (dealer D) U a) := by
  rw [advantage, sameProblem _ a rounding _ Proof.measurable_rounding]
  exact (congrArg (mlweC a) (Proof.reading_eq World.rom.env (dealer D))).trans (normalForm'.2.2 a _).1
/-- A test that reads matrix, seed, open values and fraction, and not `t`, gains nothing through either reduction. -/
theorem without_t (a : ℝ × ℝ) (G : K.Draw ρ × Pair → Rho × Mat → Common.P Prop) :
    advantage U a (fun o x _ => G o x) = 0 ∧ mlweC a (normalForm (K.rounded U a fun o x _ => G o x)) = 0 := by
  have z (D : Mat → RealPair → ℝ≥0∞) : mlweR a.1 a.2 (fun A f _ => D A f) = 0 := by simp only [mlweR, mean_const, sub_self, abs_zero]
  exact ⟨(advantage_rounded U a _).trans (mul_eq_zero_of_right _ (z fun A f => Proof.plain World.rom.env (dealer fun o x _ => G o x) U a A f 0)),
    (normalForm'.2.2 a _).1.trans (mul_eq_zero_of_right _ (z fun A f => K.rounded U a (fun o x _ => G o x) A f 0))⟩
/-- Control: at widths from 1 to 7.2, the test of `Glaze.Game.Decision.Won` has an advantage of at least 0.9. -/
theorem won (a : ℝ × ℝ) (a₁ : 1 ≤ a.1) (b₁ : a.1 ≤ 7.2) (a₂ : 1 ≤ a.2) (b₂ : a.2 ≤ 7.2) :
    0.9 ≤ mlweC a (reading World.rom.env Glaze.Game.rounding (Glaze.Game.normalForm Glaze.Game.Decision.short)) := by
  have up {x : ℝ} (h : 1 ≤ x) (h' : x ≤ 7.2) : 1 ≤ √(x ^ 2 + 2⁻¹ ^ 10) ∧ √(x ^ 2 + 2⁻¹ ^ 10) ≤ 7.3 ∧ √(√(x ^ 2 + 2⁻¹ ^ 10) ^ 2 - 2⁻¹ ^ 10) = x :=
    ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩,
      by rw [Real.sq_sqrt (by positivity), add_sub_cancel_right, Real.sqrt_sq (by linarith)]⟩
  have := Glaze.Game.Decision.Main.won (_, _) (up a₁ b₁).1 (up a₁ b₁).2.1 (up a₂ b₂).1 (up a₂ b₂).2.1
  rw [Glaze.Game.narrower, (up a₁ b₁).2.2, (up a₂ b₂).2.2] at this
  exact this.trans_eq (sameProblem _ a _ _ Glaze.Game.NormalForm.measurable_rounding)
theorem in_range {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (g : α → α × β) :
    mean (unif (α × β)) (fun u => ind (∃ x, g x = u)) ≤ (Fintype.card β : ℝ≥0∞)⁻¹ := by
  refine (mean_ind_mono _ fun u _ ⟨x, h⟩ => (⟨x, mem_univ x, h.symm⟩ : ∃ x ∈ univ, u = g x)).trans ((mean_ind_exists_le ..).trans_eq ?_)
  simp only [mean_ind_eq, unif_apply, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (.inl (by simp)) (.inl (by simp)), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
theorem many {n k : ℕ} (h : k ≤ n * 256) : (Fintype.card (Vec n Fq) : ℝ≥0∞)⁻¹ ≤ .ofReal (2⁻¹ ^ k) := by
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ← ENNReal.inv_pow, ENNReal.inv_le_inv,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact_mod_cast (Nat.pow_le_pow_right two_pos h).trans (Nat.pow_le_pow_left (by norm_num [q]) _)
/-- Control: with no errors, the test whether the integers are an image of the matrices has an advantage near one. -/
theorem no_errors : 1 - 2⁻¹ ^ 1000 ≤ mlweC (0, 0) fun M _ b => ind (∃ x, (M.1.app x, M.2.app x) = b) := by
  have z (n) : Common.normal n 0 = Measure.dirac 0 := Measure.pi_eq fun s hs => by
    simp [Measure.dirac_apply' _ (.univ_pi hs), Measure.dirac_apply' _ (hs _), Set.indicator_apply, prod_boole]
  have o (n) : modq (fun _ : Fin (n * 256) => (0 : ℤ)) = 0 := funext fun _ => Int.cast_zero
  have real (M : Square × Mat) (x) : ind (∃ y, (M.1.app y, M.2.app y) = (M.1.app x, M.2.app x)) = 1 := ind_pos ⟨x, rfl⟩
  have low := ENNReal.toReal_le_of_le_ofReal (by positivity) ((mean_mono (unif (Square × Mat)) fun M _ =>
    (in_range fun x => (M.1.app x, M.2.app x)).trans (many (k := 1000) (by norm_num))).trans_eq (mean_const ..))
  generalize (2⁻¹ ^ 1000 : ℝ) = ε at low ⊢
  simp only [mlweC, z, Measure.dirac_prod_dirac, lintegral_dirac, Pi.zero_apply, round_zero, o, add_zero, real, mean_const, ENNReal.toReal_one]
  exact le_trans (sub_le_sub_left low 1) (le_abs_self _)
end Pingo.Ramp.Witness
