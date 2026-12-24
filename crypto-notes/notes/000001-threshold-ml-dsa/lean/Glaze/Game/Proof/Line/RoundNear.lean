import Glaze.Game.Proof.Line.Units
/-! # The law of a round, from the laws of its draws -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Heavy Pingo.Scores
open Finset hiding image
open scoped ENNReal

variable {α β : Type}
theorem andThen_near {s s' : PMF (Option α)} {k k' : α → PMF (Option β)} {ε η : ℝ≥0∞} (h : Common.excess s s' ≤ ε)
    (h' : ∀ a, Common.excess (k a) (k' a) ≤ η) : Common.excess (andThen s k) (andThen s' k') ≤ ε + η := by
  refine (excess_bind_le_add s s' (ε := η) fun o _ => ?_).trans (add_le_add_left h _)
  cases o
  exacts [(excess_self _).le.trans zero_le, h' _]
theorem andThen_none (s : PMF (Option α)) : andThen s (fun _ => (pure none : PMF (Option β))) = pure none := by
  rw [andThen, show (fun o : Option α => o.elim (pure none) fun _ => (pure none : PMF (Option β))) = fun _ => pure none from
    funext fun o => by cases o <;> rfl]
  exact PMF.bind_const ..

variable {ρ : Row} {C : Finset (Party ρ)} {e : Party ρ → Option Entry} {c : Chal} {h : ℕ}
theorem draw_none (bad : ¬ ∀ l ∈ C, ∃ x ∈ e l, Small ρ c x) (Q : Proposal) : (Q.draw C e c).run = pure none := by
  have no (ω : Party ρ → Twist .spec) (p : Prop) : ¬ (Provable C e ω c ∧ p) := fun g => bad fun l hl =>
    let ⟨x, hx, r⟩ := g.1 l hl; ⟨x, hx, r.1, r.2.1, r.2.2.1, r.2.2.2.1⟩
  simp only [Proposal.draw, run_bind, if_neg (no _ _)]
  exact (congrArg _ (funext fun y => (congrArg _ (funext fun n => andThen_none _)).trans (andThen_none _))).trans (andThen_none _)

theorem draw_near (point : PointNear) (scores : ScoresNear) (turned : TurnedNear) (twist : TwistNear) (o : Occurs C c h)
    (fit : ∀ l ∈ C, ∃ x ∈ e l, Small ρ c x) (j : Fin 3) : Common.excess ((proposal ρ h j).draw C e c).run (drawBy C e c h j).run ≤
      2⁻¹ ^ 250 + (2⁻¹ ^ 240 + (20 * 2⁻¹ ^ 229 + 2⁻¹ ^ 480)) := by
  have N : ρ.N ≤ 20 := (by decide +kernel : ∀ ρ ∈ rows, ρ.N ≤ 20) _ o.row
  simp only [Proposal.draw, drawBy, run_bind]
  refine andThen_near ((excess_map ..).trans (point ρ o.row h j)) fun y => andThen_near (scores ρ o.row h (o.most.trans (Prem.rowFacts o.row).m) j) fun n =>
    andThen_near ((every_near ..).trans ((sum_le_card_nsmul _ _ (2⁻¹ ^ 229) fun l _ => ?_).trans ?_)) fun ω => ?_
  · rw [side_eq, lift_eq]
    split_ifs with m
    · obtain ⟨x, hx, s⟩ := fit l m
      rw [Option.mem_def.1 hx]
      refine turned ρ c _ _ x ⟨o.row, o.fit, ?_, ?_, s⟩
      · unfold side; split_ifs <;> simp
      · unfold lift; split_ifs <;> simp
    · exact (excess_map ..).trans (le_trans twist (pow_le_pow_right_of_le_one' (by simp) (by norm_num)))
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_left (by exact_mod_cast N) _
  · rw [side_eq, lift_eq]
    generalize (side j * (Heavy.point y + n - (proposal ρ h j).edge ρ) + if side j = 1 then most C e ω c else -least C e ω c) = g
    split_ifs
    · refine keep_near ?_ _
      simpa only [Int.cast_mul, Int.cast_natCast, mul_assoc (lift ρ j : ℝ)] using units_near (lift ρ j * g)
    · exact (excess_self _).le.trans zero_le

theorem roundNear (point : PointNear) (part : PartNear) (scores : ScoresNear) (turned : TurnedNear) (twist : TwistNear) : RoundNear := by
  intro ρ C e c h o
  unfold roundBy oneRound
  split_ifs with fit
  · refine (excess_bind_le_add _ _ fun j _ => draw_near point scores turned twist o fit j).trans ((add_le_add_left (part ρ C e c h o fit) _).trans ?_)
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  · simp only [draw_none fit]
    exact (congrArg (Common.excess · _) (PMF.bind_const ..)).le.trans ((excess_self _).le.trans zero_le)

end Glaze.Game.Line
