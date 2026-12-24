import Pingo.Robust.Proof.Design.Ramp
import Pingo.Witness.Proper
import JointTest.Witness.Nonce

/-! # The premises of the claims in numbers hold together -/
noncomputable section
namespace Pingo.Robust.Witness.Premises
open Classical Finset Common Common.Threshold Common.Threshold.Witness Coin JointTest Robust.Proof.Design

/-- The counts at the caps. -/
def full : Test.Counts := ⟨2 ^ 72, 2 ^ 64, 2 ^ 18⟩
/-- A signature with all hints set, which the verifier refuses. -/
def crowded : Sig := ⟨[], 0, fun _ => true⟩
/-- A player that starts an attempt, audits one signer, and returns a signature with too many hints. -/
def visitor {T : Test} (A : T.Team) (i : T.Member) (w : T.Twist) : Player T := fun _ =>
  .ask (.inr (.inr (0, .inl (.start A)))) fun _ => .ask (.inr (.inr (0, .inr (i, w)))) fun _ => .ret ([], crowded)

theorem visitor_calls {T : Test} (A : T.Team) (i : T.Member) (w : T.Twist) : (visitor A i w).Calls (2 ^ 180) (2 ^ 80) := fun _ =>
  ⟨⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩, ⟨by norm_num, fun _ => ⟨by norm_num, fun _ => trivial⟩⟩⟩

theorem visitor_fails {T : Test} (a : Turn T) (N : Test.Counts) (A : T.Team) (i : T.Member) (w : T.Twist) (deal : PMF (T.Open × Pair)) :
    keyOnly deal (forger a N (visitor A i w)) = 0 := by
  rw [keyOnly, ← World.rom_pr]
  refine Pingo.Witness.pr_zero _ (leaves_bind _ _ (leaves_all _ fun u => leaves_bind _ _ (leaves_all _ fun d => leaves_bind _ _
    (leaves_map _ _ (leaves_mono _ (Pingo.Witness.leaves_served (P := (· = ([], crowded))) _ (p := visitor A i w d.1)
      (fun _ _ => rfl) _) fun r e => ?_)))))
  rw [e]
  refine leaves_bind _ _ (leaves_all _ fun _ ⟨_, h⟩ => ?_)
  simp [weight, crowded] at h

/-- **The premises hold together.** Take each of the three rows, each set `C` of at most `f` corrupt parties, the printed rotations, the dealer on a ramp with
the rule of the key check, counts at the caps and the loop at the depth 14. Then the premises of `OnRamp` and `InNumbers` hold for a player that audits an honest signer, with `R ≤ 1.07` and
`y = 2⁻¹⁹²`, so the bound of `InNumbers` lies below `2⁻⁹⁴`. A player that searches among the challenges has `2⁻⁴⁶` at these calls (estimated). Some deal that passes and some matrix are good, and the design meets the premises of the game at the figures of the row. -/
theorem premises_met : Nonempty Scores.KeptWords ∧ ∀ [Nonempty Scores.KeptWords], ∀ ρ ∈ rows, ∀ C : Finset (Fin ρ.N), #C ≤ ρ.f →
    ∃ (h : ρ.T < prime) (some : 0 < ρ.active) (U : Finset (Fin ρ.N)) (R : ℝ), C ⊆ U ∧ #U = ρ.f ∧ Capped ρ full (2 ^ 180) (2 ^ 80) 14 1048640 ∧
    let K := rampOf ρ; let shape := Rate.rampRule ρ; let deal := K.deal ρ shape
    let Γ := design ρ h Scores.printed Pair ((given deal (AllPass ρ)).map Prod.swap)
    let o : Handed Γ := K.handed shape U C; let T := test Γ C o some 14 1048640
    Scores.Rotations Γ.tw (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ)) ∧ (∀ d ∈ deal.support, AllPass ρ d → o.Fits C d.1 d.2) ∧
    (deal.toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 ∧ R ≤ 1.07 ∧
    (2 : ℝ) ^ (-94.8 : ℝ) + 2 ^ (0.302 : ℝ) * R * (1 / 2 ^ 192 + 1 / 2 ^ 152) ≤ 1 / 2 ^ 94 ∧
    (∃ A, ∃ i ∈ T.crew A, ∃ w, (visitor (T := T) A i w).Calls (2 ^ 180) (2 ^ 80) ∧
      keyOnly (deal.map fun d => (o.seen d.1, d.2)) (forger exponents full (visitor A i w)) ≤ 1 / 2 ^ 192) ∧
    (∃ d ∈ (given deal (AllPass ρ)).support, ∃ u, Scores.Good Γ C o d.1 (u, d.2)) ∧
    Meets T (Scores.Good Γ C o) (figures ρ ((Scores.rowZ ρ + 2⁻¹ ^ 118) * Looped.price 14 1048640) 26900 (Scores.rowTail ρ + ρ.f * 2 ^ (-169.9 : ℝ))) := by
  refine ⟨Scores.printedHolds.1, fun ρ hr C hC => ?_⟩
  obtain ⟨row, ramp, -⟩ := rowsHold.2 _ hr
  have size := Coin.Proof.rowSizes.2 ρ row
  have deep : Looped.Deep ρ 14 := by
    obtain ⟨x, hx, rfl⟩ := (show ∀ ρ ∈ rows, ∃ x ∈ Coin.rows.zip Looped.depths, x.1 = ρ by decide) ρ hr
    exact (Game.Looped.depthsHold.2.1 x hx).2 14 (Game.Looped.depthsHold.2.1 x hx).1
  have s1 := size.active; have s2 := size.corrupt
  have keep := (Game.Ramp.rampRows.1 ρ row ramp).2.2.1 (7.2, 1.475) (by norm_num) le_rfl (by norm_num) le_rfl
  obtain ⟨U, hU, -, cU⟩ := exists_subsuperset_card_eq (subset_univ C) hC (by rw [card_univ, Fintype.card_fin]; omega)
  have rate := (Rate.ramp_rate ρ row ramp).1
  set p := (((rampOf ρ).deal ρ (Rate.rampRule ρ)).toOuterMeasure {d | AllPass ρ d}).toReal with hp
  have p0 : 0 < p := ENNReal.toReal_nonneg.lt_of_ne fun e : 0 = p => by rw [← e, zero_mul] at rate; linarith
  have hR : p⁻¹ ≤ 1.07 := le_trans (by rwa [inv_le_iff_one_le_mul₀' p0]) (Numbers.factor_le ρ hr)
  refine ⟨Pingo.Witness.few_signers row, by omega, U, p⁻¹, hU, cU, ⟨le_rfl, le_rfl, rfl, le_rfl, le_rfl, deep, by norm_num⟩, ?_⟩
  intro K shape deal Γ o T
  have fits : ∀ d ∈ deal.support, AllPass ρ d → o.Fits C d.1 d.2 := fun d hd pass => by
    obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
    exact Game.Ramp.fits shape s row keep hU pass
  obtain ⟨lacks, tails⟩ := fromRotations Γ C row hC Scores.printedHolds.2.2
  have mt := met Γ C o (show 0 < ρ.active by omega) _ 26900 _ 14 1048640 row hC
    (by rw [Scores.rowZ, add_assoc]; exact le_add_of_nonneg_right (by positivity)) (by norm_num) (by norm_num)
    (by rw [Scores.rowTail]; positivity) lacks tails Scores.printedHolds.2.2.own deep (by norm_num)
  refine ⟨Scores.printedHolds.2.2, fits, mul_inv_cancel₀ p0.ne', hR, ?_, ?_, ?_, mt⟩
  · have a : (2 : ℝ) ^ (-94.8 : ℝ) ≤ 0.6 / 2 ^ 94 := Bound.Proof.bits_up 94 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have b : (2 : ℝ) ^ (0.302 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_one 2)
    have c := mul_le_mul b hR (inv_pos.2 p0).le zero_le_two
    linarith
  · obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.N))) (n := ρ.active) (by rw [card_univ, Fintype.card_fin]; omega)
    obtain ⟨i, hi⟩ := (mt.crews (⟨A, hA⟩, 0)).1
    exact ⟨_, i, hi, Classical.arbitrary Γ.tw.W, visitor_calls _ _ _,
      (visitor_fails (T := T) exponents full _ i _ _).trans_le (by positivity)⟩
  · have ne : deal.toOuterMeasure {d | AllPass ρ d} ≠ 0 := fun z => p0.ne' (by rw [hp]; exact (congrArg ENNReal.toReal z).trans rfl)
    obtain ⟨d, hd⟩ := (given deal (AllPass ρ)).support_nonempty
    obtain ⟨A, hA⟩ := JointTest.Witness.good_exists
    exact ⟨d, hd, (0, A), fits d (support_given_subset hd) (given_passes ne hd), hA⟩

end Pingo.Robust.Witness.Premises
