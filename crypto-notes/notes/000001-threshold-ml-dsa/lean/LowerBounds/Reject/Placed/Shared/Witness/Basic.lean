import LowerBounds.Reject.Placed.Shared.Main
import LowerBounds.Reject.Placed.Witness.Basic
/-! # The premises can be met, and the shares sum to the key -/
noncomputable section
namespace LowerBounds.Reject.Placed.Shared
open MeasureTheory Real Finset Common LowerBounds.Reject.Discrete
open scoped ENNReal

/-- The three signers split each shared piece whole, so their shares sum to the sum of all ten pieces. -/
theorem parts_sum (k : Fin 7) : ∑ j, part j k = 1 := by
  fin_cases k <;> simp [part, Fin.sum_univ_succ] <;> norm_num

/-- Three signers at a row, with the challenge `sample`, shared pieces drawn from `keys` and the test `acc`. -/
def row (V : ℝ) (keys : Fin 11 → PMF ℤ) (acc : Unit × Pieces → (Fin 3 → State 11 256) → ℝ) :
    Model 3 11 256 (Unit × Pieces) where
  data := (piecesDist keys).toPMF.map fun p => ((), p)
  chal _ a b := if b ≤ a then sample (a - b) else -sample (a - b)
  width r := if r.val < 5 then √(32 * V * (3 : ℕ)) else √(V * (3 : ℕ))
  piece _ r := if r.val < 5 then √(32 * V) else √V
  key _ := keys
  acc := acc

/-- At every row some model meets all premises of `InClass`. -/
theorem premises_met (V m : ℝ) (keys : Fin 11 → PMF ℤ) :
    ∃ M : Model 3 11 256 (Unit × Pieces), Row V keys M ∧ Filtered M ∧ Dealt keys M ∧ SharedTest V m M := by
  let M₀ := row V keys fun _ _ => 0
  refine ⟨row V keys fun d x => ∏ j, min 1 (1 / m *
      (weight (M₀.piece j) (fun i => (x j).2 i + ∑ b, M₀.chal d i.2 b * share j d.2 (x j).1 (i.1, b)) /
        weight (M₀.piece j) fun i => (x j).2 i)),
    ⟨rfl, fun _ => rfl, fun _ => ⟨sample, sample_challenge, fun a b => ?_⟩⟩, fun _ => ?_,
    ⟨⟨PMF.pure (), fun c p => ?_⟩, fun _ _ _ => rfl⟩, fun _ => rfl, fun _ _ => rfl⟩
  · simp only [row, Gauss.negacyclic]; split_ifs <;> simp
  · exact sample_passes.le.trans (by norm_num)
  · simp only [row]
    rw [PMF.map_apply, tsum_eq_single p, if_pos rfl, Measure.toPMF_apply, PMF.pure_apply_self, one_mul]
    exact fun q hq => if_neg fun e => hq (congrArg Prod.snd e).symm

/-- So at 3 of 5 with stock pieces there is a test with a key-free proof whose pass rate lies between 1/11.7 and 1/2.19. -/
theorem stock_between : ∃ M : Model 3 11 256 (Unit × Pieces), M.KeyFree (1 / 2 ^ 64) ∧
    ENNReal.ofReal (1 / 11.7) ≤ M.passHonest ∧ M.passHonest ≤ ENNReal.ofReal (1 / 2.19) := by
  obtain ⟨M, h1, h2, h3, h4⟩ := premises_met 170700000 2.2670 stock
  obtain ⟨t1, t2, t3, t4⟩ := testInClass.1 Unit M h1 h2 h3 h4
  exact ⟨M, t3, t4, noTestBelow.1 _ M h1 t1 t2 t3⟩

end LowerBounds.Reject.Placed.Shared
