import Refine.Graupel.Witness.Joint
import Refine.Graupel.Statement.Rate
import Graupel.Proof.Top.LiveTop
/-! # Laws that the claims on graupel take, for the crate's own calls

The circuit is not translated, so the claims on it read the evaluator that a circuit J defines. -/
noncomputable section
namespace Refine.Graupel.Laws
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
open Graupel.Luck Graupel.Proof.Noise
variable {C Blk Att : Type} (J : assembled.Circuit C Blk Att) (c : Table → C) (σ : Reading) (near : Near)

/-- If the circuit runs the model's program under sound bounds, its evaluator is right on each key inside the bounds of
the noise analysis, and so correct up to 2 ^ (-130.91). -/
theorem correct (runs : (evaluator J c σ near).RunsCircuit) :
    (∀ κ : _root_.Graupel.Keys, Fine κ.below → (evaluator J c σ near).Right κ) ∧ (evaluator J c σ near).Correct (2 ^ (-130.91 : ℝ)) :=
  have alike : (evaluator J c σ near).Alike := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  ⟨fun _ fine => Evaluator.right_of alike (Evaluator.promises runs fine), Evaluator.circuit _ runs alike⟩

/-- Witness: some circuit, written in Lean, returns, runs the program and passes a block on each table. -/
theorem correct_met : ∃ (C Blk Att : Type) (J : assembled.Circuit C Blk Att) (c : Table → C) (σ : Reading),
    Nonempty (Returns J c σ) ∧ (evaluator J c σ near).RunsCircuit ∧ (evaluator J c σ near).Passes := by
  obtain ⟨E, ⟨value, agree, K, bounds, fits, test, made⟩, -, passes, -⟩ := Evaluator.met
  open Witness.Joint in
  refine ⟨_, _, _, circuit E, id, Witness.reading, ⟨returns E⟩, ⟨fun T β => β.elim ((copy E).ctValue T none) (value T), ?_, K,
    fun β => β.elim Evaluator.failing bounds, fits, ?_, fun T α => ?_⟩, fun T => (passes T).imp fun α h => ?_⟩
  · rintro T (_ | β) k γ good
    exacts [rfl, (agree T β k γ good).trans (value_eq E T β k γ good).symm]
  · rintro (_ | β)
    exacts [⟨fun ⟨_, _, e, _⟩ => (nomatch e), fun h => (Evaluator.fails h).elim⟩, (passes_iff E β).trans (test β)]
  · have bit (β) : (copy E).ctReject (.above T) (some β) = E.ctReject (.above T) β :=
      funext fun k => funext (reject_eq E _ β k)
    have := made T α
    dsimp only [Evaluator.host] at this ⊢
    change (copy E).passes ((copy E).eval _ α) → ∃ G ws sw, _ ∧ Made _ _ ⟨(copy E).ctNonce ((copy E).eval _ α),
      ((copy E).eval _ α).elim _ _, (copy E).ctReject _ ((copy E).eval _ α)⟩ G ws sw (((copy E).eval _ α).elim _ _)
    rwa [eval_eq, passes_iff, nonce_eq, bit]
  · change (copy E).passes ((copy E).eval T α)
    rwa [eval_eq, passes_iff]

/-- If the evaluator is correct up to ε, the dealer's keys are exact but for chance ε + 2 ^ (-193). -/
theorem exact (D : Deployment) (C : Finset Party) (ε : ℝ) (few : #C < D.T) (pos : 0 ≤ ε) (right : D.E.Correct ε) :
    chance keyGenDist (¬ D.Exact C ·) ≤ .ofReal (ε + 2 ^ (-193 : ℝ)) := by
  have h := Live.inexact_le D.sizes.2.1 D.sizes.2.2 few pos right
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply] at h
  exact le_trans (MeasureTheory.measure_mono fun κ bad => eq_true bad) h

/-- If tables with the same rows load the same circuit, the test on a block reads the rows and the streams alone. -/
theorem readsRows (rows : ∀ T T', rowsOf T = rowsOf T' → c T = c T') : ReadsRows (evaluator J c σ near) :=
  fun T T' α same passes => by
    have e : (evaluator J c σ near).eval T' α = (evaluator J c σ near).eval T α := by
      simp only [evaluator, rows T T' same]
    rwa [e]

/-- Some standard hash takes the circuit's digest on blocks, and this is the value that the call returns. -/
theorem digest (R : Returns J c σ) :
    (∃ H : HashInput (evaluator J c σ near) → Digest, Hash.StandardHash H ∧ ∀ β, H (.block β) = digestOf J c β) ∧
    ∀ T b, R.Taken b 0 → J.digest (c T) b ⦃ d => dig d = digestOf J c (some b) ⦄ := by
  refine ⟨⟨Witness.hashOf J c σ, Witness.hashOf_standard J c σ, fun _ => rfl⟩, fun T b taken => ?_⟩
  obtain ⟨d, hd⟩ := R.digest b taken
  rw [hd T, spec_ok]
  refine (the_eq ⟨b, d, rfl, hd, rfl⟩ ?_).symm
  rintro _ ⟨_, d', e, hd', rfl⟩
  cases e
  rw [ok_inj (hd T) (hd' T)]

/-- The crate's oracles answer from each standard table that has the crate's matrix where ExpandA meets its cap. -/
theorem standard (O : (z : Oracle) → z.Ans) (std : Hash.Standard σ O)
    (cap : ∀ ρ, Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (List.ofFn ρ) = none →
      ∀ x, Rust.fixed 32 x.val = ρ → Hash.own.hash_matrix x ⦃ m => IsMat m (O (.expandA ρ)) ⦄) :
    Oracles Hash.own σ O := by
  have own := Hash.oracles σ
  have same (z : Oracle) (h : Hash.oracleLabels z ≠ [] ∨ (∃ x, z = .H x) ∨ ∃ id, z = .streams id) : O z = Hash.table σ z := by
    have := std z
    cases z <;> first | exact this | simp [Hash.oracleLabels] at h
  refine ⟨?_, fun ρ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 =>
    cases e : Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (List.ofFn (Rust.fixed 32 ρ.val)) with
    | none => exact cap _ e ρ rfl
    | some A => rw [std (.expandA _) A e, ← Hash.standard σ (.expandA _) A e]; exact own.matrix ρ
  all_goals intros; simp (disch := simp [Hash.oracleLabels]) only [same]
  · exact own.h _
  · apply own.commit_coin <;> assumption
  · apply own.coin_piece <;> assumption
  · apply own.coin <;> assumption
  · apply own.block_id; assumption
  · exact own.streams _
  · apply own.commit_w <;> assumption
  · apply own.view_mask <;> assumption
  · apply own.lock_matrix <;> assumption
  · apply own.mask_z <;> assumption
end Refine.Graupel.Laws
