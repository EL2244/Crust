import Graupel.Proof.NoiseAll
import Graupel.Proof.NoiseHeadMain
import Graupel.Proof.NoiseHotMain
import Graupel.Proof.NoiseJoinTop
import Graupel.Proof.NoiseLiftMain
import Graupel.Proof.NoiseSeedMain
import Graupel.Proof.NoiseSlotFirst
import Graupel.Proof.NoiseSlotMain
import Graupel.Proof.NoiseSlotRaise
import Graupel.Proof.NoiseTailMain
import Graupel.Proof.PassesRun
import Graupel.Proof.RealWitHost
import Graupel.Proof.Top.NumRanged
import Graupel.Proof.TwoRealWitSpec
import Graupel.Witness.CorrectSpec
open Graupel.Proof Graupel.Rejection
/-! # Graupel: the witnesses and the control on the evaluator -/
noncomputable section
namespace Graupel.Evaluator
open Classical Finset Common
open Graupel.Proof.Two.Actual (Host Promises)
open Graupel (junk)
open Graupel.Proof.Noise Graupel.Proof.Noise.Slots
set_option maxRecDepth 100000

theorem right_of {E : Evaluator} {κ : Keys} (alike : E.Alike) (h : Promises E.host κ.below) : E.Right κ := by
  refine ⟨h.cert, fun α k c i hp hc => ?_, fun _ _ _ _ _ _ _ _ => alike.product ..⟩
  have := h.const α k c hp hc
  rw [← q6] at this
  rw [alike.value, alike.reject]
  exact this
instance : Fact First := ⟨first autos_held⟩
/-- The circuit computes the nonces and the rejection test in the clear. -/
theorem computes : Computed := computed ⟨inputs_held, looked_held, Lift.lifted_holds, Lift.paired_holds, raised, hot,
  Lift.wired_holds, Lift.mixed_holds, spelt, headed, finished spelt⟩
/-- On a fine key, a run of the circuit keeps the promises. -/
theorem promises {E : Evaluator} (runs : E.RunsCircuit) {κ : Keys} (fine : Fine κ.below) : Promises E.host κ.below := by
  obtain ⟨value, agree, C, bounds, fits, follows⟩ := runs
  have same : Up.Held.added κ.below.table 0 = κ.below.table := by simp [Up.Held.added]
  have kept := promised Join.kept _ _ _ ({ E with ctValue := value } : Evaluator).host bounds _ _ κ.below 0 follows (computes C fits _ _ _) fine rfl
  rw [same] at kept
  refine ⟨kept.cert, fun α k c hp hc => ?_⟩
  have := kept.const α k c hp hc
  dsimp only [host] at this ⊢
  rwa [agree _ _ _ _ hc] at this
theorem fine_rare : keyGenDist.toOuterMeasure {κ | ¬ Fine κ.below} ≤ .ofReal (2 ^ (-130.91 : ℝ)) := by
  refine le_trans ?_ (Tail.rare _ lowBand bandDamping)
  rw [← keyGenLaw_below, chance, PMF.toOuterMeasure_map_apply]
  exact le_rfl
theorem circuit : Circuit := fun _ runs alike =>
  le_trans (MeasureTheory.measure_mono fun _ bad fine => bad (right_of alike (promises runs fine))) fine_rare

/-- The evaluator that answers with A and passes a block if its bounds pass the test. The sampler reads exactly. -/
def answering (A : Table × Streams → Answers) (bounds : Table × Streams → Fin 7 → Bits) : Evaluator where
  Block := Table × Streams
  eval T α := (T, α)
  passes b := ∀ k, (bounds b k).Pass
  ctNonce b := (A b).x
  ctValue _ b := (A b).l
  ctReject _ b := (A b).b
  scaled k m x := (x.val * (m * 2 ^ k) / Q : ℕ)
  scaled_near k m x := ⟨0, by simpa only [q6, Int.cast_zero, add_zero] using Actual.Wit.cut_near k m x⟩
/-- Bounds that fail the test. -/
def failing (_ : Fin 7) : Bits := ⟨2 ^ 63, 0, 0, 0⟩
theorem fails : ¬ ∀ k, (failing k).Pass := fun h => absurd (h 0).1 (by decide)
/-- Constants with the right values, whose factor for the streams 0 is 0 and whose plaintexts are short. -/
theorem brief : Passes.Chosen := by
  obtain ⟨C, fits⟩ : Slots.Chosen := Slots.chosen
  obtain ⟨⟨⟨φ, hφ⟩, -, apart, -⟩, -⟩ := first autos_held
  choose y hy using fun f => Passes.shortened 4 (C.equal f)
  have none (z : RingSk) : slots (Rows.tp ^ 4 * z) = 0 := by
    obtain ⟨w, hw⟩ := (apart 4 le_rfl _).2 (dvd_mul_right (Rows.tp ^ 4) z)
    rw [hw, show (769 : Values) ^ 4 = 0 from funext fun _ => (by decide +kernel : (769 : PairRing) ^ 4 = 0), zero_mul]
  refine ⟨{ C with equal := fun f => C.equal f - Rows.tp ^ 4 * y f
                   stream := fun h => if h = 0 then 0 else C.stream h },
    ⟨fits.scalar, fits.plain, fun f s => ?_, fun h s => ?_⟩, by simp only [if_true], hy⟩
  · dsimp only
    rw [← hφ, map_sub, hφ, hφ, none, sub_zero, fits.equal]
  · dsimp only
    split_ifs with zero
    · rw [zero, ← hφ, map_zero]; rfl
    · exact fits.stream h s
theorem met : Met := by
  obtain ⟨C, fits, short⟩ := brief
  let Run (y : Table × Streams) A bits := ∃ G ws sw, Lifts y.1.below G ∧ Made (program C y.2) outputs A G ws sw bits
  have all (y : Table × Streams) : ∃ A bits, ((∀ k, (bits k).Pass) → Run y A bits) ∧
      ((∃ A bits, Run y A bits ∧ ∀ k, (bits k).Pass) → ∀ k, (bits k).Pass) := by
    by_cases h : ∃ A bits, Run y A bits ∧ ∀ k, (bits k).Pass
    · exact let ⟨A, bits, run, p⟩ := h; ⟨A, bits, fun _ => run, fun _ => p⟩
    · exact ⟨⟨0, 0, 0⟩, failing, fun p => (fails p).elim, fun p => (h p).elim⟩
  choose A bounds made best using all
  have runs : (answering A bounds).RunsCircuit :=
    ⟨_, fun _ _ _ _ _ => rfl, C, bounds, fits, fun _ => .rfl, fun T α p => made (.above T, α) p⟩
  refine ⟨_, runs, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun T => ⟨0, best (T, 0) ?_⟩, circuit _ runs ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩
  obtain ⟨G, sw, lifts, derives, rounds⟩ := Wit.lifts _ lowBand bandDamping T.below
  obtain ⟨A, ws, made⟩ := Passes.run C G sw short derives rounds
  exact ⟨A, _, ⟨G, ws, sw, lifts, made⟩, fun _ => Passes.passing.1⟩
theorem idle : Idle := ⟨⟨answering (fun _ => ⟨0, 0, 0⟩) fun _ => failing, fun _ => fails⟩, fun _ none =>
  Actual.Wit.never fun _ h => h ⟨fun _ _ p => (none _ p).elim, fun _ _ _ _ p => (none _ p).elim,
    fun _ _ _ _ _ _ p => (none _ p).elim⟩⟩

/-- The phase 0 does not hold 1 / P. -/
theorem zero_misses : ¬ HoldsConstant 0 (1 / P) (24 * 2 ^ (-123 : ℝ)) (2 ^ (-123.9 : ℝ)) := fun ⟨v, J, N, sum, near1, size⟩ => by
  rw [finsum_eq_sum_of_fintype, ← Two.Rows.wide_sq] at size
  have pos : 0 < realQ := by norm_num [realQ]
  have size := le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by positivity) pos.le) size
  have near2 := Two.Actual.within_first (Two.Actual.within_red (u := N) (b := 2 ^ (-123.9 : ℝ) / 16)
    (by linarith [Two.Rows.le_wide N]))
  obtain ⟨e1, b1, a1⟩ := Actual.Wit.Within.«at» near1 (by positivity) 0
  obtain ⟨e2, b2, a2⟩ := Actual.Wit.Within.«at» near2 (by positivity) 0
  have scalar (y : ZQ) : coefficients (algebraMap ZQ RQ y) 0 = y := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply, Actual.coef_one, smul_eq_mul, mul_one]
  have none : coefficients (junk J) 0 = 0 := (Two.Actual.junk_met (H := Two.Actual.Wit.idle lowBand
    bandDamping) (t := 0) (n := 0) (bad := ∅) J).1
  have same : ((0 : ℕ) : ZQ) = v + coefficients (ringElement N) 0 := by
    have := congrArg (coefficients · 0) sum
    simpa only [map_zero, Pi.zero_apply, map_add, Pi.add_apply, scalar, none, add_zero, Nat.cast_zero] using this
  obtain ⟨z, hz⟩ := (same ▸ Up.aims_nat 0).differ (a1.add a2)
  have tiny (x : ℝ) (h : x ≤ -20) : (2 : ℝ) ^ x ≤ 1 / 2 ^ 20 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (h.trans_eq (show _ = -((20 : ℕ) : ℝ) by norm_num))).trans_eq (by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div])
  obtain ⟨l1, u1⟩ := abs_le.1 (b1.trans (mul_le_mul_of_nonneg_left (tiny _ (by norm_num)) (by norm_num)))
  obtain ⟨l2, u2⟩ := abs_le.1 (b2.trans (div_le_div_of_nonneg_right (tiny _ (by norm_num)) (by norm_num)))
  have range : (-1 : ℝ) < z ∧ (z : ℝ) < 0 := by
    norm_num [P] at hz; constructor <;> linarith
  have : -1 < z := by exact_mod_cast range.1
  have : z < 0 := by exact_mod_cast range.2
  omega
/-- Each mask leaves some range of v rejected. -/
theorem rejects (l : ℕ) : ∃ j, window l j = false := by
  refine ⟨if h : l / 128 < 32 then ⟨l / 128, h⟩ else 0, ?_⟩
  split_ifs with h <;> simp only [window, decide_eq_false_iff_not, Fin.val_zero] <;> omega
theorem missed : Missed := fun E passes => by
  have wrong (κ : Keys) (right : E.neverRejects.Right κ) : False := by
    obtain ⟨α, p⟩ := passes κ.table
    obtain ⟨j, shut⟩ := rejects (maskBits (generate (seedOf κ.sk) α) 0)
    have held := (right.test α 0 _ 0 p Sign.cok_chal).2 j
    refine zero_misses ?_
    have zero : phase κ.ok 0 = 0 := by simp [phase]
    have bit : (rejectionTest (generate (seedOf κ.sk) α) 0 Sign.Ball.chal κ.s κ.Γ).2 j = false := shut
    simpa only [neverRejects, zero, bit, Bool.false_eq_true, if_false] using held
  exact ⟨wrong, fun _ less => Actual.Wit.always wrong less⟩
theorem witnesses : Witnesses := ⟨circuit, met, idle, missed⟩
end Graupel.Evaluator
