import Ml87.Fips204.Proof.Model
import Ml87.Fips204.Proof.SamplersBall
import Fips204.Proof.SamplersRates
import Common.Hops.Statement.Boxes
-- A copy of `Fips204.Counters.Ball` at the constants of ML-DSA-87, cut to what `Ml87.Fips204.ReadsOn` uses.
/-! # SampleInBall at other bounds than 256 bytes

The games read SampleInBall on the 256 bytes of one answer of the hash and go on with a lighter challenge if these run out.
The standard sets no bound on what it reads, and its Appendix C allows a bound of 221 bytes or more. An answer is *short* at m
if its first m bytes do not suffice. This file shows that a signer or a verifier with any bound, or with none, gets the games'
challenge unless the answer is short at its bound or at 256, and gives the chance of a short answer. -/
noncomputable section
namespace Fips204.LongBall
open Common
open scoped ENNReal

/-- The answers on whose first m bytes SampleInBall does not end. -/
def shortAt (m : ℕ) : Set Out := {o | sampleInBall ml87 ⟨fun _ => stream o, fun _ => stream o⟩ ⟨m, 0, 0, 0⟩ [] = none}
/-- The answers on whose 256 bytes SampleInBall does not end. -/
def short : Set Out := shortAt 256

/-- At each bound the standard's SampleInBall gives the games' challenge, unless the answer is short at this bound or at 256. -/
def SameChallenge : Prop := ∀ X b ct, X.out ct ∉ shortAt (min b.ball 256) →
  ∃ c ∈ sampleInBall ml87 X b ct, Common.sampleInBall (X.out ct) = c.get

/-- A uniform answer is short with chance at most 2^-331. -/
def Seldom : Prop := (unif Out).toOuterMeasure short ≤ 1 / 2 ^ 331

/-- The gain is linear in classical calls alone. For q calls in superposition in d layers it holds 4 d q times the rate, and it is
under 2^-72 while each count is at most 2^128. -/
def Gain : Prop := (∀ (q n : ℕ) (ε : ℝ), (Gains.counted q).search 1 n ε = (q + n) * ε) ∧
  (∀ (q d h n : ℕ) (ε : ℝ), (Gains.quantum q d h).search 1 n ε = (√((n + h) * ε) + 2 * √(d * q * ε)) ^ 2) ∧
  ∀ q ≤ 2 ^ 128, ∀ d ≤ 2 ^ 128, ∀ h ≤ 2 ^ 128, ∀ n ≤ 2 ^ 128, (Gains.quantum q d h).search 1 n (1 / 2 ^ 331) ≤ 1 / 2 ^ 72

theorem ball_at (X : Xof) (b : Bound) (ct : Bytes) {m : ℕ} (hm : m ≤ 256) :
    sampleInBall ml87 X { b with ball := m } ct =
      sampleInBall ml87 ⟨fun _ => stream (X.out ct), fun _ => stream (X.out ct)⟩ ⟨m, 0, 0, 0⟩ [] := by
  have h (n : ℕ) (hn : n ≤ 256) : X.h ct n = Xof.h ⟨fun _ => stream (X.out ct), fun _ => stream (X.out ct)⟩ [] n := by
    unfold Xof.h
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [stream, Xof.out, dif_pos (i.2.trans_le hn)]
  unfold sampleInBall
  rw [h 8 (by norm_num), h m hm]

theorem sameChallenge : SameChallenge := by
  intro X b ct h
  have hm : min b.ball 256 ≤ 256 := min_le_right _ _
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (show sampleInBall ml87 X { b with ball := min b.ball 256 } ct ≠ none by
    rw [ball_at X b ct hm]; exact h)
  exact ⟨c, sampleInBall_keeps (p := ml87) (X := X) ct { b with ball := min b.ball 256 } b
    ⟨min_le_left _ _, le_rfl, le_rfl, le_rfl⟩ c hc, Fips204.ball_out (b := { b with ball := min b.ball 256 }) hm hc⟩

theorem ball_out (X : Xof) (b : Bound) (ct : Bytes) :
    sampleInBall ml87 X { b with ball := 256 } ct =
      sampleInBall ml87 ⟨fun _ => stream (X.out ct), fun _ => stream (X.out ct)⟩ ⟨256, 0, 0, 0⟩ [] := ball_at X b ct le_rfl

theorem shortAt_mass {m : ℕ} (h8 : 8 ≤ m) (hm : m ≤ 256) :
    (unif Out).toOuterMeasure (shortAt m) = missRate 256 (255 - ·) (m - 8) (256 - 60) 60 := by
  refine Eq.trans ?_ (Count.ballExact ml87 (.inr (.inr rfl)) ⟨m, 0, 0, 0⟩ 256 [] h8 hm).1
  rw [← PMF.toOuterMeasure_apply_singleton]
  unfold ballOn onBytes
  rw [show ∀ (f : Out → Option (Fin 256 → ℤ)) (p : PMF Out), f <$> p = p.map f from fun _ _ => rfl,
    PMF.toOuterMeasure_map_apply]
  congr 1
  ext o
  simp [shortAt]

theorem short_mass : Seldom :=
  (shortAt_mass (by norm_num) le_rfl).trans_le (Count.rare.2.1 256 le_rfl).2.2

set_option exponentiation.threshold 500 in
theorem gain : Gain := by
  refine ⟨fun q n ε => by simp [Gains.counted], fun q d h n ε => by simp [Gains.quantum], fun q hq d hd h hh n hn => ?_⟩
  have q' : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq
  have d' : (d : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hd
  have h' : (h : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hh
  have n' : (n : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hn
  have a : √(((n : ℝ) + h) * (1 / 2 ^ 331)) ≤ 1 / 2 ^ 101 := Real.sqrt_le_iff.2 ⟨by positivity, by
    calc ((n : ℝ) + h) * (1 / 2 ^ 331) ≤ (2 ^ 128 + 2 ^ 128) * (1 / 2 ^ 331) := by gcongr
      _ ≤ _ := by norm_num⟩
  have b : √((d : ℝ) * q * (1 / 2 ^ 331)) ≤ 3 / 2 ^ 39 := Real.sqrt_le_iff.2 ⟨by positivity, by
    calc (d : ℝ) * q * (1 / 2 ^ 331) ≤ 2 ^ 128 * 2 ^ 128 * (1 / 2 ^ 331) := by gcongr
      _ ≤ _ := by norm_num⟩
  calc (Gains.quantum q d h).search 1 n (1 / 2 ^ 331)
      = (√(((n : ℝ) + h) * (1 / 2 ^ 331)) + 2 * √((d : ℝ) * q * (1 / 2 ^ 331))) ^ 2 := by simp [Gains.quantum]
    _ ≤ (1 / 2 ^ 101 + 2 * (3 / 2 ^ 39)) ^ 2 := by gcongr
    _ ≤ _ := by norm_num

end Fips204.LongBall
