import Ml87.Glaze.SetCounts.Statement.Embed
import Ml87.Glaze.Common.Smoothing.Statement
import Ml87.Glaze.Common.Tools.Ring
-- A copy of `Glaze.SetCounts.Statement.Joined` at the constants of ML-DSA-87.
/-! # Glaze with a count for each signer set: the key hides beside all releases

Lemmas 4 and 5 of proofs/glaze-set-counts.md, joined on ML-DSA-87. A player gets the matrix, all known values of a dealt key and `t*`, and plays the first half of
`Statement/Slots` on `s*`. By `Statement/Key` it can form the known parts of all rests from these values. Its chance is bounded by MLWE with continuous errors and by its chance under slots beside a uniform vector.

**This is no bound on forgery.** The player stands for the rest of Game 8 of proofs/glaze.md, the rules of Lemma 3 of proofs/glaze-set-counts.md are given, and
Games 1 to 7 of proofs/glaze.md, the step
into the first half, the key check and the end at SelfTargetMSIS are outside.
The limits of `Statement/Slots` and `Statement/Embed` hold: a dealt key, exact draws, loops that run to their end, and a reduction that is a formula. The player picks the test of each loop, and `Capped`
keeps it over the floor `p₀`, which is free and no term of the bound. Under a good matrix a loop takes at most `e_s/p₀` rounds in the mean. Under a bad one no bound is stated, and a cap on rounds is not priced.
The hosts read the reals that the player names exactly, and they run its draw and its test in each round. None of this work is counted, and starts and drops have no cap. The matrix is uniform, with no seed, and the chance `2⁻²⁹⁰` of a bad matrix is no term of the bound. -/
set_option maxRecDepth 2000
noncomputable section
namespace SetCounts
open Common Finset Classical Real
open JointTest (parts)
open scoped ENNReal
variable {r : ℕ} [Fact r.Prime] {κ : Key 15} {Y : Type}

/-- A call that arms an attempt, one that arms with a test under the floor, and one that starts a block with more than `m` honest signers. -/
def Call.arms {n W} [AddCommGroup W] {F : Frame n W} : Call F Y → Bool | .arm .. => true | _ => false
def Call.under {n W} [AddCommGroup W] [Fintype W] {F : Frame n W} : Call F Y → Bool | .arm _ x => x.plain.toOuterMeasure {r | x.stop r.1 r.2} < F.chance | _ => false
def Call.over {n W} [AddCommGroup W] {F : Frame n W} (m : ℕ) : Call F Y → Bool | .start _ t _ => m < t | _ => false
/-- `σ²` on the two parts, `n_P`, `n_o`, `U` and the floor `p₀` on the chance that a round stops. -/
structure Caps where (least : ℝ × ℝ) (pools lanes : ℕ) (bound : ℝ) (chance : ℝ≥0∞)
/-- A good matrix: even cosets from the widths `√32 · 941` and 941 on, with the error `2⁻¹¹⁰`. All but `2⁻²⁹⁰` of the matrices are good (`JointTest.goodMatrices`). -/
def Good (A : Mat) : Prop := Smoothing.Even (1 / 2 ^ 110) (√32 * 941) 941 A
variable (U : Finset κ.Party) (c : Caps)
/-- The frame of `Statement/Slots` at the key, with `H*` outside `U`, `P = 682` and `η = 0.9`. -/
abbrev frame (A : Mat) : Frame 15 (Vec 8 Fq) where
  image := .mk' (imageOf A) fun x y => image_add A (parts x) (parts y)
  floor i := if i.val < 7 * 256 then 32 * 941 ^ 2 else 941 ^ 2
  ε := 1 / 2 ^ 110
  least k := if k.val < 7 then c.least.1 else c.least.2
  T := κ.T
  N := κ.N
  H := Uᶜ
  p t := κ.share t
  pools := c.pools
  lanes := c.lanes
  bound := c.bound
  peak := 682
  η := 0.9
  chance := c.chance
/-- `Π₀`, which reads no matrix. -/
def first : Vec 15 ℝ := (frame U c 0).first
/-- A player gets the known values, the matrix and a vector. -/
abbrev Caller (r : ℕ) (Y : Type) := Deal κ r → (A : Mat) → Vec 8 Fq → Player (frame U c A) Y Prop
variable {U c} (D : Caller U c r Y)
/-- It arms at most `Q` attempts, starts no block with more than `m` honest signers, and names no test under the floor. -/
def Capped (Q : ℕ) : Prop := ∀ o A t, (D o A t).Calls Call.arms Q ∧ (D o A t).Calls (Call.over κ.m) 0 ∧ (D o A t).Calls Call.under 0
/-- The chance that the matrix is good and the player wins in the first half. -/
def inFirstHalf : ℝ := (mean (Common.unif Mat) fun A => mean (deal κ r) fun d => if Good A then
  mean (lawWith (firstHalf (d.hidden U)) (D (known U d) A (imageOf A (d.hidden U))) .empty) fun x => if x.1 then 1 else 0 else 0).toReal
/-- The game of Lemma 5 (`Embeds` of `Statement/Embed`): the player under slots, which read the vector `t` and the copy. It runs on each matrix and tests none. -/
def underSlots : Game κ r := fun o A t V => fromCopy (scale · t) (fun a _ => if a then 1 else 0) (D o A t) V

/-! ## The claims -/
/-- **A good matrix meets the premise of Lemma 4.** -/
def Smooths : Prop := ∀ (κ : Key 15) (U : Finset κ.Party) (c : Caps) (A : Mat), Good A → (frame U c A).Even
/-- **Lemmas 4 and 5.** Under (2′), the chance in the first half is at most `e_s^((m + 2) Q) (1 + 2⁻¹⁴) e^Λ (Adv_cont + Pr')`. -/
def Joined : Prop := ∀ (κ : Key 15) (r : ℕ) [Fact r.Prime] (U : Finset κ.Party) (c : Caps) (Y : Type) [Countable Y] (D : Caller U c r Y) (Q : ℕ),
  κ.InRange → κ.N < r → #U = κ.T - 1 → κ.first = 7 → 0 < c.least.1 → 0 < c.least.2 → 0 ≤ c.bound → 0 < c.chance → Budget U (first U c) → Capped D Q →
  inFirstHalf D ≤ (frame U c 0).smooth ^ ((κ.m + 2) * Q) * ((1 + 2⁻¹ ^ 14) * exp (loss κ) *
    (advantage U (first U c) (underSlots D) + onUniform U (first U c) (underSlots D)))
/-- **The factor** at `m ≤ 9`, `2⁷²` attempts and up to 297 inner copies is under `1 + 2^-13.9`. -/
def Factor : Prop := ∀ (κ : Key 15) (U : Finset κ.Party) (c : Caps), κ.m ≤ 9 → κ.inner ≤ 297 →
  (frame U c 0).smooth ^ ((κ.m + 2) * 2 ^ 72) * ((1 + 2⁻¹ ^ 14) * exp (loss κ)) ≤ 1 + 2 ^ (-13.9 : ℝ)

end SetCounts
