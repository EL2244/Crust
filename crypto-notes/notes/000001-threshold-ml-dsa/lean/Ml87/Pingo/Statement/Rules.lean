import Ml87.Pingo.Statement.Steer
/-! # The rules of steering for cells of `b` bits

These are Glaze's rules (`Ml87/Glaze/JointTest/Statement/Steer`) with `T'` for `T`, started from `w x + T' w/2`. They read the matrix, `t₀` and the second deviation of the row, and take 4,096 sums over the
coefficients. Beyond the start and its phase, the lines are those of Glaze's rules, written for cells of `b` bits. -/
noncomputable section
namespace Ml87.Pingo
open Common Common.KeyOnly Finset Classical
open _root_.JointTest (phase coarse column largest)

/-- The score of an offset: how near the coefficients lie to the edges of the intervals of HighBits. -/
def offsetScore (b T' dev : ℕ) (A : Mat) (x : Pad b) (o : ZMod 512 × Fin 8) : ℕ :=
  let r := (dev ^ 2 + 60 * 2 ^ 26 / 12).sqrt * 24 / 10 * 2 ^ 16 / q / 16
  ∑ i, let u := (coarse (phase (summed b T' x) i + rot o.2.val (phase (column A 1)) i + 2048) + coarse (rot o.1 (phase (column A 0)) i)).val
    (r - min u (256 - u)) ^ 2
/-- The first offset of least score, in the order of `d` and then `e`. -/
def bestOffset (b T' dev : ℕ) (A : Mat) (x : Pad b) : ZMod 512 × Fin 8 :=
  (((List.finRange 8).flatMap fun d => (List.range 512).map fun e => ((e : ZMod 512), d)).argmin (offsetScore b T' dev A x)).getD 0
/-- The rules for `T'` signers, where `dev` is the total deviation of the second part of the nonce with the rounding of the cells. The cost counts the hints to expect. -/
def Rules.spec (b T' dev : ℕ) : Rules b :=
  let R : Rules b := ⟨T', fun k => bestOffset b T' dev k.1.2, fun _ _ => largest 0, fun _ _ _ _ => 0⟩
  let R : Rules b := { R with near := fun k x => largest (lowBits (R.point k x)) }
  { R with cost := fun k x j c => ∑ i,
      let g := 261888 - |lowBits (R.point k x) i - 523776 * R.move k x j i + scale c (low k.2) i|
      let r : ℤ := dev * 24 / 10
      if 0 ≤ g then max (r - |g|) 0 ^ 2 else 2 * r ^ 2 - max (r - |g|) 0 ^ 2 }

/-- **The start has the phase `2^(15 - b) (2 x + T')`.** -/
def StartPhase : Prop := ∀ b, 9 ≤ b → b ≤ 11 → ∀ T' ≤ 17, ∀ (x : Pad b) i, phase (summed b T' x) i = (2 ^ (15 - b) * (2 * (x i).val + T') : ℕ)

end Ml87.Pingo
