import Ml87.Glaze.Common.KeyOnly.Statement
-- A copy of `JointTest.Statement.Steer` at the constants of ML-DSA-87.
/-! # Steering: the public choice of the challenge

The signers open the sum `x` of their cells. Everyone computes from it an offset, then 64 candidates for `w₁` by moves at six places,
and the challenge of each candidate. The *pick* is an admissible challenge of least cost. If the four low bits of the first cell
are zero, it is the first admissible one. If no challenge is admissible, the attempt is void.

The claims on forgery hold for all `Rules` that choose the offset, the six places and the cost. The rules of the specification
(`Rules.spec`) are one case. No bound on forgery needs them. They serve the rate at which signatures pass the format: with no steering, the mean count of hints on
Glaze's twelve rows is 81 to 94 (computed for normal noise) against the bound 75. No claim bounds this rate from below, and `Game/Statement/Signing` leaves it as a measured share.
Here all 64 challenges are computed, also where the specification stops at the first admissible one. Cells have 11 bits. -/
noncomputable section
namespace JointTest
open Common Common.KeyOnly Finset Classical

/-- A challenge, by its coefficients. -/
abbrev Chal := Fin 256 → ℤ
/-- The product in `S[X]/(X^256 + 1)`. -/
def polyMul {S : Type} [CommRing S] (a c : Fin 256 → S) : Fin 256 → S :=
  fun k => ∑ e, (if e ≤ k then a (k - e) else -a (k - e)) * c e
/-- The conjugate `c*(X) = c(X⁻¹)`. -/
def conjugate (c : Chal) : Chal := fun k => if k = 0 then c 0 else -c (-k)
/-- The challenge has 60 coefficients `±1`, and the root mean square of `|c(ζ)|² - 60` over the roots is at most 54.9, in integers. SampleInBall of the standard always gives the
weight 60. The model's form gives less if one answer of the hash runs out, and such a challenge is not admissible. This has a chance under `2⁻³³¹` for a uniform answer. -/
def Fit (c : Chal) : Prop :=
  ∑ k, c k ^ 2 = 60 ∧ 10 ^ 4 * (∑ t, polyMul c (conjugate c) t ^ 2 - 60 ^ 2) ≤ 5490 ^ 2 ∧ ∀ k, |c k| ≤ 1

/-- The choices of steering. They read the public key with `t` and the opened sum. -/
structure Rules where
  /-- The number of signers whose cells are summed. A design names its rules for each size of signer set. -/
  signers : ℕ
  /-- The offset `(X^e, X^b, 0, …, 0)`, for `e` below 512 and `b` below 8. -/
  offset : Public → Pad 11 → ZMod 512 × Fin 8
  /-- The six places that may move. -/
  near : Public → Pad 11 → Fin 6 ↪ Fin (8 * 256)
  /-- The cost of a choice with its challenge. -/
  cost : Public → Pad 11 → Fin 64 → Chal → ℤ

/-- The offset as seven polynomials. -/
def offsetVec (o : ZMod 512 × Fin 8) : Vec 7 ℤ := fun i =>
  if i.divNat = 0 then (if o.1.val = i.modNat then 1 else if o.1.val = i.modNat + 256 then -1 else 0)
  else if i.divNat = 1 ∧ i.modNat.val = o.2 then 1 else 0
/-- `W = 4092 x + 2046 T`, the summed image that the cells of `T` signers give. -/
def summed (T : ℕ) (x : Pad 11) : Vec 8 Fq := fun i => 4092 * (x i).val + 2046 * T
/-- The first 64 bytes of an answer of the hash. -/
def seedOf (o : Out) : Dig := fun i => o (i.castLE (by norm_num))
/-- The challenges of 64 answers, where `ball` calls the hash at a commitment hash. -/
def challenges {M : Type → Type 1} [Monad M] (ball : Dig → M Out) (y : Fin 64 → Out) : M (Fin 64 → Chal) :=
  each 64 fun j => sampleInBall <$> ball (seedOf (y j))

namespace Rules
variable (R : Rules) (k : Public) (x : Pad 11)
/-- `W + A U`. -/
def point : Vec 8 Fq := summed R.signers x + k.1.2.app (modq (offsetVec (R.offset k x)))
/-- The move `m` of a choice at a place: toward the nearer edge where a set bit names the place, and zero elsewhere. -/
def move (j : Fin 64) (i : Fin (8 * 256)) : ℤ :=
  if ∃ n, R.near k x n = i ∧ j.val.testBit n then (if 0 ≤ lowBits (R.point k x) i then 1 else -1) else 0
/-- The candidate `w₁` of a choice. -/
def high (j : Fin 64) : High := fun i => highBits (R.point k x) i + R.move k x j i
/-- The choice that is picked, given the 64 challenges. -/
def pick (c : Fin 64 → Chal) : Option (Fin 64) :=
  let l := (List.finRange 64).filter fun j => decide (Fit (c j))
  if (x 0).val % 16 = 0 then l.head? else l.argmin fun j => R.cost k x j (c j)
end Rules

/-! ## The rules of the specification -/
/-- The phase of a value modulo `q`, in 16 bits. -/
def phase (v : Vec 8 Fq) : Vec 8 (ZMod 65536) := fun i => (((v i).val * 2 ^ 16 + q / 2) / q : ℕ)
/-- Eight bits of a phase. -/
def coarse (v : ZMod 65536) : ZMod 256 := ((v + 8).val / 16 : ℕ)
/-- A column of the matrix. -/
def column (A : Mat) (s : Fin 7) : Vec 8 Fq := fun i => A i.divNat s i.modNat
/-- The score of an offset: how near the coefficients lie to the edges of the intervals of HighBits. -/
def offsetScore (T dev : ℕ) (A : Mat) (x : Pad 11) (o : ZMod 512 × Fin 8) : ℕ :=
  let r := (dev ^ 2 + 60 * 2 ^ 26 / 12).sqrt * 24 / 10 * 2 ^ 16 / q / 16
  ∑ i, let u := (coarse (phase (summed T x) i + rot o.2.val (phase (column A 1)) i + 2048) + coarse (rot o.1 (phase (column A 0)) i)).val
    (r - min u (256 - u)) ^ 2
/-- The first offset of least score, in the order of `b` and then `e`. -/
def bestOffset (T dev : ℕ) (A : Mat) (x : Pad 11) : ZMod 512 × Fin 8 :=
  (((List.finRange 8).flatMap fun b => (List.range 512).map fun e => ((e : ZMod 512), b)).argmin (offsetScore T dev A x)).getD 0
/-- All places by falling size of `v`, the earlier place first at a tie. -/
def bySize (v : Vec 8 ℤ) : List (Fin (8 * 256)) := (List.finRange _).insertionSort fun i j => |v j| ≤ |v i|
/-- The first six of them. -/
def largest (v : Vec 8 ℤ) : Fin 6 ↪ Fin (8 * 256) :=
  ⟨fun n => (bySize v)[n.val]'(by simp [bySize]; omega), fun _ _ e => Fin.ext
    ((List.Nodup.getElem_inj_iff ((List.perm_insertionSort _ _).nodup_iff.2 (List.nodup_finRange _))).1 e)⟩
/-- The rules of the specification for `T` signers, where `dev` is the total deviation of the second part of the nonce with the rounding of the cells. The cost
counts the hints to expect. -/
def Rules.spec (T dev : ℕ) : Rules :=
  let R : Rules := ⟨T, fun k => bestOffset T dev k.1.2, fun _ _ => largest 0, fun _ _ _ _ => 0⟩
  let R : Rules := { R with near := fun k x => largest (lowBits (R.point k x)) }
  { R with cost := fun k x j c => ∑ i,
      let g := 261888 - |lowBits (R.point k x) i - 523776 * R.move k x j i + scale c (low k.2) i|
      let r : ℤ := dev * 24 / 10
      if 0 ≤ g then max (r - |g|) 0 ^ 2 else 2 * r ^ 2 - max (r - |g|) 0 ^ 2 }

end JointTest
