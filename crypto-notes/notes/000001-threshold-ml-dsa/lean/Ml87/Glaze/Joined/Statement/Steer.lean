import Ml87.Glaze.Centred.JointTest.Statement.Core
-- A copy of `Glaze.Joined.Statement.Steer` at the constants of ML-DSA-87.
/-! # The joined form: steering

Section 4 of specs/glaze-joined.md. From the opened sum `x` of the cells everyone computes an offset among `2¹⁴`, then 1,024 candidates for `w₁` by moves at ten places, and the
challenge of each candidate. The *pick* is an admissible challenge of least cost. If the eight low bits of the first cell are zero, it is the first admissible one.

The claims on forgery hold for all `Rules`. SteerJ on any string as its file (`Rules.joined`) is such a rule. All 1,024 challenges are computed here, also where the specification stops early.
Cells have 11 bits (`cells`). -/
noncomputable section
namespace Glaze.Game.Joined
open Common Common.KeyOnly Finset Classical JointTest

/-- The choices of steering. They read the public key with `t` and the opened sum. -/
structure Rules where
  /-- The number of signers whose cells are summed. -/
  signers : ℕ
  /-- The offsets, one for each `e` below 512 and `b` below 32. They read row 0 of the sum alone. -/
  offsets : Public → (Fin 256 → ZMod (2 ^ 11)) → ZMod 512 × Fin 32 → Common.Vec 7 ℤ
  /-- The index of the offset that is taken. -/
  index : Public → Pad 11 → ZMod 512 × Fin 32
  /-- The ten places that may move. -/
  near : Public → Pad 11 → Fin 10 ↪ Fin (8 * 256)
  /-- The cost of a choice with its challenge. -/
  cost : Public → Pad 11 → Fin 1024 → Chal → ℤ

/-- `W`, the summed image that the cells of `T` signers give. -/
def summed (T : ℕ) (x : Pad 11) : Common.Vec 8 Fq := fun i => 4092 * (x i).val + 2046 * T
/-- The challenges of 1,024 answers, where `ball` calls the hash at a commitment hash. -/
def challenges {M : Type → Type 1} [Monad M] (ball : Dig → M Out) (y : Fin 1024 → Out) : M (Fin 1024 → Chal) :=
  each 1024 fun j => sampleInBall <$> ball (seedOf (y j))

namespace Rules
variable (R : Rules) (k : Public) (x : Pad 11)
/-- The offset `U`. -/
def offset : Common.Vec 7 ℤ := R.offsets k (rowZero x) (R.index k x)
/-- `W + A U`. -/
def point : Common.Vec 8 Fq := summed R.signers x + k.1.2.app (modq (R.offset k x))
/-- The move `m` of a choice at a place: toward the nearer edge where a set bit names the place, and zero elsewhere. -/
def move (j : Fin 1024) (i : Fin (8 * 256)) : ℤ :=
  if ∃ n, R.near k x n = i ∧ j.val.testBit n then (if 0 ≤ lowBits (R.point k x) i then 1 else -1) else 0
/-- The candidate `w₁` of a choice. -/
def high (j : Fin 1024) : High := fun i => highBits (R.point k x) i + R.move k x j i
/-- The choice that is picked, given the 1,024 challenges. -/
def pick (c : Fin 1024 → Chal) : Option (Fin 1024) :=
  let l := (List.finRange 1024).filter fun j => decide (Fit (c j))
  if (x 0).val % 256 = 0 then l.head? else l.argmin fun j => R.cost k x j (c j)
end Rules

/-! ## The rule of the specification -/
/-- The vector `(u, X^b, 0, …, 0)`. -/
def offsetOf (u : Fin 256 → ℤ) (b : Fin 32) : Common.Vec 7 ℤ := fun i =>
  if i.divNat = 0 then u i.modNat else if i.divNat = 1 ∧ i.modNat.val = b then 1 else 0
/-- The first index of least score, in the order of `b` and then `e`. -/
def firstLeast (score : ZMod 512 × Fin 32 → ℕ) : ZMod 512 × Fin 32 :=
  (((List.finRange 32).flatMap fun b => (List.range 512).map fun e => ((e : ZMod 512), b)).argmin score).getD 0
/-- The ten places of largest size, the earlier place first at a tie. -/
def largest (v : Common.Vec 8 ℤ) : Fin 10 ↪ Fin (8 * 256) :=
  ⟨fun n => (bySize v)[n.val]'(by simp [bySize]; omega), fun _ _ e => Fin.ext
    ((List.Nodup.getElem_inj_iff ((List.perm_insertionSort _ _).nodup_iff.2 (List.nodup_finRange _))).1 e)⟩
/-- `y_b`, from row 0 of the opened sum. -/
def centring (F : File) (T : ℕ) (A : Mat) (x : Fin 256 → ZMod (2 ^ 11)) (b : Fin 32) : Fin 256 → ℤ :=
  F.centre fun p => 4092 * (x p).val + 2046 * T + rowZero (rot b.val (column A 1)) p
/-- **SteerJ**, for `T` signers and the total deviation `dev`, the row's dev2. The cost reads low parts and `t₀` less six bits. -/
def Rules.joined (T dev : ℕ) (F : File) : Rules :=
  let R : Rules :=
    { signers := T, near _ _ := largest 0, cost _ _ _ _ := 0
      offsets k x o := offsetOf (fun p => ((centring F T k.1.2 x o.2 p + turn o.1 F.v₀ p : ℤ) : Fq).valMinAbs) o.2
      index k x := firstLeast fun o => edges dev
        (phase (summed T x + rot o.2.val (column k.1.2 1) + onColumn k.1.2 (centring F T k.1.2 (rowZero x) o.2))) (phase (onColumn k.1.2 F.v₀)) o.1 }
  let R : Rules := { R with near := fun k x => largest (lowBits (R.point k x)) }
  { R with cost := fun k x j c => ∑ i,
      let g := 4092 - |lowBits (R.point k x) i / 64 - 8184 * R.move k x j i + scale c (fun l => (low k.2 l + 32) / 64) i|
      let r : ℤ := dev * 24 / 10 / 64
      if 0 ≤ g then max (r - |g|) 0 ^ 2 else 2 * r ^ 2 - max (r - |g|) 0 ^ 2 }

end Glaze.Game.Joined
